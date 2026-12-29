namespace ResticCheck

/-- Mirror of restic `internal/data/duration.go` (non-negative durations, matching `verifyForgetOptions`). -/
structure Duration where
  years : Nat := 0
  months : Nat := 0
  days : Nat := 0
  hours : Nat := 0
deriving Repr, DecidableEq

def Duration.isZero (d : Duration) : Bool :=
  d.years == 0 && d.months == 0 && d.days == 0 && d.hours == 0

def Duration.le (a b : Duration) : Prop :=
  a.years ≤ b.years ∧ a.months ≤ b.months ∧ a.days ≤ b.days ∧ a.hours ≤ b.hours

/-- Mirror of restic `internal/data/snapshot_policy.go` `ExpirePolicy`.
Count `-1` means `unlimited` (keep all buckets); `0` disables the rule. -/
structure Policy where
  last : Int := 0
  hourly : Int := 0
  daily : Int := 0
  weekly : Int := 0
  monthly : Int := 0
  yearly : Int := 0
  within : Duration := {}
  withinHourly : Duration := {}
  withinDaily : Duration := {}
  withinWeekly : Duration := {}
  withinMonthly : Duration := {}
  withinYearly : Duration := {}
  tags : List (List String) := []
deriving Repr, DecidableEq

/-- Snapshot with absolute UTC instant (`ts`, Unix seconds) and precomputed
stored-local-timezone bucket keys matching Go's `ymdh`, `ymd`, `yw`, `ym`, `y`. -/
structure Snapshot where
  id : String
  ts : Int
  ymdh : Int
  ymd : Int
  yw : Int
  ym : Int
  y : Int
  tags : List String := []
deriving Repr, DecidableEq

def hasTags (sn : Snapshot) (req : List String) : Bool :=
  req.all fun t =>
    if t == "" then sn.tags.isEmpty else sn.tags.contains t

def matchesTagPolicy (sn : Snapshot) (tagLists : List (List String)) : Bool :=
  tagLists.any (hasTags sn)

/-- Stable insertion sort descending by `ts`, matching `sort.Stable` with `sn[i].Time.After(sn[j].Time)`. -/
def insertDesc (sn : Snapshot) : List Snapshot → List Snapshot
  | [] => [sn]
  | x :: xs => if sn.ts > x.ts then sn :: x :: xs else x :: insertDesc sn xs

def sortSnapshots : List Snapshot → List Snapshot
  | [] => []
  | x :: xs => insertDesc x (sortSnapshots xs)

/-- Go's zero time `0001-01-01T00:00:00Z` in Unix seconds. -/
def goZeroTime : Int := -62135596800

/-- Exact mirror of `findLatestTimestamp` (`snapshot_policy.go#L148-L164`).
Uses strict `sn.ts < now` (`Before(now)`). -/
def findLatestTimestamp (now : Int) (xs : List Snapshot) : Int :=
  xs.foldl (fun latest sn => if sn.ts > latest && sn.ts < now then sn.ts else latest) goZeroTime

/-! ### Gregorian calendar math matching Go's `time.Time.AddDate` normalization -/

private def floorDiv (a b : Int) : Int :=
  if a ≥ 0 then a / b else -(((-a) + b - 1) / b)

private def isLeapYear (yr : Int) : Bool :=
  (yr % 4 == 0 && yr % 100 != 0) || yr % 400 == 0

private def daysInMonth (yr mo : Int) : Int :=
  match mo with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear yr then 29 else 28
  | _ => 30

/-- Howard Hinnant `civil_from_days`: Unix day number -> `(year, month 1..12, day 1..31)`. -/
def civilFromDays (z : Int) : Int × Int × Int :=
  let z' := z + 719468
  let era := floorDiv z' 146097
  let doe := z' - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let yr := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let day := doy - (153 * mp + 2) / 5 + 1
  let mo := if mp < 10 then mp + 3 else mp - 9
  (if mo ≤ 2 then yr + 1 else yr, mo, day)

/-- Howard Hinnant `days_from_civil`: `(year, month, day)` -> Unix day number. -/
def daysFromCivil (yr mo day : Int) : Int :=
  let y' := if mo ≤ 2 then yr - 1 else yr
  let era := floorDiv y' 400
  let yoe := y' - era * 400
  let m' := if mo > 2 then mo - 3 else mo + 9
  let doy := (153 * m' + 2) / 5 + day - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Mirrors Go's `latest.AddDate(-d.Years, -d.Months, -d.Days).Add(-d.Hours * time.Hour)` in UTC.
Go normalizes out-of-range days into the next month (e.g. `2026-03-31 - 1m = 2026-02-31 -> 2026-03-03`). -/
def addDateCutoff (d : Duration) (latest : Int) : Int :=
  let dayNum := floorDiv latest 86400
  let sod := latest - dayNum * 86400
  let (yr, mo, day) := civilFromDays dayNum
  let totalMo := yr * 12 + (mo - 1) - Int.ofNat d.years * 12 - Int.ofNat d.months
  let yr' := floorDiv totalMo 12
  let mo' := totalMo - yr' * 12 + 1
  -- Go's `time.Date(yr', mo', day - d.days, ...)` adds `day - 1 - d.days` days to the 1st of `(yr', mo')`.
  let newDayNum := daysFromCivil yr' mo' 1 + (day - 1 - Int.ofNat d.days)
  newDayNum * 86400 + sod - Int.ofNat d.hours * 3600

/-! ### Exact mirror of `ApplyPolicy`'s bucket loops (`snapshot_policy.go#L226-L307`) -/

def evalBucketLast (key : Snapshot → Nat → Int) (count : Int) (lastKey : Int)
    (sn : Snapshot) (nr total : Nat) : Bool × Int × Int :=
  if count > 0 || count == -1 then
    let val := key sn nr
    if val != lastKey || nr == total - 1 then
      (true, val, if count > 0 then count - 1 else count)
    else
      (false, lastKey, count)
  else
    (false, lastKey, count)

def evalBucketWithinLast (key : Snapshot → Nat → Int) (cutoff : Duration → Int → Int)
    (d : Duration) (latest : Int) (lastKey : Int)
    (sn : Snapshot) (nr total : Nat) : Bool × Int :=
  if !d.isZero then
    let t := cutoff d latest
    if sn.ts > t then
      let val := key sn nr
      if val != lastKey || nr == total - 1 then
        (true, val)
      else
        (false, lastKey)
    else
      (false, lastKey)
  else
    (false, lastKey)

def keepByBucketLastGo (key : Snapshot → Nat → Int) (total nr : Nat)
    (lastKey rem : Int) : List Snapshot → List Snapshot
  | [] => []
  | sn :: rest =>
    let (kept, lastKey', rem') := evalBucketLast key rem lastKey sn nr total
    let tail := keepByBucketLastGo key total (nr + 1) lastKey' rem' rest
    if kept then sn :: tail else tail

/-- Standalone per-bucket pass (used to verify bucket laws cleanly). -/
def keepByBucketLast (key : Snapshot → Nat → Int) (count : Int) (xs : List Snapshot) : List Snapshot :=
  keepByBucketLastGo key xs.length 0 (-1) count xs

def keepByBucketSetGo (key : Snapshot → Nat → Int) (total nr : Nat)
    (seen : List Int) (rem : Int) : List Snapshot → List Snapshot
  | [] => []
  | sn :: rest =>
    if rem > 0 || rem == -1 then
      let val := key sn nr
      if !seen.contains val || nr == total - 1 then
        let rem' := if rem > 0 then rem - 1 else rem
        sn :: keepByBucketSetGo key total (nr + 1) (val :: seen) rem' rest
      else
        keepByBucketSetGo key total (nr + 1) seen rem rest
    else
      []

/-- Doc-faithful per-bucket pass using a `seen` set instead of a single `lastKey`. -/
def keepByBucketSet (key : Snapshot → Nat → Int) (count : Int) (xs : List Snapshot) : List Snapshot :=
  keepByBucketSetGo key xs.length 0 [] count xs

structure PolicyState where
  cLast : Int
  cHourly : Int
  cDaily : Int
  cWeekly : Int
  cMonthly : Int
  cYearly : Int
  lLast : Int := -1
  lHourly : Int := -1
  lDaily : Int := -1
  lWeekly : Int := -1
  lMonthly : Int := -1
  lYearly : Int := -1
  wHourly : Int := -1
  wDaily : Int := -1
  wWeekly : Int := -1
  wMonthly : Int := -1
  wYearly : Int := -1

def initPolicyState (p : Policy) : PolicyState :=
  { cLast := p.last, cHourly := p.hourly, cDaily := p.daily
  , cWeekly := p.weekly, cMonthly := p.monthly, cYearly := p.yearly }

def keyAlways (_ : Snapshot) (nr : Nat) : Int := Int.ofNat nr
def keyYmdh (sn : Snapshot) (_ : Nat) : Int := sn.ymdh
def keyYmd (sn : Snapshot) (_ : Nat) : Int := sn.ymd
def keyYw (sn : Snapshot) (_ : Nat) : Int := sn.yw
def keyYm (sn : Snapshot) (_ : Nat) : Int := sn.ym
def keyY (sn : Snapshot) (_ : Nat) : Int := sn.y

def applyPolicyGo (cutoff : Duration → Int → Int) (p : Policy) (latest : Int)
    (total nr : Nat) (st : PolicyState) (keepAcc remAcc : List Snapshot) :
    List Snapshot → List Snapshot × List Snapshot
  | [] => (keepAcc.reverse, remAcc.reverse)
  | cur :: rest =>
    let kTag := matchesTagPolicy cur p.tags
    let kWithin := !p.within.isZero && cur.ts > cutoff p.within latest
    let (k0, l0, c0) := evalBucketLast keyAlways st.cLast st.lLast cur nr total
    let (k1, l1, c1) := evalBucketLast keyYmdh st.cHourly st.lHourly cur nr total
    let (k2, l2, c2) := evalBucketLast keyYmd st.cDaily st.lDaily cur nr total
    let (k3, l3, c3) := evalBucketLast keyYw st.cWeekly st.lWeekly cur nr total
    let (k4, l4, c4) := evalBucketLast keyYm st.cMonthly st.lMonthly cur nr total
    let (k5, l5, c5) := evalBucketLast keyY st.cYearly st.lYearly cur nr total
    let (w1, wl1) := evalBucketWithinLast keyYmdh cutoff p.withinHourly latest st.wHourly cur nr total
    let (w2, wl2) := evalBucketWithinLast keyYmd cutoff p.withinDaily latest st.wDaily cur nr total
    let (w3, wl3) := evalBucketWithinLast keyYw cutoff p.withinWeekly latest st.wWeekly cur nr total
    let (w4, wl4) := evalBucketWithinLast keyYm cutoff p.withinMonthly latest st.wMonthly cur nr total
    let (w5, wl5) := evalBucketWithinLast keyY cutoff p.withinYearly latest st.wYearly cur nr total
    let keep := kTag || kWithin || k0 || k1 || k2 || k3 || k4 || k5 || w1 || w2 || w3 || w4 || w5
    let st' : PolicyState :=
      { cLast := c0, cHourly := c1, cDaily := c2, cWeekly := c3, cMonthly := c4, cYearly := c5
      , lLast := l0, lHourly := l1, lDaily := l2, lWeekly := l3, lMonthly := l4, lYearly := l5
      , wHourly := wl1, wDaily := wl2, wWeekly := wl3, wMonthly := wl4, wYearly := wl5 }
    if keep then applyPolicyGo cutoff p latest total (nr + 1) st' (cur :: keepAcc) remAcc rest
    else applyPolicyGo cutoff p latest total (nr + 1) st' keepAcc (cur :: remAcc) rest

/-- Exact mirror of `ApplyPolicy` (`snapshot_policy.go#L186-L310`), returning `(keep, remove)`. -/
def applyPolicy (now : Int) (cutoff : Duration → Int → Int) (p : Policy) (input : List Snapshot) :
    List Snapshot × List Snapshot :=
  let list := sortSnapshots input
  match list with
  | [] => ([], [])
  | _ => applyPolicyGo cutoff p (findLatestTimestamp now list) list.length 0 (initPolicyState p) [] [] list

/-! ### Doc-faithful reference implementation (`doc/060_forget.rst`) -/

private def evalBucketSetStep (key : Snapshot → Nat → Int) (count : Int) (seen : List Int)
    (sn : Snapshot) (nr total : Nat) : Bool × List Int × Int :=
  if count > 0 || count == -1 then
    let val := key sn nr
    if !seen.contains val || nr == total - 1 then
      (true, val :: seen, if count > 0 then count - 1 else count)
    else
      (false, seen, count)
  else
    (false, seen, count)

private def evalBucketWithinSetStep (key : Snapshot → Nat → Int) (cutoff : Duration → Int → Int)
    (d : Duration) (now latest : Int) (seen : List Int)
    (sn : Snapshot) (nr total : Nat) : Bool × List Int :=
  if !d.isZero then
    if sn.ts > now then
      -- Doc: "All duration related options ignore snapshots with a timestamp in the future
      -- and these snapshots will hence not be removed."
      (true, seen)
    else if sn.ts > cutoff d latest then
      let val := key sn nr
      if !seen.contains val || nr == total - 1 then
        (true, val :: seen)
      else
        (false, seen)
    else
      (false, seen)
  else
    (false, seen)

structure SpecState where
  cLast : Int
  cHourly : Int
  cDaily : Int
  cWeekly : Int
  cMonthly : Int
  cYearly : Int
  sLast : List Int := []
  sHourly : List Int := []
  sDaily : List Int := []
  sWeekly : List Int := []
  sMonthly : List Int := []
  sYearly : List Int := []
  swHourly : List Int := []
  swDaily : List Int := []
  swWeekly : List Int := []
  swMonthly : List Int := []
  swYearly : List Int := []

/-- Doc-faithful reference: seen-bucket sets + future snapshots ignored (never removed) by `--keep-within-*`. -/
def applyPolicySpec (now : Int) (cutoff : Duration → Int → Int) (p : Policy) (input : List Snapshot) :
    List Snapshot × List Snapshot :=
  let list := sortSnapshots input
  match list with
  | [] => ([], [])
  | _ =>
    let total := list.length
    let latest := findLatestTimestamp now list
    let rec go (nr : Nat) (st : SpecState) (keepAcc remAcc : List Snapshot) :
        List Snapshot → List Snapshot × List Snapshot
      | [] => (keepAcc.reverse, remAcc.reverse)
      | cur :: rest =>
        let kTag := matchesTagPolicy cur p.tags
        let kWithin := !p.within.isZero && (cur.ts > now || cur.ts > cutoff p.within latest)
        let (k0, s0, c0) := evalBucketSetStep keyAlways st.cLast st.sLast cur nr total
        let (k1, s1, c1) := evalBucketSetStep keyYmdh st.cHourly st.sHourly cur nr total
        let (k2, s2, c2) := evalBucketSetStep keyYmd st.cDaily st.sDaily cur nr total
        let (k3, s3, c3) := evalBucketSetStep keyYw st.cWeekly st.sWeekly cur nr total
        let (k4, s4, c4) := evalBucketSetStep keyYm st.cMonthly st.sMonthly cur nr total
        let (k5, s5, c5) := evalBucketSetStep keyY st.cYearly st.sYearly cur nr total
        let (w1, sw1) := evalBucketWithinSetStep keyYmdh cutoff p.withinHourly now latest st.swHourly cur nr total
        let (w2, sw2) := evalBucketWithinSetStep keyYmd cutoff p.withinDaily now latest st.swDaily cur nr total
        let (w3, sw3) := evalBucketWithinSetStep keyYw cutoff p.withinWeekly now latest st.swWeekly cur nr total
        let (w4, sw4) := evalBucketWithinSetStep keyYm cutoff p.withinMonthly now latest st.swMonthly cur nr total
        let (w5, sw5) := evalBucketWithinSetStep keyY cutoff p.withinYearly now latest st.swYearly cur nr total
        let keep := kTag || kWithin || k0 || k1 || k2 || k3 || k4 || k5 || w1 || w2 || w3 || w4 || w5
        let st' : SpecState :=
          { cLast := c0, cHourly := c1, cDaily := c2, cWeekly := c3, cMonthly := c4, cYearly := c5
          , sLast := s0, sHourly := s1, sDaily := s2, sWeekly := s3, sMonthly := s4, sYearly := s5
          , swHourly := sw1, swDaily := sw2, swWeekly := sw3, swMonthly := sw4, swYearly := sw5 }
        if keep then go (nr + 1) st' (cur :: keepAcc) remAcc rest
        else go (nr + 1) st' keepAcc (cur :: remAcc) rest
    go 0 { cLast := p.last, cHourly := p.hourly, cDaily := p.daily
         , cWeekly := p.weekly, cMonthly := p.monthly, cYearly := p.yearly } [] [] list

end ResticCheck
