import ResticCheck.Model

namespace ResticCheck.Proofs

open ResticCheck

/-! ## Finding 1: Mixed timezone offsets break `val != b.Last` (real doc violation) -/

private def mkDaySnap (id : String) (ts : Int) (ymd : Int) : Snapshot :=
  { id, ts, ymdh := ymd * 100, ymd, yw := 202653, ym := ymd / 100, y := ymd / 10000 }

def mixedTzNow : Int := 1798588800 -- 2026-12-30T00:00:00Z
def mixedTzSnapshots : List Snapshot := [
  mkDaySnap "s0_dec29_0100+02" 1798498800 20261229, -- 2026-12-28T23:00Z in +02:00
  mkDaySnap "s1_dec28_2230+00" 1798497000 20261228, -- 2026-12-28T22:30Z in +00:00
  mkDaySnap "s2_dec29_0015+02" 1798496100 20261229, -- 2026-12-28T22:15Z in +02:00
  mkDaySnap "s3_dec27_1200+00" 1798372800 20261227  -- 2026-12-27T12:00Z in +00:00
]

def keepDaily3 : Policy := { daily := 3 }

/-- Restic keeps TWO snapshots from `2026-12-29` and removes the sole `2026-12-27` snapshot. -/
theorem restic_mixed_tz_violates_keep_daily :
    let (kept, removed) := applyPolicy mixedTzNow addDateCutoff keepDaily3 mixedTzSnapshots
    kept.map Snapshot.id = ["s0_dec29_0100+02", "s1_dec28_2230+00", "s2_dec29_0015+02"] ∧
    removed.map Snapshot.id = ["s3_dec27_1200+00"] := by
  decide

/-- The doc-faithful seen-set spec keeps one snapshot from each of the 3 distinct days. -/
theorem spec_mixed_tz_keeps_distinct_days :
    let (kept, removed) := applyPolicySpec mixedTzNow addDateCutoff keepDaily3 mixedTzSnapshots
    kept.map Snapshot.id = ["s0_dec29_0100+02", "s1_dec28_2230+00", "s3_dec27_1200+00"] ∧
    removed.map Snapshot.id = ["s2_dec29_0015+02"] := by
  decide

/-! ## Finding 2: `--keep-within-daily` removes future snapshots (and lets them evict past ones) -/

def futureNow : Int := 1798545600 -- 2026-12-29T12:00:00Z
def futureTwoSameDay : List Snapshot := [
  mkDaySnap "past_dec28"       1798459200 20261228, -- 2026-12-28T12:00Z (latest < now)
  mkDaySnap "future_dec30_10"  1798624800 20261230, -- 2026-12-30T10:00Z (future!)
  mkDaySnap "future_dec30_12"  1798632000 20261230  -- 2026-12-30T12:00Z (future!)
]

def keepWithinDaily7d : Policy := { withinDaily := { days := 7 } }

/-- Restic removes `future_dec30_10` even though it is strictly in the future (`ts > futureNow`). -/
theorem restic_within_daily_removes_future :
    let (_, removed) := applyPolicy futureNow addDateCutoff keepWithinDaily7d futureTwoSameDay
    removed.map Snapshot.id = ["future_dec30_10"] ∧
    (removed.all (fun sn => sn.ts > futureNow)) = true := by
  decide

def futureEvictsPast : List Snapshot := [
  mkDaySnap "past_dec28"       1798459200 20261228, -- 2026-12-28T12:00Z
  mkDaySnap "past_dec29_10"    1798538400 20261229, -- 2026-12-29T10:00Z (real past backup)
  mkDaySnap "future_dec29_23"  1798585200 20261229  -- 2026-12-29T23:00Z (future)
]

/-- A same-day future snapshot shadows and deletes a real past snapshot from 2 hours earlier. -/
theorem restic_future_evicts_past_snapshot :
    let (_, removed) := applyPolicy futureNow addDateCutoff keepWithinDaily7d futureEvictsPast
    removed.map Snapshot.id = ["past_dec29_10"] := by
  decide

/-- Doc-faithful spec keeps all future snapshots and does not let them evict `past_dec29_10`. -/
theorem spec_future_does_not_evict :
    let (_, removed) := applyPolicySpec futureNow addDateCutoff keepWithinDaily7d futureEvictsPast
    removed = [] := by
  decide

/-! ## Finding 3: Go `AddDate` cutoff moves backward from Mar 31 to Apr 1 (related to PR #22223) -/

theorem addDate_1m_nonmonotone :
    let mar31 := daysFromCivil 2026 3 31 * 86400 + 43200
    let apr01 := daysFromCivil 2026 4 1 * 86400 + 43200
    let mar03 := daysFromCivil 2026 3 3 * 86400 + 43200
    let mar01 := daysFromCivil 2026 3 1 * 86400 + 43200
    addDateCutoff { months := 1 } mar31 = mar03 ∧
    addDateCutoff { months := 1 } apr01 = mar01 ∧
    addDateCutoff { months := 1 } apr01 < addDateCutoff { months := 1 } mar31 := by
  decide

/-! ## General Theorems: What *IS* Guaranteed in `restic` -/

/-- Bucket keys are non-negative and non-increasing across the list (holds in any single fixed timezone). -/
def keysNonInc (key : Snapshot → Nat → Int) (nr : Nat) (prev : Int) : List Snapshot → Prop
  | [] => True
  | sn :: rest =>
    0 ≤ key sn nr ∧
    (prev = -1 ∨ key sn nr ≤ prev) ∧
    keysNonInc key (nr + 1) (key sn nr) rest

private theorem mem_seen_implies_ge {val : Int} {seen : List Int} {lastKey : Int}
    (hge : ∀ s ∈ seen, lastKey ≤ s) (hnew : val < lastKey) : val ∉ seen :=
  fun hm => by have := hge val hm; omega

private theorem keepByBucketLastGo_inactive (key : Snapshot → Nat → Int) (total : Nat)
    {rem : Int} (hrem : (rem > 0 || rem == -1) = false) :
    ∀ (xs : List Snapshot) (nr : Nat) (lk : Int),
      keepByBucketLastGo key total nr lk rem xs = []
  | [], _, _ => rfl
  | _ :: rs, nr, lk => by
    simp only [keepByBucketLastGo, evalBucketLast, hrem, Bool.false_eq_true, ↓reduceIte]
    exact keepByBucketLastGo_inactive key total hrem rs (nr + 1) lk

private theorem bucketLast_eq_set_loop (key : Snapshot → Nat → Int) (total : Nat) :
    ∀ (xs : List Snapshot) (nr : Nat) (lastKey : Int) (seen : List Int) (rem : Int),
      (∀ s ∈ seen, lastKey ≤ s) →
      (if lastKey = -1 then seen = [] else lastKey ∈ seen) →
      keysNonInc key nr lastKey xs →
      keepByBucketLastGo key total nr lastKey rem xs =
      keepByBucketSetGo key total nr seen rem xs
  | [], _, _, _, _, _, _, _ => rfl
  | sn :: rs, nr, lastKey, seen, rem, hge, hmem, ⟨hnonneg, hstep, hrest⟩ => by
    cases hrem : rem > 0 || rem == -1 with
    | false =>
      simp only [keepByBucketLastGo, evalBucketLast, keepByBucketSetGo, hrem, Bool.false_eq_true, ↓reduceIte]
      exact keepByBucketLastGo_inactive key total hrem rs (nr + 1) lastKey
    | true =>
      have hcond_eq : (key sn nr != lastKey) = (!seen.contains (key sn nr)) := by
        cases hlk : lastKey == -1 with
        | true =>
          have heq : lastKey = -1 := by simpa using hlk
          subst heq
          have hseen : seen = [] := by simpa using hmem
          subst hseen
          have hne : key sn nr ≠ -1 := by omega
          simp [hne]
        | false =>
          have hne1 : lastKey ≠ -1 := fun h => by rw [h] at hlk; simp at hlk
          have hle : key sn nr ≤ lastKey := hstep.elim (fun h => absurd h hne1) id
          have hlin : lastKey ∈ seen := by simpa [hne1] using hmem
          by_cases heq : key sn nr = lastKey
          · subst heq; simp [hlin]
          · have hnotin : key sn nr ∉ seen := mem_seen_implies_ge hge (by omega)
            simp [heq, hnotin]
      simp only [keepByBucketLastGo, evalBucketLast, keepByBucketSetGo, hrem, ↓reduceIte, hcond_eq]
      cases htake : !seen.contains (key sn nr) || nr == total - 1 with
      | true =>
        simp only [↓reduceIte]
        congr 1
        refine bucketLast_eq_set_loop key total rs (nr + 1) (key sn nr) (key sn nr :: seen)
          (if rem > 0 then rem - 1 else rem) ?_ ?_ hrest
        · intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hmem'
          · omega
          · cases hlk : lastKey == -1 with
            | true =>
              have heq : lastKey = -1 := by simpa using hlk
              subst heq
              have : seen = [] := by simpa using hmem
              subst this; cases hmem'
            | false =>
              have hne1 : lastKey ≠ -1 := fun h => by rw [h] at hlk; simp at hlk
              have hle : key sn nr ≤ lastKey := hstep.elim (fun h => absurd h hne1) id
              have := hge s hmem'
              omega
        · have hne1 : key sn nr ≠ -1 := by omega
          simp [hne1]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine bucketLast_eq_set_loop key total rs (nr + 1) lastKey seen rem hge hmem ?_
        have heq : key sn nr = lastKey := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.contains_eq_mem,
            decide_eq_true_eq] at htake
          cases hlk : lastKey == -1 with
          | true =>
            have he : lastKey = -1 := by simpa using hlk
            subst he
            have : seen = [] := by simpa using hmem
            subst this; cases htake.1
          | false =>
            have hne1 : lastKey ≠ -1 := fun h => by rw [h] at hlk; simp at hlk
            have hle : key sn nr ≤ lastKey := hstep.elim (fun h => absurd h hne1) id
            have hge' : lastKey ≤ key sn nr := hge (key sn nr) htake.1
            omega
        rwa [← heq]

/-- **Key equivalence:** When bucket keys are non-negative and non-increasing (e.g. a single fixed
timezone without offset jumps), restic's `val != b.Last` matches the doc-faithful seen-set spec identically. -/
theorem keepByBucketLast_eq_Set_of_nonInc (key : Snapshot → Nat → Int) (count : Int)
    (xs : List Snapshot) (hni : keysNonInc key 0 (-1) xs) :
    keepByBucketLast key count xs = keepByBucketSet key count xs :=
  bucketLast_eq_set_loop key xs.length xs 0 (-1) [] count (by simp) (by simp) hni

/-! ## Count monotonicity (holds even with mixed timezones!) -/

def countLe (c1 c2 : Int) : Prop :=
  c2 = -1 ∨ (c1 ≠ -1 ∧ c1 ≤ c2)

private theorem countLe_active {c1 c2 : Int} (h : countLe c1 c2)
    (ha : c1 > 0 || c1 == -1) : c2 > 0 || c2 == -1 := by
  rcases h with rfl | ⟨hne, hle⟩
  · simp
  · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ha ⊢
    exact ha.elim (fun hp => Or.inl (by omega)) (fun he => absurd he hne)

private theorem countLe_dec {c1 c2 : Int} (h : countLe c1 c2) :
    countLe (if c1 > 0 then c1 - 1 else c1) (if c2 > 0 then c2 - 1 else c2) := by
  rcases h with rfl | ⟨hne, hle⟩
  · simp [countLe]
  · right
    by_cases h1 : c1 > 0
    · have h2 : c2 > 0 := by omega
      simp only [h1, h2, ↓reduceIte]; exact ⟨by omega, by omega⟩
    · by_cases h2 : c2 > 0
      · simp only [h1, h2, ↓reduceIte]; exact ⟨hne, by omega⟩
      · simp only [h1, h2, ↓reduceIte]; exact ⟨hne, hle⟩

private theorem bucketLast_mono_aux (key : Snapshot → Nat → Int) (total : Nat) :
    ∀ (xs : List Snapshot) (nr : Nat) (lk c1 c2 : Int),
      countLe c1 c2 →
      ∀ sn, sn ∈ keepByBucketLastGo key total nr lk c1 xs →
            sn ∈ keepByBucketLastGo key total nr lk c2 xs
  | [], _, _, _, _, _, _, h => by cases h
  | x :: rs, nr, lk, c1, c2, hle, sn, hmem => by
    cases h1 : c1 > 0 || c1 == -1 with
    | false =>
      simp only [keepByBucketLastGo, evalBucketLast, h1, Bool.false_eq_true, ↓reduceIte] at hmem
      rw [keepByBucketLastGo_inactive key total h1 rs (nr + 1) lk] at hmem
      cases hmem
    | true =>
      have h2 : c2 > 0 || c2 == -1 := countLe_active hle h1
      simp only [keepByBucketLastGo, evalBucketLast, h1, h2, ↓reduceIte] at hmem ⊢
      cases htake : key x nr != lk || nr == total - 1 with
      | true =>
        simp only [htake, ↓reduceIte, List.mem_cons] at hmem ⊢
        exact hmem.elim Or.inl (fun hr => Or.inr (bucketLast_mono_aux key total rs (nr + 1) (key x nr) _ _ (countLe_dec hle) sn hr))
      | false =>
        simp only [htake, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
        exact bucketLast_mono_aux key total rs (nr + 1) lk c1 c2 hle sn hmem

/-- Increasing any bucket count (or changing to `unlimited = -1`) never removes a kept snapshot. -/
theorem keepByBucketLast_mono (key : Snapshot → Nat → Int) {c1 c2 : Int}
    (hle : countLe c1 c2) (xs : List Snapshot) (sn : Snapshot) :
    sn ∈ keepByBucketLast key c1 xs → sn ∈ keepByBucketLast key c2 xs :=
  bucketLast_mono_aux key xs.length xs 0 (-1) c1 c2 hle sn

/-! ## Guarantees for `applyPolicy` -/

private theorem mem_insertDesc (x : Snapshot) (xs : List Snapshot) (sn : Snapshot) :
    sn ∈ insertDesc x xs ↔ sn = x ∨ sn ∈ xs := by
  induction xs with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    split
    · simp
    · simp [ih, or_left_comm]

theorem mem_sortSnapshots (xs : List Snapshot) (sn : Snapshot) :
    sn ∈ sortSnapshots xs ↔ sn ∈ xs := by
  induction xs with
  | nil => simp [sortSnapshots]
  | cons x xs ih => simp [sortSnapshots, mem_insertDesc, ih]

private theorem applyPolicyGo_acc_mem (cutoff : Duration → Int → Int) (p : Policy)
    (latest : Int) (total nr : Nat) (st : PolicyState) (keepAcc remAcc xs : List Snapshot)
    {sn : Snapshot} (h : sn ∈ keepAcc) :
    sn ∈ (applyPolicyGo cutoff p latest total nr st keepAcc remAcc xs).1 := by
  induction xs generalizing nr st keepAcc remAcc with
  | nil => simpa [applyPolicyGo] using h
  | cons cur rest ih =>
    unfold applyPolicyGo
    dsimp only
    split
    · exact ih _ _ _ _ (by simp [h])
    · exact ih _ _ _ _ h

private theorem applyPolicyGo_of_pred (cutoff : Duration → Int → Int) (p : Policy)
    (latest : Int) (total nr : Nat) (st : PolicyState) (keepAcc remAcc xs : List Snapshot)
    {sn : Snapshot} (hmem : sn ∈ xs)
    (hkeep : (!p.within.isZero && sn.ts > cutoff p.within latest) = true) :
    sn ∈ (applyPolicyGo cutoff p latest total nr st keepAcc remAcc xs).1 := by
  induction xs generalizing nr st keepAcc remAcc with
  | nil => cases hmem
  | cons cur rest ih =>
    unfold applyPolicyGo
    dsimp only
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · simp only [hkeep, Bool.or_true, Bool.true_or, ↓reduceIte]
      exact applyPolicyGo_acc_mem cutoff p latest total (nr + 1) _ (sn :: keepAcc) remAcc rest (by simp)
    · split
      · exact ih _ _ _ _ hrest
      · exact ih _ _ _ _ hrest

/-- Every snapshot strictly inside `--keep-within` is kept by `applyPolicy`. -/
theorem keepWithin_keeps_inside_window (now : Int) (cutoff : Duration → Int → Int)
    (p : Policy) (hdz : p.within.isZero = false)
    (xs : List Snapshot) (sn : Snapshot) (hmem : sn ∈ xs)
    (hin : sn.ts > cutoff p.within (findLatestTimestamp now (sortSnapshots xs))) :
    sn ∈ (applyPolicy now cutoff p xs).1 := by
  have hs : sn ∈ sortSnapshots xs := (mem_sortSnapshots xs sn).mpr hmem
  unfold applyPolicy
  cases hlist : sortSnapshots xs with
  | nil => rw [hlist] at hs; cases hs
  | cons y ys =>
    rw [hlist] at hs hin
    exact applyPolicyGo_of_pred cutoff p (findLatestTimestamp now (y :: ys))
      (y :: ys).length 0 (initPolicyState p) [] [] (y :: ys) hs (by simp [hdz, hin])

/-- Plain `--keep-within` never removes a future snapshot (`sn.ts > now`) when `now ≥ goZeroTime`
and `cutoff p.within l ≤ l`. (Contrast with `restic_within_daily_removes_future`!) -/
theorem keepWithin_keeps_all_future (now : Int) (hnow : goZeroTime ≤ now)
    (cutoff : Duration → Int → Int) (p : Policy) (hdz : p.within.isZero = false)
    (hcut : ∀ l, cutoff p.within l ≤ l)
    (xs : List Snapshot) (sn : Snapshot) (hmem : sn ∈ xs) (hfut : sn.ts > now) :
    sn ∈ (applyPolicy now cutoff p xs).1 := by
  have hle : ∀ (ys : List Snapshot) (acc : Int), acc ≤ now →
      ys.foldl (fun latest s => if s.ts > latest && s.ts < now then s.ts else latest) acc ≤ now := by
    intro ys
    induction ys with
    | nil => intro acc ha; exact ha
    | cons y ys ih =>
      intro acc ha
      simp only [List.foldl_cons]
      refine ih _ ?_
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        omega
      · exact ha
  have hlatest : findLatestTimestamp now (sortSnapshots xs) ≤ now := hle _ _ hnow
  have hcut_le : cutoff p.within (findLatestTimestamp now (sortSnapshots xs)) ≤ now :=
    Int.le_trans (hcut _) hlatest
  exact keepWithin_keeps_inside_window now cutoff p hdz xs sn hmem (by omega)

/-- Helper: if `applyPolicyGo` keeps the head snapshot, its result is non-empty. -/
private theorem applyPolicyGo_keep_head_nonempty (cutoff : Duration → Int → Int) (p : Policy)
    (latest : Int) (total nr : Nat) (st : PolicyState) (keepAcc remAcc rest : List Snapshot)
    (cur : Snapshot)
    (hkeep : (matchesTagPolicy cur p.tags ||
        (!p.within.isZero && cur.ts > cutoff p.within latest) ||
        (evalBucketLast keyAlways st.cLast st.lLast cur nr total).1 ||
        (evalBucketLast keyYmdh st.cHourly st.lHourly cur nr total).1 ||
        (evalBucketLast keyYmd st.cDaily st.lDaily cur nr total).1 ||
        (evalBucketLast keyYw st.cWeekly st.lWeekly cur nr total).1 ||
        (evalBucketLast keyYm st.cMonthly st.lMonthly cur nr total).1 ||
        (evalBucketLast keyY st.cYearly st.lYearly cur nr total).1 ||
        (evalBucketWithinLast keyYmdh cutoff p.withinHourly latest st.wHourly cur nr total).1 ||
        (evalBucketWithinLast keyYmd cutoff p.withinDaily latest st.wDaily cur nr total).1 ||
        (evalBucketWithinLast keyYw cutoff p.withinWeekly latest st.wWeekly cur nr total).1 ||
        (evalBucketWithinLast keyYm cutoff p.withinMonthly latest st.wMonthly cur nr total).1 ||
        (evalBucketWithinLast keyY cutoff p.withinYearly latest st.wYearly cur nr total).1) = true) :
    (applyPolicyGo cutoff p latest total nr st keepAcc remAcc (cur :: rest)).1 ≠ [] := by
  unfold applyPolicyGo
  dsimp only
  simp only [hkeep, ↓reduceIte]
  intro hemp
  have hmem := applyPolicyGo_acc_mem cutoff p latest total (nr + 1)
    { cLast := (evalBucketLast keyAlways st.cLast st.lLast cur nr total).2.2
    , cHourly := (evalBucketLast keyYmdh st.cHourly st.lHourly cur nr total).2.2
    , cDaily := (evalBucketLast keyYmd st.cDaily st.lDaily cur nr total).2.2
    , cWeekly := (evalBucketLast keyYw st.cWeekly st.lWeekly cur nr total).2.2
    , cMonthly := (evalBucketLast keyYm st.cMonthly st.lMonthly cur nr total).2.2
    , cYearly := (evalBucketLast keyY st.cYearly st.lYearly cur nr total).2.2
    , lLast := (evalBucketLast keyAlways st.cLast st.lLast cur nr total).2.1
    , lHourly := (evalBucketLast keyYmdh st.cHourly st.lHourly cur nr total).2.1
    , lDaily := (evalBucketLast keyYmd st.cDaily st.lDaily cur nr total).2.1
    , lWeekly := (evalBucketLast keyYw st.cWeekly st.lWeekly cur nr total).2.1
    , lMonthly := (evalBucketLast keyYm st.cMonthly st.lMonthly cur nr total).2.1
    , lYearly := (evalBucketLast keyY st.cYearly st.lYearly cur nr total).2.1
    , wHourly := (evalBucketWithinLast keyYmdh cutoff p.withinHourly latest st.wHourly cur nr total).2
    , wDaily := (evalBucketWithinLast keyYmd cutoff p.withinDaily latest st.wDaily cur nr total).2
    , wWeekly := (evalBucketWithinLast keyYw cutoff p.withinWeekly latest st.wWeekly cur nr total).2
    , wMonthly := (evalBucketWithinLast keyYm cutoff p.withinMonthly latest st.wMonthly cur nr total).2
    , wYearly := (evalBucketWithinLast keyY cutoff p.withinYearly latest st.wYearly cur nr total).2 }
    (cur :: keepAcc) remAcc rest (sn := cur) (by simp)
  rw [hemp] at hmem
  cases hmem

/-- Any non-empty group with at least one positive/unlimited count bucket (and non-negative
AD calendar keys) always keeps its newest snapshot. -/
theorem keep_nonempty_of_active_bucket (now : Int) (cutoff : Duration → Int → Int)
    (p : Policy) (xs : List Snapshot) (hne : xs ≠ [])
    (hkeys : ∀ sn ∈ xs, 0 ≤ sn.ymdh ∧ 0 ≤ sn.ymd ∧ 0 ≤ sn.yw ∧ 0 ≤ sn.ym ∧ 0 ≤ sn.y)
    (hact : (p.last > 0 || p.last == -1 || p.hourly > 0 || p.hourly == -1 ||
             p.daily > 0 || p.daily == -1 || p.weekly > 0 || p.weekly == -1 ||
             p.monthly > 0 || p.monthly == -1 || p.yearly > 0 || p.yearly == -1) = true) :
    (applyPolicy now cutoff p xs).1 ≠ [] := by
  unfold applyPolicy
  cases hlist : sortSnapshots xs with
  | nil =>
    cases xs with
    | nil => exact absurd rfl hne
    | cons x xs' =>
      have := (mem_sortSnapshots (x :: xs') x).mpr (by simp)
      rw [hlist] at this; cases this
  | cons cur rest =>
    have hcur_mem : cur ∈ xs := (mem_sortSnapshots xs cur).mp (by rw [hlist]; simp)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hkeys cur hcur_mem
    have hstep : ∀ (key : Snapshot → Nat → Int) (c : Int),
        (c > 0 || c == -1) = true → 0 ≤ key cur 0 →
        (evalBucketLast key c (-1) cur 0 (rest.length + 1)).1 = true := by
      intro key c hc hge
      have hne1 : (key cur 0 != -1) = true := by
        simp only [bne_iff_ne, ne_eq]; omega
      simp [evalBucketLast, hc, hne1]
    apply applyPolicyGo_keep_head_nonempty
    simp only [Bool.or_eq_true] at hact
    have hor : ((evalBucketLast keyAlways p.last (-1) cur 0 (rest.length + 1)).1 ||
        (evalBucketLast keyYmdh p.hourly (-1) cur 0 (rest.length + 1)).1 ||
        (evalBucketLast keyYmd p.daily (-1) cur 0 (rest.length + 1)).1 ||
        (evalBucketLast keyYw p.weekly (-1) cur 0 (rest.length + 1)).1 ||
        (evalBucketLast keyYm p.monthly (-1) cur 0 (rest.length + 1)).1 ||
        (evalBucketLast keyY p.yearly (-1) cur 0 (rest.length + 1)).1) = true := by
      rcases hact with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · simp [hstep keyAlways p.last (by simp [h]) (by simp [keyAlways])]
      · simp [hstep keyAlways p.last (by simp [h]) (by simp [keyAlways])]
      · simp [hstep keyYmdh p.hourly (by simp [h]) h1]
      · simp [hstep keyYmdh p.hourly (by simp [h]) h1]
      · simp [hstep keyYmd p.daily (by simp [h]) h2]
      · simp [hstep keyYmd p.daily (by simp [h]) h2]
      · simp [hstep keyYw p.weekly (by simp [h]) h3]
      · simp [hstep keyYw p.weekly (by simp [h]) h3]
      · simp [hstep keyYm p.monthly (by simp [h]) h4]
      · simp [hstep keyYm p.monthly (by simp [h]) h4]
      · simp [hstep keyY p.yearly (by simp [h]) h5]
      · simp [hstep keyY p.yearly (by simp [h]) h5]
    simp only [initPolicyState]
    simp only [Bool.or_eq_true] at hor ⊢
    rcases hor with (((((h | h) | h) | h) | h) | h) <;> simp [h]

end ResticCheck.Proofs
