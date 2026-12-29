import ResticCheck

open ResticCheck
open ResticCheck.Proofs

private def printAudit : IO UInt32 := do
  IO.println "restic snapshot_policy.go (eba42dac) vs doc/060_forget.rst audit\n"

  let (k1, r1) := applyPolicy mixedTzNow addDateCutoff keepDaily3 mixedTzSnapshots
  let (sk1, sr1) := applyPolicySpec mixedTzNow addDateCutoff keepDaily3 mixedTzSnapshots
  IO.println "Finding 1 (PROVED): --keep-daily 3 with mixed timezone offsets"
  IO.println s!"  restic keeps:   {k1.map Snapshot.id}  (removes {r1.map Snapshot.id})"
  IO.println s!"  doc spec keeps: {sk1.map Snapshot.id}  (removes {sr1.map Snapshot.id})"
  IO.println "  Why: list is sorted by UTC instant while `b.Last` tracks only one local-TZ key.\n"

  let (_, r2) := applyPolicy futureNow addDateCutoff keepWithinDaily7d futureTwoSameDay
  IO.println "Finding 2a (PROVED): --keep-within-daily 7d removes future-dated snapshot"
  IO.println s!"  restic removes: {r2.map Snapshot.id} (strictly after `now`)"
  IO.println "  Doc claim: all --keep-{within-,}* options ignore future snapshots and will not remove them.\n"

  let (_, r3) := applyPolicy futureNow addDateCutoff keepWithinDaily7d futureEvictsPast
  IO.println "Finding 2b (PROVED): same-day future snapshot evicts past snapshot under --keep-within-daily 7d"
  IO.println s!"  restic removes: {r3.map Snapshot.id}\n"

  let mar31 := daysFromCivil 2026 3 31 * 86400 + 43200
  let apr01 := daysFromCivil 2026 4 1 * 86400 + 43200
  let (y1, m1, d1) := civilFromDays (addDateCutoff { months := 1 } mar31 / 86400)
  let (y2, m2, d2) := civilFromDays (addDateCutoff { months := 1 } apr01 / 86400)
  IO.println "Finding 3 (PROVED, related to PR #22223): Go AddDate cutoff non-monotonicity for --keep-within 1m"
  IO.println s!"  latest=2026-03-31 -> cutoff={y1}-{m1}-{d1}"
  IO.println s!"  latest=2026-04-01 -> cutoff={y2}-{m2}-{d2} (moved 2 days earlier)\n"

  IO.println "Proved guarantees (zero sorry):"
  IO.println "  - keepByBucketLast_eq_Set_of_nonInc: val != b.Last matches seen-set spec when keys are non-negative and non-increasing."
  IO.println "  - keepByBucketLast_mono: increasing a bucket count (or setting unlimited) never removes a kept snapshot."
  IO.println "  - keepWithin_keeps_inside_window / keepWithin_keeps_all_future: plain --keep-within keeps window and future snapshots."
  return 0

private def checkScenario (path : String) : IO UInt32 := do
  let raw ← try
    IO.FS.readFile path
  catch e =>
    IO.eprintln s!"Failed to read '{path}': {e}"
    return 2
  let (now, policy, snaps) ← match parseScenario raw with
    | .ok v => pure v
    | .error e =>
      IO.eprintln s!"Invalid scenario JSON: {e}"
      return 2
  let (rk, rr) := applyPolicy now addDateCutoff policy snaps
  let (sk, sr) := applyPolicySpec now addDateCutoff policy snaps
  let rkIds := rk.map Snapshot.id
  let skIds := sk.map Snapshot.id
  IO.println s!"restic keeps:   {rkIds}"
  IO.println s!"restic removes: {rr.map Snapshot.id}"
  if rkIds == skIds then
    IO.println "OK: restic matches the doc-faithful spec on this scenario."
    return 0
  else
    IO.println s!"DIVERGENCE from doc-faithful spec!"
    IO.println s!"  doc spec keeps:   {skIds}"
    IO.println s!"  doc spec removes: {sr.map Snapshot.id}"
    let droppedByRestic := skIds.filter (fun id => !rkIds.contains id)
    let extraKeptByRestic := rkIds.filter (fun id => !skIds.contains id)
    if !droppedByRestic.isEmpty then
      IO.println s!"  spec kept, restic removed: {droppedByRestic}"
    if !extraKeptByRestic.isEmpty then
      IO.println s!"  restic kept, spec removed: {extraKeptByRestic}"
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--audit"] => printAudit
  | [path] => checkScenario path
  | _ =>
    IO.eprintln "Usage:\n  restic-check --audit\n  restic-check <scenario.json>\n\nExit codes: 0 = match/audit ok, 1 = divergence from doc spec, 2 = error"
    return 2
