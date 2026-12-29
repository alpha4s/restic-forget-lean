# restic-check

Formal **Lean 4** audit and differential checker for [`restic`](https://github.com/restic/restic)'s backup-retention logic (`internal/data/snapshot_policy.go`, commit `eba42dac` / `v0.20.0`) against `doc/060_forget.rst`.

Zero Mathlib, zero external packages (uses Lean 4's built-in `Lean.Data.Json`).

## Trust Boundary
- **Proved in Lean 4:** All findings and guarantees in `ResticCheck/Proofs.lean` hold for the Lean mirror (`applyPolicy`, `applyPolicySpec`, `addDateCutoff`) with zero `sorry` and standard axioms only.
- **Reproduced in real `restic v0.20.0`:** All findings and the 11-snapshot `doc/060_forget.rst` example pass directly against unmodified `github.com/restic/restic/internal/data.ApplyPolicy` via [repro_test.go](repro_test.go) (`go test -v ./internal/data -run TestLeanAudit`). Full input-space equivalence between Go and the Lean mirror is still assumed.

## Verified Findings (`snapshot_policy.go` vs. `doc/060_forget.rst`)
1. **Mixed timezone offsets violate `--keep-daily` (`restic_mixed_tz_violates_keep_daily`):** `sort.Stable` sorts by UTC instant while `b.Last` tracks only one stored local-timezone key. Four snapshots whose dates alternate `Dec 29 → Dec 28 → Dec 29` cause `--keep-daily 3` to keep **two** `Dec 29` backups and delete the only `Dec 27` backup.
   - Also proved: when bucket keys are non-negative and non-increasing (e.g. a single fixed timezone), `val != b.Last` **matches** the full seen-set spec identically (`keepByBucketLast_eq_Set_of_nonInc`), explaining why UTC golden tests miss this.
2. **`--keep-within-daily` removes future snapshots (`restic_within_daily_removes_future`, `restic_future_evicts_past_snapshot`):** Although `doc/060_forget.rst` states all `--keep-{within-,}*` options ignore future snapshots and will not remove them, `bucketsWithin` does not skip `cur.Time.After(now)`. Two future snapshots on the same day delete the earlier one; a same-day future snapshot can also evict a real past snapshot from earlier that day.
   - Also proved: plain `--keep-within` **does** keep all future snapshots (`keepWithin_keeps_all_future`, assuming `now ≥ 0001-01-01` and `cutoff d l ≤ l`).
3. **Go `AddDate` cutoff moves backward (`addDate_1m_nonmonotone`, related to PR `#22223`):** For `--keep-within 1m`, `latest = 2026-03-31` yields cutoff `2026-03-03`, while `latest = 2026-04-01` yields cutoff `2026-03-01` (2 days earlier).

Also proved (holds universally): `keepByBucketLast_mono`, `keepWithin_keeps_inside_window`, `keep_nonempty_of_active_bucket`.

## Build & Run
```powershell
lake build
.\.lake\build\bin\restic-check.exe --audit
.\.lake\build\bin\restic-check.exe examples\mixed-tz.json
.\.lake\build\bin\restic-check.exe examples\future-within-daily.json
```

Exit codes for scenario JSON: `0` = matches doc-faithful spec, `1` = divergence found, `2` = error.
