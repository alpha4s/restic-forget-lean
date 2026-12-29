# SPEC — `restic forget` Retention Audit & Checker

Target: `restic/restic` commit `eba42dac704a9731a134ac915a2b21b7bfb8faae` (`v0.20.0`)
- Implementation: `internal/data/snapshot_policy.go` (`ApplyPolicy`, `findLatestTimestamp`, lines 148–310)
- Sorting: `internal/data/snapshot.go` (`Snapshots.Less`: `sn[i].Time.After(sn[j].Time)`)
- Validation: `cmd/restic/cmd_forget.go` (`verifyForgetOptions`: counts `≥ -1`, non-negative durations)
- Docs: `doc/060_forget.rst` (lines 173–221)

**Trust boundary:**
- **Proved in Lean 4:** Every counterexample and theorem in `ResticCheck/Proofs.lean` holds on the Lean model (`applyPolicy`, `applyPolicySpec`, `addDateCutoff`) with zero `sorry` and standard axioms only.
- **Reproduced in real Go:** All 3 findings and the 11-snapshot `doc/060_forget.rst` example were reproduced directly against unmodified `restic v0.20.0` (`9c88ff76`, `internal/data.ApplyPolicy`) via `repro_test.go` (`go test -v ./internal/data -run TestLeanAudit`, PASS in 3.46s). Still assumed: full equivalence across arbitrary inputs beyond the tested cases.

## Documented Promises Checked
1. **Calendar buckets (`doc/060_forget.rst#L179`):** `--keep-daily n`: *"for the last `n` days which have one or more snapshots, keep only the most recent one for each day."* (And analogously hourly/weekly/monthly/yearly.)
   - **Status: VIOLATED** under mixed stored timezone offsets (`restic_mixed_tz_violates_keep_daily`).
   - **Status: PROVED** when bucket keys are non-negative and non-increasing, e.g. a single fixed timezone (`keepByBucketLast_eq_Set_of_nonInc`).
2. **Future timestamps (`doc/060_forget.rst#L209-L211`):** *"All duration related options (`--keep-{within-,}*`) ignore snapshots with a timestamp in the future (relative to when the `forget` command is run) and these snapshots will hence not be removed."*
   - **Status: HOLDS** for plain `--keep-within` (`keepWithin_keeps_all_future`, assuming `now ≥ 0001-01-01` and `cutoff d l ≤ l`).
   - **Status: VIOLATED** for `--keep-within-{hourly,daily,weekly,monthly,yearly}` (`restic_within_daily_removes_future` and `restic_future_evicts_past_snapshot`).
3. **Duration cutoff monotonicity:** A later `latest` snapshot should not move `--keep-within` cutoff backward.
   - **Status: VIOLATED** by Go `AddDate` normalization (`addDate_1m_nonmonotone`: `2026-03-31 - 1m = 2026-03-03`, while `2026-04-01 - 1m = 2026-03-01`; related to open PR `#22223`).
4. **Bucket monotonicity & non-emptiness:**
   - **Status: PROVED** (`keepByBucketLast_mono`, `keep_nonempty_of_active_bucket`, `keepWithin_keeps_inside_window`).

## Out of Scope / Assumptions
- Grouping (`--group-by`), storage/deletion, and `Duration` string parsing are excluded (already validated by `cmd_forget.go`).
- Snapshot local-timezone calendar fields (`ymdh`, `ymd`, `yw`, `ym`, `y`) are supplied precomputed to match Go's stored `time.Time` offset.
- `addDateCutoff` computes Go's `AddDate` in UTC; local-timezone DST shifts on `AddDate` itself are noted in `#2233` and not re-modeled inside `addDateCutoff`.
- Exact `sn.ts == now`: Go uses strict `Before(now)` in `findLatestTimestamp`, so a snapshot stamped at exactly `now` is excluded from `latest`.
- `oldest` exception on `unlimited` (`-1`): when `nr == len(list) - 1`, `snapshot_policy.go` still keeps the oldest snapshot even if its bucket matches the previous one.
