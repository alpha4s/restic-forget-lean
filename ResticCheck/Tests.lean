import ResticCheck.Model
import ResticCheck.Proofs

namespace ResticCheck.Tests

open ResticCheck

private def utcSnap (id : String) (yr mo day hr : Int) : Snapshot :=
  let ts := daysFromCivil yr mo day * 86400 + hr * 3600
  let ymd := yr * 10000 + mo * 100 + day
  -- Week numbers only needed for weekly tests; distinct monotonically here.
  let yw := yr * 100 + (if mo == 4 && day ≤ 27 then 17 else 18)
  { id, ts, ymdh := ymd * 100 + hr, ymd, yw, ym := yr * 100 + mo, y := yr }

/-- Exact 11-snapshot worked example from `doc/060_forget.rst` lines 296–368. -/
def docsExample : List Snapshot := [
  utcSnap "60e5c031" 2025 4 21 11,
  utcSnap "1dccffe9" 2025 4 22 11,
  utcSnap "90a5c949" 2025 4 23 11,
  utcSnap "79580708" 2025 4 24 11,
  utcSnap "8a603ddf" 2025 4 25 11,
  utcSnap "ae33bf10" 2025 4 25 23,
  utcSnap "fb8b1418" 2025 4 28 11,
  utcSnap "1db188b4" 2025 4 29 11,
  utcSnap "7baa4f28" 2025 5 1 11,
  utcSnap "05c48af3" 2025 5 2 11,
  utcSnap "ad72e262" 2025 5 2 23
]

def docsNow : Int := daysFromCivil 2025 5 3 * 86400

-- Matches `restic forget --keep-daily 5 --dry-run` in doc/060_forget.rst
#guard (applyPolicy docsNow addDateCutoff { daily := 5 } docsExample).1.map Snapshot.id ==
  ["ad72e262", "7baa4f28", "1db188b4", "fb8b1418", "ae33bf10"]

-- Matches `restic forget --keep-within-daily 7d --dry-run` in doc/060_forget.rst
#guard (applyPolicy docsNow addDateCutoff { withinDaily := { days := 7 } } docsExample).1.map Snapshot.id ==
  ["ad72e262", "7baa4f28", "1db188b4", "fb8b1418"]

-- Go AddDate normalization checks (including leap year 2024-02-29 -> 2023-03-01)
#guard addDateCutoff { years := 1 } (daysFromCivil 2024 2 29 * 86400) == daysFromCivil 2023 3 1 * 86400
#guard addDateCutoff { months := 1 } (daysFromCivil 2026 3 31 * 86400) == daysFromCivil 2026 3 3 * 86400
#guard addDateCutoff { months := 1 } (daysFromCivil 2026 4 1 * 86400) == daysFromCivil 2026 3 1 * 86400

end ResticCheck.Tests
