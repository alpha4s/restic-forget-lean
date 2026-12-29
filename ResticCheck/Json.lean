import Lean.Data.Json
import ResticCheck.Model

namespace ResticCheck

open Lean (Json)

private def getOpt? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok v => some v
  | .error _ => none

private def getNatOr (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match getOpt? j k with
  | none => .ok d
  | some v => v.getNat?.mapError (fun _ => s!"{k}: expected non-negative integer")

private def getIntOr (j : Json) (k : String) (d : Int) : Except String Int :=
  match getOpt? j k with
  | none => .ok d
  | some v => v.getInt?.mapError (fun _ => s!"{k}: expected integer")

private def parseDurationJson (j : Json) (k : String) : Except String Duration := do
  match getOpt? j k with
  | none => return {}
  | some v =>
    let years ← getNatOr v "years" 0
    let months ← getNatOr v "months" 0
    let days ← getNatOr v "days" 0
    let hours ← getNatOr v "hours" 0
    return { years, months, days, hours }

private def parseTagLists (j : Json) : Except String (List (List String)) := do
  match getOpt? j "tags" with
  | none => return []
  | some v =>
    let outer ← v.getArr?.mapError (fun _ => "policy.tags: expected array of string arrays")
    outer.toList.mapM fun innerJ => do
      let inner ← innerJ.getArr?.mapError (fun _ => "policy.tags[]: expected array of strings")
      inner.toList.mapM fun s => s.getStr?.mapError (fun _ => "policy.tags[][]: expected string")

private def parsePolicyJson (j : Json) : Except String Policy := do
  let last ← getIntOr j "last" 0
  let hourly ← getIntOr j "hourly" 0
  let daily ← getIntOr j "daily" 0
  let weekly ← getIntOr j "weekly" 0
  let monthly ← getIntOr j "monthly" 0
  let yearly ← getIntOr j "yearly" 0
  for (name, v) in [("last", last), ("hourly", hourly), ("daily", daily),
                    ("weekly", weekly), ("monthly", monthly), ("yearly", yearly)] do
    if v < -1 then throw s!"policy.{name}: must be >= -1 (-1 means unlimited)"
  let within ← parseDurationJson j "within"
  let withinHourly ← parseDurationJson j "withinHourly"
  let withinDaily ← parseDurationJson j "withinDaily"
  let withinWeekly ← parseDurationJson j "withinWeekly"
  let withinMonthly ← parseDurationJson j "withinMonthly"
  let withinYearly ← parseDurationJson j "withinYearly"
  let tags ← parseTagLists j
  return { last, hourly, daily, weekly, monthly, yearly,
           within, withinHourly, withinDaily, withinWeekly, withinMonthly, withinYearly, tags }

private def parseSnapshotJson (j : Json) : Except String Snapshot := do
  let id ← (← j.getObjVal? "id").getStr?.mapError (fun _ => "snapshot.id: expected string")
  let ts ← (← j.getObjVal? "ts").getInt?.mapError (fun _ => "snapshot.ts: expected integer Unix seconds")
  let ymdh ← (← j.getObjVal? "ymdh").getInt?.mapError (fun _ => "snapshot.ymdh: expected YYYYMMDDHH")
  let ymd ← (← j.getObjVal? "ymd").getInt?.mapError (fun _ => "snapshot.ymd: expected YYYYMMDD")
  let yw ← (← j.getObjVal? "yw").getInt?.mapError (fun _ => "snapshot.yw: expected YYYYWW")
  let ym ← (← j.getObjVal? "ym").getInt?.mapError (fun _ => "snapshot.ym: expected YYYYMM")
  let y ← (← j.getObjVal? "y").getInt?.mapError (fun _ => "snapshot.y: expected YYYY")
  let tags ← match getOpt? j "tags" with
    | none => pure []
    | some v =>
      let arr ← v.getArr?.mapError (fun _ => "snapshot.tags: expected array of strings")
      arr.toList.mapM fun s => s.getStr?.mapError (fun _ => "snapshot.tags[]: expected string")
  return { id, ts, ymdh, ymd, yw, ym, y, tags }

def parseScenario (input : String) : Except String (Int × Policy × List Snapshot) := do
  let root ← Json.parse input
  let now ← (← root.getObjVal? "now").getInt?.mapError (fun _ => "now: expected integer Unix seconds")
  let polJ ← root.getObjVal? "policy"
  let policy ← parsePolicyJson polJ
  let snapsArr ← (← root.getObjVal? "snapshots").getArr?.mapError (fun _ => "snapshots: expected array")
  let snapshots ← snapsArr.toList.mapM parseSnapshotJson
  return (now, policy, snapshots)

end ResticCheck
