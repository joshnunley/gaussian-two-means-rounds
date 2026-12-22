import RoundBase
import RoundSlope
import RoundCurvature
import RoundGap
import RoundCrossing
import RoundContact
import RoundVerification
import RoundBalance
import RoundDeletion
import RoundCenters
import RoundAssigned
import RoundFlip
import RoundTail
import RoundLoss
import RoundVariation
import RoundTrim
import RoundTriangle
import RoundConverse
import RoundShift
import RoundTaper
import RoundSchedule
import RoundLimits
import RoundReturn
import RoundOptima
import RoundMild
import Std.Data.HashSet
open Lean
/-! Visits every constant of this library and of the companion modules that it uses, and then every
constant that any of them depends on, Mathlib and Lean included. Rejects any project axiom, and any
axiom outside `propext`, `Classical.choice` and `Quot.sound` among all of them. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let project (m : Name) : Bool :=
    let s := m.toString
    s.startsWith "Round" || s.startsWith "Access" || s.startsWith "Pursuit"
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[]
  let mut files := 0
  let mut count := 0
  let mut proofs := 0
  for i in [:mods.size] do
    let m := mods[i]!
    if project m then
      files := files + 1
      let entries := env.header.moduleData[i]!.constants
      let mut here := 0
      for ci in entries do
        if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
        if ci.isTheorem then here := here + 1
        unless seen.contains ci.name do
          seen := seen.insert ci.name
          todo := todo.push ci.name
      IO.println s!"MODULE {m} {entries.size} {here}"
      count := count + entries.size
      proofs := proofs + here
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    let some ci := env.checked.get.find? c | throwError "Missing constant {c}"
    if let .axiomInfo _ := ci then
      unless c == `propext || c == `Classical.choice || c == `Quot.sound do
        throwError "Unexpected axiom {c}"
      axioms := axioms.push c
    let mut refs := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then refs := refs ++ v.getUsedConstants
    if let .inductInfo v := ci then refs := refs ++ v.ctors.toArray
    for r in refs do
      unless seen.contains r do
        seen := seen.insert r
        todo := todo.push r
  IO.println s!"PASS {files} modules, {count} entries, {proofs} theorem entries, axioms {axioms.qsort Name.lt}"
