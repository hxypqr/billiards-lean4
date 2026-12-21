import Lean
import Billiards

/-! Check transitive dependencies of every theorem in the local modules. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless (`Billiards).isPrefixOf modName do continue
    let mut count : Nat := 0
    for c in env.header.moduleData[i]!.constants do
      if let .axiomInfo _ := c then
        throwError "Local axiom {c.name}"
      if !c.isTheorem then continue
      for ax in (← collectAxioms c.name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {c.name}"
      count := count + 1
    logInfo m!"{modName} checked {count} theorem declarations"
    checked := checked + count
  if checked == 0 then throwError "No project theorems found"
  logInfo m!"Checked {checked} theorem declarations in total"
