import Conjectures.MLIPFaithfulness.Main
import Lean

/-! Inspect both the full namespace and every declaration in the suite's
modules, including the original root namespace, private proofs and generated
auxiliaries. Only the public theorem count excludes generated projections and other
implementation details. -/

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := `Conjectures.MLIPFaithfulness
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Std.HashSet Name := {}
  let mut modules : Std.HashSet Name := {}
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless root.isPrefixOf mod do continue
    modules := modules.insert mod
    for decl in data.constants do
      names := names.insert decl.name
    IO.println s!"{mod} declarations={data.constants.size}"
  for suffix in #[`Defs, `SaddlePersistence, `SaddleCounterexamples, `LinearRanking,
      `OERFaithfulness, `PhysicalDRC, `HERFaithfulness, `KineticsCounterexamples,
      `Transfer, `Main] do
    unless modules.contains (root ++ suffix) do
      throwError "Missing module {root ++ suffix}"
  let allNames := env.constants.fold (init := names) fun acc n _ =>
    if root.isPrefixOf (privateToUserName n) then acc.insert n else acc
  let mut deps : Std.HashSet Name := {}
  let mut theorems : Nat := 0
  for n in allNames do
    if let some (.thmInfo _) := env.find? n then
      unless env.isProjectionFn n || (← liftCoreM (isAutoDeclOrPrivate_Internal n)) do
        theorems := theorems + 1
    for dep in ← Lean.collectAxioms n do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {n}"
      deps := deps.insert dep
  unless deps.size == allowed.size && theorems != 0 do
    throwError "Incomplete audit, public theorems={theorems}, dependencies={deps.toList}"
  IO.println s!"Lean.collectAxioms imported_modules={modules.size} modules_with_audit={modules.size+1}"
  IO.println s!"declarations={allNames.size} public_theorems={theorems} union={allowed.toList} nonstandard=0"
