import Conjectures.FancherHorowitz.FixedWDAndSI1
import Lean

/-! Inspect all imported constants by defining module, including private and
compiler-generated declarations. The summary module only contains imports. -/

open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut deps : Std.HashSet Name := {}
  let mut count := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Conjectures.FancherHorowitz.FixedWDAndSI1).isPrefixOf mod do continue
    count := count + 1
    for decl in data.constants do
      seen := seen.insert decl.name
      for dep in ← Lean.collectAxioms decl.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected dependency {dep} in {decl.name}"
        deps := deps.insert dep
    IO.println s!"{mod} declarations={data.constants.size}"
  if seen.isEmpty then throwError "No declarations found"
  IO.println s!"Lean.collectAxioms modules={count} unique={seen.size} union={deps.toList} nonstandard=0"
