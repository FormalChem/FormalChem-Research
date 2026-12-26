module

public import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA17 : List ℤ := eval% panelsOf true (compress (angularRows (678604832768,729070698496)))

theorem checkedA17 : pass true (angularRows (678604832768,729070698496)) dataA17 = true := by
  rw [← backward_eq]
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
