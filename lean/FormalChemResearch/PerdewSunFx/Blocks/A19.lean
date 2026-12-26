module

public import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA19 : List ℤ := eval% panelsOf true (compress (angularRows (781751156736,836914642944)))

theorem checkedA19 : pass true (angularRows (781751156736,836914642944)) dataA19 = true := by
  rw [← backward_eq]
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
