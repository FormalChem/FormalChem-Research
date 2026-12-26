module

public import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA07 : List ℤ := eval% panelsOf true (compress (angularRows (254745247744,292728864768)))

theorem checkedA07 : pass true (angularRows (254745247744,292728864768)) dataA07 = true := by
  rw [← backward_eq]
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
