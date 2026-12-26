module

public import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA24 : List ℤ := eval% panelsOf true (compress (angularRows (1089445298176,1099511627776)))

theorem checkedA24 : pass true (angularRows (1089445298176,1099511627776)) dataA24 = true := by
  rw [← backward_eq]
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
