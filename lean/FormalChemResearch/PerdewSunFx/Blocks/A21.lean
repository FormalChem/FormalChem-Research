module

public import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import FormalChemResearch.PerdewSunFx.AngularSpeed
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA21 : List ℤ := eval% panelsOf true (compress (angularRows (894896701440,956032876544)))

theorem checkedA21 : pass true (angularRows (894896701440,956032876544)) dataA21 = true := by
  rw [← backward_eq]
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
