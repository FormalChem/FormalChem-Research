module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA02 : List ℤ := eval% panelsOf true (compress (angularRows (71605157888,107575508992)))

theorem checkedA02 : pass true (angularRows (71605157888,107575508992)) dataA02 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
