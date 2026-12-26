module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA05 : List ℤ := eval% panelsOf true (compress (angularRows (180388626432,217298501632)))

theorem checkedA05 : pass true (angularRows (180388626432,217298501632)) dataA05 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
