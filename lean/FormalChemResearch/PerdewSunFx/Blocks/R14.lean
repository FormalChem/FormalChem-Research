module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR14 : List ℤ := eval% panelsOf false (compress (radialRows (869059788800,911069937664)))

theorem checkedR14 : pass false (radialRows (869059788800,911069937664)) dataR14 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
