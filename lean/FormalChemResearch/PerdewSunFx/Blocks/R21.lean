module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR21 : List ℤ := eval% panelsOf false (compress (radialRows (1077097267200,1089311080448)))

theorem checkedR21 : pass false (radialRows (1077097267200,1089311080448)) dataR21 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
