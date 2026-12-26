module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR13 : List ℤ := eval% panelsOf false (compress (radialRows (823358652416,869059788800)))

theorem checkedR13 : pass false (radialRows (823358652416,869059788800)) dataR13 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
