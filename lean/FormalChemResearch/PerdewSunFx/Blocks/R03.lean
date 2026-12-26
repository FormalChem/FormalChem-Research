module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR03 : List ℤ := eval% panelsOf false (compress (radialRows (213339078656,283065188352)))

theorem checkedR03 : pass false (radialRows (213339078656,283065188352)) dataR03 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
