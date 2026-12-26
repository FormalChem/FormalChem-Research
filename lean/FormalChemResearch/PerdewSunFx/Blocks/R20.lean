module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR20 : List ℤ := eval% panelsOf false (compress (radialRows (1060320051200,1077097267200)))

theorem checkedR20 : pass false (radialRows (1060320051200,1077097267200)) dataR20 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
