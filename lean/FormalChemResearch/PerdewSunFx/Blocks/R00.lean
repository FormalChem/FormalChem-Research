module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR00 : List ℤ := eval% panelsOf false (compress (radialRows (0,71538049024)))

theorem checkedR00 : pass false (radialRows (0,71538049024)) dataR00 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
