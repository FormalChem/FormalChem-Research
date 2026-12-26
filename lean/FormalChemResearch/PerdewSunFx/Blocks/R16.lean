module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR16 : List ℤ := eval% panelsOf false (compress (radialRows (949187772416,983346184192)))

theorem checkedR16 : pass false (radialRows (949187772416,983346184192)) dataR16 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
