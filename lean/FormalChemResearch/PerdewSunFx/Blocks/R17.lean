module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR17 : List ℤ := eval% panelsOf false (compress (radialRows (983346184192,1013343846400)))

theorem checkedR17 : pass false (radialRows (983346184192,1013343846400)) dataR17 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
