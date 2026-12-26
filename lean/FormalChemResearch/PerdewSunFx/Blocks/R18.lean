module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR18 : List ℤ := eval% panelsOf false (compress (radialRows (1013343846400,1039046541312)))

theorem checkedR18 : pass false (radialRows (1013343846400,1039046541312)) dataR18 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
