module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR23 : List ℤ := eval% panelsOf false (compress (radialRows (1096961490944,1099511627776)))

theorem checkedR23 : pass false (radialRows (1096961490944,1099511627776)) dataR23 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
