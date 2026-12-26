module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR22 : List ℤ := eval% panelsOf false (compress (radialRows (1089311080448,1096961490944)))

theorem checkedR22 : pass false (radialRows (1089311080448,1096961490944)) dataR22 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
