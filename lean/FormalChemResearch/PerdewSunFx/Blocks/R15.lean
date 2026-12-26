module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR15 : List ℤ := eval% panelsOf false (compress (radialRows (911069937664,949187772416)))

theorem checkedR15 : pass false (radialRows (911069937664,949187772416)) dataR15 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
