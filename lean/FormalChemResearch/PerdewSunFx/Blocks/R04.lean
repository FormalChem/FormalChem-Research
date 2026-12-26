module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR04 : List ℤ := eval% panelsOf false (compress (radialRows (283065188352,351583338496)))

theorem checkedR04 : pass false (radialRows (283065188352,351583338496)) dataR04 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
