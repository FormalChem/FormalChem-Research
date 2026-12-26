module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR07 : List ℤ := eval% panelsOf false (compress (radialRows (483854909440,547071459328)))

theorem checkedR07 : pass false (radialRows (483854909440,547071459328)) dataR07 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
