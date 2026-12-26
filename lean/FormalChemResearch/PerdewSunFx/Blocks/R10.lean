module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR10 : List ℤ := eval% panelsOf false (compress (radialRows (666256801792,721755832320)))

theorem checkedR10 : pass false (radialRows (666256801792,721755832320)) dataR10 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
