module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR11 : List ℤ := eval% panelsOf false (compress (radialRows (721755832320,774167855104)))

theorem checkedR11 : pass false (radialRows (721755832320,774167855104)) dataR11 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
