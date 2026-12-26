module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR12 : List ℤ := eval% panelsOf false (compress (radialRows (774167855104,823358652416)))

theorem checkedR12 : pass false (radialRows (774167855104,823358652416)) dataR12 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
