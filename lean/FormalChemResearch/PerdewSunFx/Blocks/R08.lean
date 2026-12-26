module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR08 : List ℤ := eval% panelsOf false (compress (radialRows (547071459328,607939198976)))

theorem checkedR08 : pass false (radialRows (547071459328,607939198976)) dataR08 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
