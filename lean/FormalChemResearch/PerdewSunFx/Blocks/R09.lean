module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR09 : List ℤ := eval% panelsOf false (compress (radialRows (607939198976,666256801792)))

theorem checkedR09 : pass false (radialRows (607939198976,666256801792)) dataR09 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
