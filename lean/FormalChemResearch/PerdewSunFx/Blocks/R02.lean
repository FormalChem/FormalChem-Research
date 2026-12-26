module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR02 : List ℤ := eval% panelsOf false (compress (radialRows (142740553728,213339078656)))

theorem checkedR02 : pass false (radialRows (142740553728,213339078656)) dataR02 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
