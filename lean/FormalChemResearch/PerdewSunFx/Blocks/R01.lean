module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR01 : List ℤ := eval% panelsOf false (compress (radialRows (71538049024,142740553728)))

theorem checkedR01 : pass false (radialRows (71538049024,142740553728)) dataR01 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
