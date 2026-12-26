module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR19 : List ℤ := eval% panelsOf false (compress (radialRows (1039046541312,1060320051200)))

theorem checkedR19 : pass false (radialRows (1039046541312,1060320051200)) dataR19 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
