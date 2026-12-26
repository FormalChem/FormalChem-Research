module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataR05 : List ℤ := eval% panelsOf false (compress (radialRows (351583338496,418625093632)))

theorem checkedR05 : pass false (radialRows (351583338496,418625093632)) dataR05 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
