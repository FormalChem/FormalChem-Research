module

public import FormalChemResearch.PerdewSunFx.MiddleWords
public import FormalChemResearch.PerdewSunFx.Stored1
public import FormalChemResearch.PerdewSunFx.Blocks.A11
meta import FormalChemResearch.PerdewSunFx.MiddleWords
meta import FormalChemResearch.PerdewSunFx.Stored1
meta import FormalChemResearch.PerdewSunFx.Blocks.A11
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataM111 : List ℤ := eval% midWords mat1 dataA11

theorem checkedM111 : middleCheck mat1 dataA11 dataM111 = true := by
  rw [← midCheck_eq]
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
