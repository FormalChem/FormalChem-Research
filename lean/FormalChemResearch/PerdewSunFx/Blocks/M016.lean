module

public import FormalChemResearch.PerdewSunFx.MiddleWords
public import FormalChemResearch.PerdewSunFx.Stored0
public import FormalChemResearch.PerdewSunFx.Blocks.A16
meta import FormalChemResearch.PerdewSunFx.MiddleWords
meta import FormalChemResearch.PerdewSunFx.Stored0
meta import FormalChemResearch.PerdewSunFx.Blocks.A16
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataM016 : List ℤ := eval% midWords mat0 dataA16

theorem checkedM016 : middleCheck mat0 dataA16 dataM016 = true := by
  rw [← midCheck_eq]
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
