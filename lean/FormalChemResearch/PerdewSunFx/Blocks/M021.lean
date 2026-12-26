module

public import FormalChemResearch.PerdewSunFx.MiddleWords
public import FormalChemResearch.PerdewSunFx.Stored0
public import FormalChemResearch.PerdewSunFx.Blocks.A21
meta import FormalChemResearch.PerdewSunFx.MiddleWords
meta import FormalChemResearch.PerdewSunFx.Stored0
meta import FormalChemResearch.PerdewSunFx.Blocks.A21
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataM021 : List ℤ := eval% midWords mat0 dataA21

theorem checkedM021 : middleCheck mat0 dataA21 dataM021 = true := by
  rw [← midCheck_eq]
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
