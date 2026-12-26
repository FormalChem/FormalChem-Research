module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece0_3a : ℕ := eval% splitWord true false base0_3
theorem eq0_3a : splitWord true false base0_3 = piece0_3a := by decide +kernel
@[expose] def piece0_3ab : ℕ := eval% splitWord true true piece0_3a
theorem eq0_3ab : splitWord true true piece0_3a = piece0_3ab := by decide +kernel
@[expose] def piece0_3abb : ℕ := eval% splitWord true true piece0_3ab
theorem eq0_3abb : splitWord true true piece0_3ab = piece0_3abb := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
