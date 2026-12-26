module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F048
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F048
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece5_42a : ℕ := eval% splitWord false false base5_42
theorem eq5_42a : splitWord false false base5_42 = piece5_42a := by decide +kernel
@[expose] def plan5_42a : Plan := (.branch true (.branch false (.branch true .plain (.curve 1068)) .plain) (.branch false (.curve 633) (.branch true (.curve 1026) (.curve 1134))))
theorem leaf5_42a : check true plan5_42a ⟨351583338496,385104216064,678604832768,729070698496⟩ piece5_42a = true :=
  by decide +kernel

@[expose] def piece5_42b : ℕ := eval% splitWord false true base5_42
theorem eq5_42b : splitWord false true base5_42 = piece5_42b := by decide +kernel
@[expose] def plan5_42b : Plan := (.branch true .plain (.branch false (.branch true (.curve 981) .plain) (.branch true .plain (.curve 1139))))
theorem leaf5_42b : check true plan5_42b ⟨385104216064,418625093632,678604832768,729070698496⟩ piece5_42b = true :=
  by decide +kernel

@[expose] def plan5_42 : Plan := .branch false plan5_42a plan5_42b
theorem leaf5_42 : check true plan5_42 ⟨351583338496,418625093632,678604832768,729070698496⟩ base5_42 = true :=
  fork_pass (by decide +kernel) eq5_42a eq5_42b leaf5_42a leaf5_42b

end FormalChemResearch.PerdewSunFx.D128.Replay
