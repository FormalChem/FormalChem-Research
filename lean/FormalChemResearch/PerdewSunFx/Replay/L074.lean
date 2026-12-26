module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F042
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F042
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece5_3a : ℕ := eval% splitWord true false base5_3
theorem eq5_3a : splitWord true false base5_3 = piece5_3a := by decide +kernel
@[expose] def piece5_3aa : ℕ := eval% splitWord true false piece5_3a
theorem eq5_3aa : splitWord true false piece5_3a = piece5_3aa := by decide +kernel
@[expose] def plan5_3aa : Plan := (.branch false (.branch true (.curve 966) (.curve 1077)) (.curve 663))
theorem leaf5_3aa : check false plan5_3aa ⟨351583338496,418625093632,107575508992,116635205632⟩ piece5_3aa = true :=
  by decide +kernel

@[expose] def piece5_3ab : ℕ := eval% splitWord true true piece5_3a
theorem eq5_3ab : splitWord true true piece5_3a = piece5_3ab := by decide +kernel
@[expose] def plan5_3ab : Plan := (.branch false (.curve 641) (.branch true (.curve 1035) (.branch false (.branch true (.curve 1743) (.curve 1841)) (.curve 1389))))
theorem leaf5_3ab : check false plan5_3ab ⟨351583338496,418625093632,116635205632,125694902272⟩ piece5_3ab = true :=
  by decide +kernel

@[expose] def plan5_3a : Plan := .branch true plan5_3aa plan5_3ab
theorem leaf5_3a : check false plan5_3a ⟨351583338496,418625093632,107575508992,125694902272⟩ piece5_3a = true :=
  fork_pass (by decide +kernel) eq5_3aa eq5_3ab leaf5_3aa leaf5_3ab

@[expose] def piece5_3b : ℕ := eval% splitWord true true base5_3
theorem eq5_3b : splitWord true true base5_3 = piece5_3b := by decide +kernel
@[expose] def plan5_3b : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 1186) (.curve 1310)) (.branch false (.curve 1244) (.curve 1360))) (.branch true (.curve 1019) (.curve 1130))) (.curve 603))
theorem leaf5_3b : check false plan5_3b ⟨351583338496,418625093632,125694902272,143814295552⟩ piece5_3b = true :=
  by decide +kernel

@[expose] def plan5_3 : Plan := .branch true plan5_3a plan5_3b
theorem leaf5_3 : check false plan5_3 ⟨351583338496,418625093632,107575508992,143814295552⟩ base5_3 = true :=
  fork_pass (by decide +kernel) eq5_3a eq5_3b leaf5_3a leaf5_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
