module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F100
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F100
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece13_2a : ℕ := eval% splitWord true false base13_2
theorem eq13_2a : splitWord true false base13_2 = piece13_2a := by decide +kernel
@[expose] def piece13_2aa : ℕ := eval% splitWord true false piece13_2a
theorem eq13_2aa : splitWord true false piece13_2a = piece13_2aa := by decide +kernel
@[expose] def plan13_2aa : Plan := (.branch false (.branch true (.pay 1722995232566) (.branch false (.curve 1240) (.curve 1355))) (.curve 668))
theorem leaf13_2aa : check false plan13_2aa ⟨823358652416,869059788800,71605157888,80597745664⟩ piece13_2aa = true :=
  by decide +kernel

@[expose] def piece13_2ab : ℕ := eval% splitWord true true piece13_2a
theorem eq13_2ab : splitWord true true piece13_2a = piece13_2ab := by decide +kernel
@[expose] def plan13_2ab : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 1714) (.branch false (.curve 1948) (.curve 2028))) (.curve 1317)) (.curve 1100)) (.curve 686))
theorem leaf13_2ab : check false plan13_2ab ⟨823358652416,869059788800,80597745664,89590333440⟩ piece13_2ab = true :=
  by decide +kernel

@[expose] def plan13_2a : Plan := .branch true plan13_2aa plan13_2ab
theorem leaf13_2a : check false plan13_2a ⟨823358652416,869059788800,71605157888,89590333440⟩ piece13_2a = true :=
  fork_pass (by decide +kernel) eq13_2aa eq13_2ab leaf13_2aa leaf13_2ab

@[expose] def piece13_2b : ℕ := eval% splitWord true true base13_2
theorem eq13_2b : splitWord true true base13_2 = piece13_2b := by decide +kernel
@[expose] def plan13_2b : Plan := (.curve 439)
theorem leaf13_2b : check false plan13_2b ⟨823358652416,869059788800,89590333440,107575508992⟩ piece13_2b = true :=
  by decide +kernel

@[expose] def plan13_2 : Plan := .branch true plan13_2a plan13_2b
theorem leaf13_2 : check false plan13_2 ⟨823358652416,869059788800,71605157888,107575508992⟩ base13_2 = true :=
  fork_pass (by decide +kernel) eq13_2a eq13_2b leaf13_2a leaf13_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
