module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F094
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F094
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece12_2a : ℕ := eval% splitWord true false base12_2
theorem eq12_2a : splitWord true false base12_2 = piece12_2a := by decide +kernel
@[expose] def piece12_2aa : ℕ := eval% splitWord true false piece12_2a
theorem eq12_2aa : splitWord true false piece12_2a = piece12_2aa := by decide +kernel
@[expose] def piece12_2aaa : ℕ := eval% splitWord false false piece12_2aa
theorem eq12_2aaa : splitWord false false piece12_2aa = piece12_2aaa := by decide +kernel
@[expose] def plan12_2aaa : Plan := (.branch true (.branch false (.curve 1183) (.pay 2779853816957)) (.branch false (.curve 1239) (.branch true (.curve 1776) (.branch false (.curve 1970) (.curve 2057)))))
theorem leaf12_2aaa : check false plan12_2aaa ⟨774167855104,798763253760,71605157888,80597745664⟩ piece12_2aaa = true :=
  by decide +kernel

@[expose] def piece12_2aab : ℕ := eval% splitWord false true piece12_2aa
theorem eq12_2aab : splitWord false true piece12_2aa = piece12_2aab := by decide +kernel
@[expose] def plan12_2aab : Plan := (.branch true (.branch false (.branch true (.pay 2197980410032) (.branch false (.curve 1950) (.curve 2030))) (.curve 1327)) (.curve 1125))
theorem leaf12_2aab : check false plan12_2aab ⟨798763253760,823358652416,71605157888,80597745664⟩ piece12_2aab = true :=
  by decide +kernel

@[expose] def plan12_2aa : Plan := .branch false plan12_2aaa plan12_2aab
theorem leaf12_2aa : check false plan12_2aa ⟨774167855104,823358652416,71605157888,80597745664⟩ piece12_2aa = true :=
  fork_pass (by decide +kernel) eq12_2aaa eq12_2aab leaf12_2aaa leaf12_2aab

@[expose] def piece12_2ab : ℕ := eval% splitWord true true piece12_2a
theorem eq12_2ab : splitWord true true piece12_2a = piece12_2ab := by decide +kernel
@[expose] def plan12_2ab : Plan := (.branch false (.branch true (.branch false (.curve 1196) (.curve 1316)) (.curve 1099)) (.branch true (.branch false (.curve 1218) (.curve 1338)) (.curve 1151)))
theorem leaf12_2ab : check false plan12_2ab ⟨774167855104,823358652416,80597745664,89590333440⟩ piece12_2ab = true :=
  by decide +kernel

@[expose] def plan12_2a : Plan := .branch true plan12_2aa plan12_2ab
theorem leaf12_2a : check false plan12_2a ⟨774167855104,823358652416,71605157888,89590333440⟩ piece12_2a = true :=
  fork_pass (by decide +kernel) eq12_2aa eq12_2ab leaf12_2aa leaf12_2ab

@[expose] def piece12_2b : ℕ := eval% splitWord true true base12_2
theorem eq12_2b : splitWord true true base12_2 = piece12_2b := by decide +kernel
@[expose] def plan12_2b : Plan := (.curve 438)
theorem leaf12_2b : check false plan12_2b ⟨774167855104,823358652416,89590333440,107575508992⟩ piece12_2b = true :=
  by decide +kernel

@[expose] def plan12_2 : Plan := .branch true plan12_2a plan12_2b
theorem leaf12_2 : check false plan12_2 ⟨774167855104,823358652416,71605157888,107575508992⟩ base12_2 = true :=
  fork_pass (by decide +kernel) eq12_2a eq12_2b leaf12_2a leaf12_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
