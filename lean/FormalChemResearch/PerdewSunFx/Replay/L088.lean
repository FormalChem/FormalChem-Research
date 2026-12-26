module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F050
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F050
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece6_3a : ℕ := eval% splitWord true false base6_3
theorem eq6_3a : splitWord true false base6_3 = piece6_3a := by decide +kernel
@[expose] def piece6_3aa : ℕ := eval% splitWord true false piece6_3a
theorem eq6_3aa : splitWord true false piece6_3a = piece6_3aa := by decide +kernel
@[expose] def plan6_3aa : Plan := (.branch false (.branch true (.curve 967) (.curve 1078)) (.branch true (.branch false (.curve 1208) (.curve 1326)) (.curve 1119)))
theorem leaf6_3aa : check false plan6_3aa ⟨418625093632,483854909440,107575508992,116635205632⟩ piece6_3aa = true :=
  by decide +kernel

@[expose] def piece6_3ab : ℕ := eval% splitWord true true piece6_3a
theorem eq6_3ab : splitWord true true piece6_3a = piece6_3ab := by decide +kernel
@[expose] def piece6_3aba : ℕ := eval% splitWord false false piece6_3ab
theorem eq6_3aba : splitWord false false piece6_3ab = piece6_3aba := by decide +kernel
@[expose] def plan6_3aba : Plan := (.branch true (.branch false (.curve 1193) (.branch true (.curve 1757) (.curve 1855))) (.branch false (.curve 1251) (.branch true (.branch false (.curve 1937) (.curve 2015)) (.curve 1882))))
theorem leaf6_3aba : check false plan6_3aba ⟨418625093632,451240001536,116635205632,125694902272⟩ piece6_3aba = true :=
  by decide +kernel

@[expose] def piece6_3abb : ℕ := eval% splitWord false true piece6_3ab
theorem eq6_3abb : splitWord false true piece6_3ab = piece6_3abb := by decide +kernel
@[expose] def plan6_3abb : Plan := (.branch true (.curve 1036) (.curve 1146))
theorem leaf6_3abb : check false plan6_3abb ⟨451240001536,483854909440,116635205632,125694902272⟩ piece6_3abb = true :=
  by decide +kernel

@[expose] def plan6_3ab : Plan := .branch false plan6_3aba plan6_3abb
theorem leaf6_3ab : check false plan6_3ab ⟨418625093632,483854909440,116635205632,125694902272⟩ piece6_3ab = true :=
  fork_pass (by decide +kernel) eq6_3aba eq6_3abb leaf6_3aba leaf6_3abb

@[expose] def plan6_3a : Plan := .branch true plan6_3aa plan6_3ab
theorem leaf6_3a : check false plan6_3a ⟨418625093632,483854909440,107575508992,125694902272⟩ piece6_3a = true :=
  fork_pass (by decide +kernel) eq6_3aa eq6_3ab leaf6_3aa leaf6_3ab

@[expose] def piece6_3b : ℕ := eval% splitWord true true base6_3
theorem eq6_3b : splitWord true true base6_3 = piece6_3b := by decide +kernel
@[expose] def plan6_3b : Plan := (.branch true (.curve 533) (.branch false (.curve 651) (.branch true (.curve 1046) (.curve 1155))))
theorem leaf6_3b : check false plan6_3b ⟨418625093632,483854909440,125694902272,143814295552⟩ piece6_3b = true :=
  by decide +kernel

@[expose] def plan6_3 : Plan := .branch true plan6_3a plan6_3b
theorem leaf6_3 : check false plan6_3 ⟨418625093632,483854909440,107575508992,143814295552⟩ base6_3 = true :=
  fork_pass (by decide +kernel) eq6_3a eq6_3b leaf6_3a leaf6_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
