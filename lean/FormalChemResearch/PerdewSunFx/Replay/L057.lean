module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F033
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F033
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece4_0a : ℕ := eval% splitWord true false base4_0
theorem eq4_0a : splitWord true false base4_0 = piece4_0a := by decide +kernel
@[expose] def piece4_0aa : ℕ := eval% splitWord true false piece4_0a
theorem eq4_0aa : splitWord true false piece4_0a = piece4_0aa := by decide +kernel
@[expose] def piece4_0aaa : ℕ := eval% splitWord true false piece4_0aa
theorem eq4_0aaa : splitWord true false piece4_0aa = piece4_0aaa := by decide +kernel
@[expose] def piece4_0aaaa : ℕ := eval% splitWord true false piece4_0aaa
theorem eq4_0aaaa : splitWord true false piece4_0aaa = piece4_0aaaa := by decide +kernel
@[expose] def piece4_0aaaaa : ℕ := eval% splitWord true false piece4_0aaaa
theorem eq4_0aaaaa : splitWord true false piece4_0aaaa = piece4_0aaaaa := by decide +kernel
@[expose] def piece4_0aaaaaa : ℕ := eval% splitWord true false piece4_0aaaaa
theorem eq4_0aaaaaa : splitWord true false piece4_0aaaaa = piece4_0aaaaaa := by decide +kernel
@[expose] def piece4_0aaaaaaa : ℕ := eval% splitWord true false piece4_0aaaaaa
theorem eq4_0aaaaaaa : splitWord true false piece4_0aaaaaa = piece4_0aaaaaaa := by decide +kernel
@[expose] def piece4_0aaaaaaaa : ℕ := eval% splitWord true false piece4_0aaaaaaa
theorem eq4_0aaaaaaaa : splitWord true false piece4_0aaaaaaa = piece4_0aaaaaaaa := by decide +kernel
@[expose] def piece4_0aaaaaaaaa : ℕ := eval% splitWord true false piece4_0aaaaaaaa
theorem eq4_0aaaaaaaaa : splitWord true false piece4_0aaaaaaaa = piece4_0aaaaaaaaa := by decide +kernel
@[expose] def plan4_0aaaaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true .tail (.branch true (.pay 50167074479682) (.pay 166548429728580))) (.curve 3204)) (.curve 3072)) (.curve 2887))
theorem leaf4_0aaaaaaaaa : check false plan4_0aaaaaaaaa ⟨283065188352,351583338496,0,69861376⟩ piece4_0aaaaaaaaa = true :=
  by decide +kernel

@[expose] def piece4_0aaaaaaaab : ℕ := eval% splitWord true true piece4_0aaaaaaaa
theorem eq4_0aaaaaaaab : splitWord true true piece4_0aaaaaaaa = piece4_0aaaaaaaab := by decide +kernel
@[expose] def plan4_0aaaaaaaab : Plan := (.branch true (.curve 2860) (.pay 1064260964864304))
theorem leaf4_0aaaaaaaab : check false plan4_0aaaaaaaab ⟨283065188352,351583338496,69861376,139722752⟩ piece4_0aaaaaaaab = true :=
  by decide +kernel

@[expose] def plan4_0aaaaaaaa : Plan := .branch true plan4_0aaaaaaaaa plan4_0aaaaaaaab
theorem leaf4_0aaaaaaaa : check false plan4_0aaaaaaaa ⟨283065188352,351583338496,0,139722752⟩ piece4_0aaaaaaaa = true :=
  fork_pass (by decide +kernel) eq4_0aaaaaaaaa eq4_0aaaaaaaab leaf4_0aaaaaaaaa leaf4_0aaaaaaaab

@[expose] def piece4_0aaaaaaab : ℕ := eval% splitWord true true piece4_0aaaaaaa
theorem eq4_0aaaaaaab : splitWord true true piece4_0aaaaaaa = piece4_0aaaaaaab := by decide +kernel
@[expose] def plan4_0aaaaaaab : Plan := (.branch true (.pay 880146335423267) (.pay 917662359020979))
theorem leaf4_0aaaaaaab : check false plan4_0aaaaaaab ⟨283065188352,351583338496,139722752,279445504⟩ piece4_0aaaaaaab = true :=
  by decide +kernel

@[expose] def plan4_0aaaaaaa : Plan := .branch true plan4_0aaaaaaaa plan4_0aaaaaaab
theorem leaf4_0aaaaaaa : check false plan4_0aaaaaaa ⟨283065188352,351583338496,0,279445504⟩ piece4_0aaaaaaa = true :=
  fork_pass (by decide +kernel) eq4_0aaaaaaaa eq4_0aaaaaaab leaf4_0aaaaaaaa leaf4_0aaaaaaab

@[expose] def piece4_0aaaaaab : ℕ := eval% splitWord true true piece4_0aaaaaa
theorem eq4_0aaaaaab : splitWord true true piece4_0aaaaaa = piece4_0aaaaaab := by decide +kernel
@[expose] def plan4_0aaaaaab : Plan := (.curve 2216)
theorem leaf4_0aaaaaab : check false plan4_0aaaaaab ⟨283065188352,351583338496,279445504,558891008⟩ piece4_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan4_0aaaaaa : Plan := .branch true plan4_0aaaaaaa plan4_0aaaaaab
theorem leaf4_0aaaaaa : check false plan4_0aaaaaa ⟨283065188352,351583338496,0,558891008⟩ piece4_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq4_0aaaaaaa eq4_0aaaaaab leaf4_0aaaaaaa leaf4_0aaaaaab

@[expose] def piece4_0aaaaab : ℕ := eval% splitWord true true piece4_0aaaaa
theorem eq4_0aaaaab : splitWord true true piece4_0aaaaa = piece4_0aaaaab := by decide +kernel
@[expose] def plan4_0aaaaab : Plan := (.curve 1902)
theorem leaf4_0aaaaab : check false plan4_0aaaaab ⟨283065188352,351583338496,558891008,1117782016⟩ piece4_0aaaaab = true :=
  by decide +kernel

@[expose] def plan4_0aaaaa : Plan := .branch true plan4_0aaaaaa plan4_0aaaaab
theorem leaf4_0aaaaa : check false plan4_0aaaaa ⟨283065188352,351583338496,0,1117782016⟩ piece4_0aaaaa = true :=
  fork_pass (by decide +kernel) eq4_0aaaaaa eq4_0aaaaab leaf4_0aaaaaa leaf4_0aaaaab

@[expose] def piece4_0aaaab : ℕ := eval% splitWord true true piece4_0aaaa
theorem eq4_0aaaab : splitWord true true piece4_0aaaa = piece4_0aaaab := by decide +kernel
@[expose] def plan4_0aaaab : Plan := (.curve 1564)
theorem leaf4_0aaaab : check false plan4_0aaaab ⟨283065188352,351583338496,1117782016,2235564032⟩ piece4_0aaaab = true :=
  by decide +kernel

@[expose] def plan4_0aaaa : Plan := .branch true plan4_0aaaaa plan4_0aaaab
theorem leaf4_0aaaa : check false plan4_0aaaa ⟨283065188352,351583338496,0,2235564032⟩ piece4_0aaaa = true :=
  fork_pass (by decide +kernel) eq4_0aaaaa eq4_0aaaab leaf4_0aaaaa leaf4_0aaaab

@[expose] def piece4_0aaab : ℕ := eval% splitWord true true piece4_0aaa
theorem eq4_0aaab : splitWord true true piece4_0aaa = piece4_0aaab := by decide +kernel
@[expose] def plan4_0aaab : Plan := (.curve 1164)
theorem leaf4_0aaab : check false plan4_0aaab ⟨283065188352,351583338496,2235564032,4471128064⟩ piece4_0aaab = true :=
  by decide +kernel

@[expose] def plan4_0aaa : Plan := .branch true plan4_0aaaa plan4_0aaab
theorem leaf4_0aaa : check false plan4_0aaa ⟨283065188352,351583338496,0,4471128064⟩ piece4_0aaa = true :=
  fork_pass (by decide +kernel) eq4_0aaaa eq4_0aaab leaf4_0aaaa leaf4_0aaab

@[expose] def piece4_0aab : ℕ := eval% splitWord true true piece4_0aa
theorem eq4_0aab : splitWord true true piece4_0aa = piece4_0aab := by decide +kernel
@[expose] def plan4_0aab : Plan := (.curve 795)
theorem leaf4_0aab : check false plan4_0aab ⟨283065188352,351583338496,4471128064,8942256128⟩ piece4_0aab = true :=
  by decide +kernel

@[expose] def plan4_0aa : Plan := .branch true plan4_0aaa plan4_0aab
theorem leaf4_0aa : check false plan4_0aa ⟨283065188352,351583338496,0,8942256128⟩ piece4_0aa = true :=
  fork_pass (by decide +kernel) eq4_0aaa eq4_0aab leaf4_0aaa leaf4_0aab

@[expose] def piece4_0ab : ℕ := eval% splitWord true true piece4_0a
theorem eq4_0ab : splitWord true true piece4_0a = piece4_0ab := by decide +kernel
@[expose] def plan4_0ab : Plan := (.curve 580)
theorem leaf4_0ab : check false plan4_0ab ⟨283065188352,351583338496,8942256128,17884512256⟩ piece4_0ab = true :=
  by decide +kernel

@[expose] def plan4_0a : Plan := .branch true plan4_0aa plan4_0ab
theorem leaf4_0a : check false plan4_0a ⟨283065188352,351583338496,0,17884512256⟩ piece4_0a = true :=
  fork_pass (by decide +kernel) eq4_0aa eq4_0ab leaf4_0aa leaf4_0ab

@[expose] def piece4_0b : ℕ := eval% splitWord true true base4_0
theorem eq4_0b : splitWord true true base4_0 = piece4_0b := by decide +kernel
@[expose] def plan4_0b : Plan := (.branch true (.branch true (.curve 740) (.branch true (.curve 1063) (.branch false (.branch true (.branch true (.curve 2135) (.curve 2211)) (.curve 1847)) (.curve 1409)))) (.curve 598))
theorem leaf4_0b : check false plan4_0b ⟨283065188352,351583338496,17884512256,35769024512⟩ piece4_0b = true :=
  by decide +kernel

@[expose] def plan4_0 : Plan := .branch true plan4_0a plan4_0b
theorem leaf4_0 : check false plan4_0 ⟨283065188352,351583338496,0,35769024512⟩ base4_0 = true :=
  fork_pass (by decide +kernel) eq4_0a eq4_0b leaf4_0a leaf4_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
