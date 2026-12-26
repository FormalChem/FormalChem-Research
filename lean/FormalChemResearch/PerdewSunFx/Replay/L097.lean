module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F058
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F058
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece7_0a : ℕ := eval% splitWord true false base7_0
theorem eq7_0a : splitWord true false base7_0 = piece7_0a := by decide +kernel
@[expose] def piece7_0aa : ℕ := eval% splitWord true false piece7_0a
theorem eq7_0aa : splitWord true false piece7_0a = piece7_0aa := by decide +kernel
@[expose] def piece7_0aaa : ℕ := eval% splitWord true false piece7_0aa
theorem eq7_0aaa : splitWord true false piece7_0aa = piece7_0aaa := by decide +kernel
@[expose] def piece7_0aaaa : ℕ := eval% splitWord true false piece7_0aaa
theorem eq7_0aaaa : splitWord true false piece7_0aaa = piece7_0aaaa := by decide +kernel
@[expose] def piece7_0aaaaa : ℕ := eval% splitWord true false piece7_0aaaa
theorem eq7_0aaaaa : splitWord true false piece7_0aaaa = piece7_0aaaaa := by decide +kernel
@[expose] def piece7_0aaaaaa : ℕ := eval% splitWord true false piece7_0aaaaa
theorem eq7_0aaaaaa : splitWord true false piece7_0aaaaa = piece7_0aaaaaa := by decide +kernel
@[expose] def piece7_0aaaaaaa : ℕ := eval% splitWord true false piece7_0aaaaaa
theorem eq7_0aaaaaaa : splitWord true false piece7_0aaaaaa = piece7_0aaaaaaa := by decide +kernel
@[expose] def plan7_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 207894356705232)) (.pay 360345298128134)) (.pay 657068652842651)) (.pay 885404739644204)) (.pay 585126943764617)) (.pay 1129662011438231))
theorem leaf7_0aaaaaaa : check false plan7_0aaaaaaa ⟨483854909440,547071459328,0,279445504⟩ piece7_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece7_0aaaaaab : ℕ := eval% splitWord true true piece7_0aaaaaa
theorem eq7_0aaaaaab : splitWord true true piece7_0aaaaaa = piece7_0aaaaaab := by decide +kernel
@[expose] def plan7_0aaaaaab : Plan := (.pay 1424840749501269)
theorem leaf7_0aaaaaab : check false plan7_0aaaaaab ⟨483854909440,547071459328,279445504,558891008⟩ piece7_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan7_0aaaaaa : Plan := .branch true plan7_0aaaaaaa plan7_0aaaaaab
theorem leaf7_0aaaaaa : check false plan7_0aaaaaa ⟨483854909440,547071459328,0,558891008⟩ piece7_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq7_0aaaaaaa eq7_0aaaaaab leaf7_0aaaaaaa leaf7_0aaaaaab

@[expose] def piece7_0aaaaab : ℕ := eval% splitWord true true piece7_0aaaaa
theorem eq7_0aaaaab : splitWord true true piece7_0aaaaa = piece7_0aaaaab := by decide +kernel
@[expose] def plan7_0aaaaab : Plan := (.pay 2619808978756916)
theorem leaf7_0aaaaab : check false plan7_0aaaaab ⟨483854909440,547071459328,558891008,1117782016⟩ piece7_0aaaaab = true :=
  by decide +kernel

@[expose] def plan7_0aaaaa : Plan := .branch true plan7_0aaaaaa plan7_0aaaaab
theorem leaf7_0aaaaa : check false plan7_0aaaaa ⟨483854909440,547071459328,0,1117782016⟩ piece7_0aaaaa = true :=
  fork_pass (by decide +kernel) eq7_0aaaaaa eq7_0aaaaab leaf7_0aaaaaa leaf7_0aaaaab

@[expose] def piece7_0aaaab : ℕ := eval% splitWord true true piece7_0aaaa
theorem eq7_0aaaab : splitWord true true piece7_0aaaa = piece7_0aaaab := by decide +kernel
@[expose] def plan7_0aaaab : Plan := (.pay 5107778641999309)
theorem leaf7_0aaaab : check false plan7_0aaaab ⟨483854909440,547071459328,1117782016,2235564032⟩ piece7_0aaaab = true :=
  by decide +kernel

@[expose] def plan7_0aaaa : Plan := .branch true plan7_0aaaaa plan7_0aaaab
theorem leaf7_0aaaa : check false plan7_0aaaa ⟨483854909440,547071459328,0,2235564032⟩ piece7_0aaaa = true :=
  fork_pass (by decide +kernel) eq7_0aaaaa eq7_0aaaab leaf7_0aaaaa leaf7_0aaaab

@[expose] def piece7_0aaab : ℕ := eval% splitWord true true piece7_0aaa
theorem eq7_0aaab : splitWord true true piece7_0aaa = piece7_0aaab := by decide +kernel
@[expose] def plan7_0aaab : Plan := (.pay 9663278227986092)
theorem leaf7_0aaab : check false plan7_0aaab ⟨483854909440,547071459328,2235564032,4471128064⟩ piece7_0aaab = true :=
  by decide +kernel

@[expose] def plan7_0aaa : Plan := .branch true plan7_0aaaa plan7_0aaab
theorem leaf7_0aaa : check false plan7_0aaa ⟨483854909440,547071459328,0,4471128064⟩ piece7_0aaa = true :=
  fork_pass (by decide +kernel) eq7_0aaaa eq7_0aaab leaf7_0aaaa leaf7_0aaab

@[expose] def piece7_0aab : ℕ := eval% splitWord true true piece7_0aa
theorem eq7_0aab : splitWord true true piece7_0aa = piece7_0aab := by decide +kernel
@[expose] def plan7_0aab : Plan := (.pay 15589365890169755)
theorem leaf7_0aab : check false plan7_0aab ⟨483854909440,547071459328,4471128064,8942256128⟩ piece7_0aab = true :=
  by decide +kernel

@[expose] def plan7_0aa : Plan := .branch true plan7_0aaa plan7_0aab
theorem leaf7_0aa : check false plan7_0aa ⟨483854909440,547071459328,0,8942256128⟩ piece7_0aa = true :=
  fork_pass (by decide +kernel) eq7_0aaa eq7_0aab leaf7_0aaa leaf7_0aab

@[expose] def piece7_0ab : ℕ := eval% splitWord true true piece7_0a
theorem eq7_0ab : splitWord true true piece7_0a = piece7_0ab := by decide +kernel
@[expose] def plan7_0ab : Plan := (.pay 7654654534636283)
theorem leaf7_0ab : check false plan7_0ab ⟨483854909440,547071459328,8942256128,17884512256⟩ piece7_0ab = true :=
  by decide +kernel

@[expose] def plan7_0a : Plan := .branch true plan7_0aa plan7_0ab
theorem leaf7_0a : check false plan7_0a ⟨483854909440,547071459328,0,17884512256⟩ piece7_0a = true :=
  fork_pass (by decide +kernel) eq7_0aa eq7_0ab leaf7_0aa leaf7_0ab

@[expose] def piece7_0b : ℕ := eval% splitWord true true base7_0
theorem eq7_0b : splitWord true true base7_0 = piece7_0b := by decide +kernel
@[expose] def plan7_0b : Plan := (.branch true (.curve 534) (.curve 605))
theorem leaf7_0b : check false plan7_0b ⟨483854909440,547071459328,17884512256,35769024512⟩ piece7_0b = true :=
  by decide +kernel

@[expose] def plan7_0 : Plan := .branch true plan7_0a plan7_0b
theorem leaf7_0 : check false plan7_0 ⟨483854909440,547071459328,0,35769024512⟩ base7_0 = true :=
  fork_pass (by decide +kernel) eq7_0a eq7_0b leaf7_0a leaf7_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
