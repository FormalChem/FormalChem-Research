module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F016
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F016
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece2_0a : ℕ := eval% splitWord true false base2_0
theorem eq2_0a : splitWord true false base2_0 = piece2_0a := by decide +kernel
@[expose] def piece2_0aa : ℕ := eval% splitWord true false piece2_0a
theorem eq2_0aa : splitWord true false piece2_0a = piece2_0aa := by decide +kernel
@[expose] def piece2_0aaa : ℕ := eval% splitWord true false piece2_0aa
theorem eq2_0aaa : splitWord true false piece2_0aa = piece2_0aaa := by decide +kernel
@[expose] def piece2_0aaaa : ℕ := eval% splitWord true false piece2_0aaa
theorem eq2_0aaaa : splitWord true false piece2_0aaa = piece2_0aaaa := by decide +kernel
@[expose] def piece2_0aaaaa : ℕ := eval% splitWord true false piece2_0aaaa
theorem eq2_0aaaaa : splitWord true false piece2_0aaaa = piece2_0aaaaa := by decide +kernel
@[expose] def piece2_0aaaaaa : ℕ := eval% splitWord true false piece2_0aaaaa
theorem eq2_0aaaaaa : splitWord true false piece2_0aaaaa = piece2_0aaaaaa := by decide +kernel
@[expose] def piece2_0aaaaaaa : ℕ := eval% splitWord true false piece2_0aaaaaa
theorem eq2_0aaaaaaa : splitWord true false piece2_0aaaaaa = piece2_0aaaaaaa := by decide +kernel
@[expose] def piece2_0aaaaaaaa : ℕ := eval% splitWord true false piece2_0aaaaaaa
theorem eq2_0aaaaaaaa : splitWord true false piece2_0aaaaaaa = piece2_0aaaaaaaa := by decide +kernel
@[expose] def plan2_0aaaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.branch true (.pay 43575636320372) (.pay 133441392554353))) (.curve 3202)) (.curve 3070)) (.curve 2885)) (.curve 2711))
theorem leaf2_0aaaaaaaa : check false plan2_0aaaaaaaa ⟨142740553728,213339078656,0,139722752⟩ piece2_0aaaaaaaa = true :=
  by decide +kernel

@[expose] def piece2_0aaaaaaab : ℕ := eval% splitWord true true piece2_0aaaaaaa
theorem eq2_0aaaaaaab : splitWord true true piece2_0aaaaaaa = piece2_0aaaaaaab := by decide +kernel
@[expose] def plan2_0aaaaaaab : Plan := (.branch true (.curve 2641) (.curve 2716))
theorem leaf2_0aaaaaaab : check false plan2_0aaaaaaab ⟨142740553728,213339078656,139722752,279445504⟩ piece2_0aaaaaaab = true :=
  by decide +kernel

@[expose] def plan2_0aaaaaaa : Plan := .branch true plan2_0aaaaaaaa plan2_0aaaaaaab
theorem leaf2_0aaaaaaa : check false plan2_0aaaaaaa ⟨142740553728,213339078656,0,279445504⟩ piece2_0aaaaaaa = true :=
  fork_pass (by decide +kernel) eq2_0aaaaaaaa eq2_0aaaaaaab leaf2_0aaaaaaaa leaf2_0aaaaaaab

@[expose] def piece2_0aaaaaab : ℕ := eval% splitWord true true piece2_0aaaaaa
theorem eq2_0aaaaaab : splitWord true true piece2_0aaaaaa = piece2_0aaaaaab := by decide +kernel
@[expose] def plan2_0aaaaaab : Plan := (.curve 2214)
theorem leaf2_0aaaaaab : check false plan2_0aaaaaab ⟨142740553728,213339078656,279445504,558891008⟩ piece2_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan2_0aaaaaa : Plan := .branch true plan2_0aaaaaaa plan2_0aaaaaab
theorem leaf2_0aaaaaa : check false plan2_0aaaaaa ⟨142740553728,213339078656,0,558891008⟩ piece2_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq2_0aaaaaaa eq2_0aaaaaab leaf2_0aaaaaaa leaf2_0aaaaaab

@[expose] def piece2_0aaaaab : ℕ := eval% splitWord true true piece2_0aaaaa
theorem eq2_0aaaaab : splitWord true true piece2_0aaaaa = piece2_0aaaaab := by decide +kernel
@[expose] def plan2_0aaaaab : Plan := (.curve 1900)
theorem leaf2_0aaaaab : check false plan2_0aaaaab ⟨142740553728,213339078656,558891008,1117782016⟩ piece2_0aaaaab = true :=
  by decide +kernel

@[expose] def plan2_0aaaaa : Plan := .branch true plan2_0aaaaaa plan2_0aaaaab
theorem leaf2_0aaaaa : check false plan2_0aaaaa ⟨142740553728,213339078656,0,1117782016⟩ piece2_0aaaaa = true :=
  fork_pass (by decide +kernel) eq2_0aaaaaa eq2_0aaaaab leaf2_0aaaaaa leaf2_0aaaaab

@[expose] def piece2_0aaaab : ℕ := eval% splitWord true true piece2_0aaaa
theorem eq2_0aaaab : splitWord true true piece2_0aaaa = piece2_0aaaab := by decide +kernel
@[expose] def plan2_0aaaab : Plan := (.curve 1562)
theorem leaf2_0aaaab : check false plan2_0aaaab ⟨142740553728,213339078656,1117782016,2235564032⟩ piece2_0aaaab = true :=
  by decide +kernel

@[expose] def plan2_0aaaa : Plan := .branch true plan2_0aaaaa plan2_0aaaab
theorem leaf2_0aaaa : check false plan2_0aaaa ⟨142740553728,213339078656,0,2235564032⟩ piece2_0aaaa = true :=
  fork_pass (by decide +kernel) eq2_0aaaaa eq2_0aaaab leaf2_0aaaaa leaf2_0aaaab

@[expose] def piece2_0aaab : ℕ := eval% splitWord true true piece2_0aaa
theorem eq2_0aaab : splitWord true true piece2_0aaa = piece2_0aaab := by decide +kernel
@[expose] def plan2_0aaab : Plan := (.curve 1162)
theorem leaf2_0aaab : check false plan2_0aaab ⟨142740553728,213339078656,2235564032,4471128064⟩ piece2_0aaab = true :=
  by decide +kernel

@[expose] def plan2_0aaa : Plan := .branch true plan2_0aaaa plan2_0aaab
theorem leaf2_0aaa : check false plan2_0aaa ⟨142740553728,213339078656,0,4471128064⟩ piece2_0aaa = true :=
  fork_pass (by decide +kernel) eq2_0aaaa eq2_0aaab leaf2_0aaaa leaf2_0aaab

@[expose] def piece2_0aab : ℕ := eval% splitWord true true piece2_0aa
theorem eq2_0aab : splitWord true true piece2_0aa = piece2_0aab := by decide +kernel
@[expose] def plan2_0aab : Plan := (.curve 793)
theorem leaf2_0aab : check false plan2_0aab ⟨142740553728,213339078656,4471128064,8942256128⟩ piece2_0aab = true :=
  by decide +kernel

@[expose] def plan2_0aa : Plan := .branch true plan2_0aaa plan2_0aab
theorem leaf2_0aa : check false plan2_0aa ⟨142740553728,213339078656,0,8942256128⟩ piece2_0aa = true :=
  fork_pass (by decide +kernel) eq2_0aaa eq2_0aab leaf2_0aaa leaf2_0aab

@[expose] def piece2_0ab : ℕ := eval% splitWord true true piece2_0a
theorem eq2_0ab : splitWord true true piece2_0a = piece2_0ab := by decide +kernel
@[expose] def plan2_0ab : Plan := (.curve 575)
theorem leaf2_0ab : check false plan2_0ab ⟨142740553728,213339078656,8942256128,17884512256⟩ piece2_0ab = true :=
  by decide +kernel

@[expose] def plan2_0a : Plan := .branch true plan2_0aa plan2_0ab
theorem leaf2_0a : check false plan2_0a ⟨142740553728,213339078656,0,17884512256⟩ piece2_0a = true :=
  fork_pass (by decide +kernel) eq2_0aa eq2_0ab leaf2_0aa leaf2_0ab

@[expose] def piece2_0b : ℕ := eval% splitWord true true base2_0
theorem eq2_0b : splitWord true true base2_0 = piece2_0b := by decide +kernel
@[expose] def piece2_0ba : ℕ := eval% splitWord true false piece2_0b
theorem eq2_0ba : splitWord true false piece2_0b = piece2_0ba := by decide +kernel
@[expose] def piece2_0baa : ℕ := eval% splitWord true false piece2_0ba
theorem eq2_0baa : splitWord true false piece2_0ba = piece2_0baa := by decide +kernel
@[expose] def plan2_0baa : Plan := (.curve 737)
theorem leaf2_0baa : check false plan2_0baa ⟨142740553728,213339078656,17884512256,22355640320⟩ piece2_0baa = true :=
  by decide +kernel

@[expose] def piece2_0bab : ℕ := eval% splitWord true true piece2_0ba
theorem eq2_0bab : splitWord true true piece2_0ba = piece2_0bab := by decide +kernel
@[expose] def plan2_0bab : Plan := (.branch true (.branch true (.curve 1491) (.branch false (.curve 1636) (.branch true (.curve 2133) (.curve 2209)))) (.branch true (.branch false (.curve 1605) (.curve 1672)) (.curve 1570)))
theorem leaf2_0bab : check false plan2_0bab ⟨142740553728,213339078656,22355640320,26826768384⟩ piece2_0bab = true :=
  by decide +kernel

@[expose] def plan2_0ba : Plan := .branch true plan2_0baa plan2_0bab
theorem leaf2_0ba : check false plan2_0ba ⟨142740553728,213339078656,17884512256,26826768384⟩ piece2_0ba = true :=
  fork_pass (by decide +kernel) eq2_0baa eq2_0bab leaf2_0baa leaf2_0bab

@[expose] def piece2_0bb : ℕ := eval% splitWord true true piece2_0b
theorem eq2_0bb : splitWord true true piece2_0b = piece2_0bb := by decide +kernel
@[expose] def plan2_0bb : Plan := (.curve 595)
theorem leaf2_0bb : check false plan2_0bb ⟨142740553728,213339078656,26826768384,35769024512⟩ piece2_0bb = true :=
  by decide +kernel

@[expose] def plan2_0b : Plan := .branch true plan2_0ba plan2_0bb
theorem leaf2_0b : check false plan2_0b ⟨142740553728,213339078656,17884512256,35769024512⟩ piece2_0b = true :=
  fork_pass (by decide +kernel) eq2_0ba eq2_0bb leaf2_0ba leaf2_0bb

@[expose] def plan2_0 : Plan := .branch true plan2_0a plan2_0b
theorem leaf2_0 : check false plan2_0 ⟨142740553728,213339078656,0,35769024512⟩ base2_0 = true :=
  fork_pass (by decide +kernel) eq2_0a eq2_0b leaf2_0a leaf2_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
