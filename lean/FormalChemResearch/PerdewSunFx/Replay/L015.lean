module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F008
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F008
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece1_0a : ℕ := eval% splitWord true false base1_0
theorem eq1_0a : splitWord true false base1_0 = piece1_0a := by decide +kernel
@[expose] def piece1_0aa : ℕ := eval% splitWord true false piece1_0a
theorem eq1_0aa : splitWord true false piece1_0a = piece1_0aa := by decide +kernel
@[expose] def piece1_0aaa : ℕ := eval% splitWord true false piece1_0aa
theorem eq1_0aaa : splitWord true false piece1_0aa = piece1_0aaa := by decide +kernel
@[expose] def piece1_0aaaa : ℕ := eval% splitWord true false piece1_0aaa
theorem eq1_0aaaa : splitWord true false piece1_0aaa = piece1_0aaaa := by decide +kernel
@[expose] def piece1_0aaaaa : ℕ := eval% splitWord true false piece1_0aaaa
theorem eq1_0aaaaa : splitWord true false piece1_0aaaa = piece1_0aaaaa := by decide +kernel
@[expose] def piece1_0aaaaaa : ℕ := eval% splitWord true false piece1_0aaaaa
theorem eq1_0aaaaaa : splitWord true false piece1_0aaaaa = piece1_0aaaaaa := by decide +kernel
@[expose] def piece1_0aaaaaaa : ℕ := eval% splitWord true false piece1_0aaaaaa
theorem eq1_0aaaaaaa : splitWord true false piece1_0aaaaaa = piece1_0aaaaaaa := by decide +kernel
@[expose] def piece1_0aaaaaaaa : ℕ := eval% splitWord true false piece1_0aaaaaaa
theorem eq1_0aaaaaaaa : splitWord true false piece1_0aaaaaaa = piece1_0aaaaaaaa := by decide +kernel
@[expose] def plan1_0aaaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.branch true (.curve 3308) (.curve 3311))) (.curve 3201)) (.curve 3069)) (.curve 2884)) (.curve 2710))
theorem leaf1_0aaaaaaaa : check false plan1_0aaaaaaaa ⟨71538049024,142740553728,0,139722752⟩ piece1_0aaaaaaaa = true :=
  by decide +kernel

@[expose] def piece1_0aaaaaaab : ℕ := eval% splitWord true true piece1_0aaaaaaa
theorem eq1_0aaaaaaab : splitWord true true piece1_0aaaaaaa = piece1_0aaaaaaab := by decide +kernel
@[expose] def plan1_0aaaaaaab : Plan := (.branch true (.curve 2640) (.curve 2715))
theorem leaf1_0aaaaaaab : check false plan1_0aaaaaaab ⟨71538049024,142740553728,139722752,279445504⟩ piece1_0aaaaaaab = true :=
  by decide +kernel

@[expose] def plan1_0aaaaaaa : Plan := .branch true plan1_0aaaaaaaa plan1_0aaaaaaab
theorem leaf1_0aaaaaaa : check false plan1_0aaaaaaa ⟨71538049024,142740553728,0,279445504⟩ piece1_0aaaaaaa = true :=
  fork_pass (by decide +kernel) eq1_0aaaaaaaa eq1_0aaaaaaab leaf1_0aaaaaaaa leaf1_0aaaaaaab

@[expose] def piece1_0aaaaaab : ℕ := eval% splitWord true true piece1_0aaaaaa
theorem eq1_0aaaaaab : splitWord true true piece1_0aaaaaa = piece1_0aaaaaab := by decide +kernel
@[expose] def plan1_0aaaaaab : Plan := (.curve 2213)
theorem leaf1_0aaaaaab : check false plan1_0aaaaaab ⟨71538049024,142740553728,279445504,558891008⟩ piece1_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan1_0aaaaaa : Plan := .branch true plan1_0aaaaaaa plan1_0aaaaaab
theorem leaf1_0aaaaaa : check false plan1_0aaaaaa ⟨71538049024,142740553728,0,558891008⟩ piece1_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq1_0aaaaaaa eq1_0aaaaaab leaf1_0aaaaaaa leaf1_0aaaaaab

@[expose] def piece1_0aaaaab : ℕ := eval% splitWord true true piece1_0aaaaa
theorem eq1_0aaaaab : splitWord true true piece1_0aaaaa = piece1_0aaaaab := by decide +kernel
@[expose] def plan1_0aaaaab : Plan := (.curve 1899)
theorem leaf1_0aaaaab : check false plan1_0aaaaab ⟨71538049024,142740553728,558891008,1117782016⟩ piece1_0aaaaab = true :=
  by decide +kernel

@[expose] def plan1_0aaaaa : Plan := .branch true plan1_0aaaaaa plan1_0aaaaab
theorem leaf1_0aaaaa : check false plan1_0aaaaa ⟨71538049024,142740553728,0,1117782016⟩ piece1_0aaaaa = true :=
  fork_pass (by decide +kernel) eq1_0aaaaaa eq1_0aaaaab leaf1_0aaaaaa leaf1_0aaaaab

@[expose] def piece1_0aaaab : ℕ := eval% splitWord true true piece1_0aaaa
theorem eq1_0aaaab : splitWord true true piece1_0aaaa = piece1_0aaaab := by decide +kernel
@[expose] def plan1_0aaaab : Plan := (.curve 1561)
theorem leaf1_0aaaab : check false plan1_0aaaab ⟨71538049024,142740553728,1117782016,2235564032⟩ piece1_0aaaab = true :=
  by decide +kernel

@[expose] def plan1_0aaaa : Plan := .branch true plan1_0aaaaa plan1_0aaaab
theorem leaf1_0aaaa : check false plan1_0aaaa ⟨71538049024,142740553728,0,2235564032⟩ piece1_0aaaa = true :=
  fork_pass (by decide +kernel) eq1_0aaaaa eq1_0aaaab leaf1_0aaaaa leaf1_0aaaab

@[expose] def piece1_0aaab : ℕ := eval% splitWord true true piece1_0aaa
theorem eq1_0aaab : splitWord true true piece1_0aaa = piece1_0aaab := by decide +kernel
@[expose] def plan1_0aaab : Plan := (.curve 1161)
theorem leaf1_0aaab : check false plan1_0aaab ⟨71538049024,142740553728,2235564032,4471128064⟩ piece1_0aaab = true :=
  by decide +kernel

@[expose] def plan1_0aaa : Plan := .branch true plan1_0aaaa plan1_0aaab
theorem leaf1_0aaa : check false plan1_0aaa ⟨71538049024,142740553728,0,4471128064⟩ piece1_0aaa = true :=
  fork_pass (by decide +kernel) eq1_0aaaa eq1_0aaab leaf1_0aaaa leaf1_0aaab

@[expose] def piece1_0aab : ℕ := eval% splitWord true true piece1_0aa
theorem eq1_0aab : splitWord true true piece1_0aa = piece1_0aab := by decide +kernel
@[expose] def plan1_0aab : Plan := (.curve 792)
theorem leaf1_0aab : check false plan1_0aab ⟨71538049024,142740553728,4471128064,8942256128⟩ piece1_0aab = true :=
  by decide +kernel

@[expose] def plan1_0aa : Plan := .branch true plan1_0aaa plan1_0aab
theorem leaf1_0aa : check false plan1_0aa ⟨71538049024,142740553728,0,8942256128⟩ piece1_0aa = true :=
  fork_pass (by decide +kernel) eq1_0aaa eq1_0aab leaf1_0aaa leaf1_0aab

@[expose] def piece1_0ab : ℕ := eval% splitWord true true piece1_0a
theorem eq1_0ab : splitWord true true piece1_0a = piece1_0ab := by decide +kernel
@[expose] def plan1_0ab : Plan := (.curve 572)
theorem leaf1_0ab : check false plan1_0ab ⟨71538049024,142740553728,8942256128,17884512256⟩ piece1_0ab = true :=
  by decide +kernel

@[expose] def plan1_0a : Plan := .branch true plan1_0aa plan1_0ab
theorem leaf1_0a : check false plan1_0a ⟨71538049024,142740553728,0,17884512256⟩ piece1_0a = true :=
  fork_pass (by decide +kernel) eq1_0aa eq1_0ab leaf1_0aa leaf1_0ab

@[expose] def piece1_0b : ℕ := eval% splitWord true true base1_0
theorem eq1_0b : splitWord true true base1_0 = piece1_0b := by decide +kernel
@[expose] def plan1_0b : Plan := (.branch true (.branch true (.branch true (.curve 1051) (.curve 1168)) (.branch true (.curve 1061) (.curve 1175))) (.curve 594))
theorem leaf1_0b : check false plan1_0b ⟨71538049024,142740553728,17884512256,35769024512⟩ piece1_0b = true :=
  by decide +kernel

@[expose] def plan1_0 : Plan := .branch true plan1_0a plan1_0b
theorem leaf1_0 : check false plan1_0 ⟨71538049024,142740553728,0,35769024512⟩ base1_0 = true :=
  fork_pass (by decide +kernel) eq1_0a eq1_0b leaf1_0a leaf1_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
