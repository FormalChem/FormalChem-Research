module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F126
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F126
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece21_0a : ℕ := eval% splitWord true false base21_0
theorem eq21_0a : splitWord true false base21_0 = piece21_0a := by decide +kernel
@[expose] def piece21_0aa : ℕ := eval% splitWord true false piece21_0a
theorem eq21_0aa : splitWord true false piece21_0a = piece21_0aa := by decide +kernel
@[expose] def piece21_0aaa : ℕ := eval% splitWord true false piece21_0aa
theorem eq21_0aaa : splitWord true false piece21_0aa = piece21_0aaa := by decide +kernel
@[expose] def piece21_0aaaa : ℕ := eval% splitWord true false piece21_0aaa
theorem eq21_0aaaa : splitWord true false piece21_0aaa = piece21_0aaaa := by decide +kernel
@[expose] def piece21_0aaaaa : ℕ := eval% splitWord true false piece21_0aaaa
theorem eq21_0aaaaa : splitWord true false piece21_0aaaa = piece21_0aaaaa := by decide +kernel
@[expose] def piece21_0aaaaaa : ℕ := eval% splitWord true false piece21_0aaaaa
theorem eq21_0aaaaaa : splitWord true false piece21_0aaaaa = piece21_0aaaaaa := by decide +kernel
@[expose] def piece21_0aaaaaaa : ℕ := eval% splitWord true false piece21_0aaaaaa
theorem eq21_0aaaaaaa : splitWord true false piece21_0aaaaaa = piece21_0aaaaaaa := by decide +kernel
@[expose] def plan21_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 972078182528277963)) (.pay 1484433077556364027)) (.pay 1320730032664537535)) (.pay 3602001464988204095)) (.pay 9804430757089837366)) (.pay 14776304981208848821))
theorem leaf21_0aaaaaaa : check false plan21_0aaaaaaa ⟨1077097267200,1089311080448,0,279445504⟩ piece21_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece21_0aaaaaab : ℕ := eval% splitWord true true piece21_0aaaaaa
theorem eq21_0aaaaaab : splitWord true true piece21_0aaaaaa = piece21_0aaaaaab := by decide +kernel
@[expose] def plan21_0aaaaaab : Plan := (.pay 8000200819264325157)
theorem leaf21_0aaaaaab : check false plan21_0aaaaaab ⟨1077097267200,1089311080448,279445504,558891008⟩ piece21_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan21_0aaaaaa : Plan := .branch true plan21_0aaaaaaa plan21_0aaaaaab
theorem leaf21_0aaaaaa : check false plan21_0aaaaaa ⟨1077097267200,1089311080448,0,558891008⟩ piece21_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq21_0aaaaaaa eq21_0aaaaaab leaf21_0aaaaaaa leaf21_0aaaaaab

@[expose] def piece21_0aaaaab : ℕ := eval% splitWord true true piece21_0aaaaa
theorem eq21_0aaaaab : splitWord true true piece21_0aaaaa = piece21_0aaaaab := by decide +kernel
@[expose] def plan21_0aaaaab : Plan := (.pay 255277333191874435)
theorem leaf21_0aaaaab : check false plan21_0aaaaab ⟨1077097267200,1089311080448,558891008,1117782016⟩ piece21_0aaaaab = true :=
  by decide +kernel

@[expose] def plan21_0aaaaa : Plan := .branch true plan21_0aaaaaa plan21_0aaaaab
theorem leaf21_0aaaaa : check false plan21_0aaaaa ⟨1077097267200,1089311080448,0,1117782016⟩ piece21_0aaaaa = true :=
  fork_pass (by decide +kernel) eq21_0aaaaaa eq21_0aaaaab leaf21_0aaaaaa leaf21_0aaaaab

@[expose] def piece21_0aaaab : ℕ := eval% splitWord true true piece21_0aaaa
theorem eq21_0aaaab : splitWord true true piece21_0aaaa = piece21_0aaaab := by decide +kernel
@[expose] def plan21_0aaaab : Plan := (.pay 7771487947109093)
theorem leaf21_0aaaab : check false plan21_0aaaab ⟨1077097267200,1089311080448,1117782016,2235564032⟩ piece21_0aaaab = true :=
  by decide +kernel

@[expose] def plan21_0aaaa : Plan := .branch true plan21_0aaaaa plan21_0aaaab
theorem leaf21_0aaaa : check false plan21_0aaaa ⟨1077097267200,1089311080448,0,2235564032⟩ piece21_0aaaa = true :=
  fork_pass (by decide +kernel) eq21_0aaaaa eq21_0aaaab leaf21_0aaaaa leaf21_0aaaab

@[expose] def piece21_0aaab : ℕ := eval% splitWord true true piece21_0aaa
theorem eq21_0aaab : splitWord true true piece21_0aaa = piece21_0aaab := by decide +kernel
@[expose] def plan21_0aaab : Plan := (.pay 275308575983259)
theorem leaf21_0aaab : check false plan21_0aaab ⟨1077097267200,1089311080448,2235564032,4471128064⟩ piece21_0aaab = true :=
  by decide +kernel

@[expose] def plan21_0aaa : Plan := .branch true plan21_0aaaa plan21_0aaab
theorem leaf21_0aaa : check false plan21_0aaa ⟨1077097267200,1089311080448,0,4471128064⟩ piece21_0aaa = true :=
  fork_pass (by decide +kernel) eq21_0aaaa eq21_0aaab leaf21_0aaaa leaf21_0aaab

@[expose] def piece21_0aab : ℕ := eval% splitWord true true piece21_0aa
theorem eq21_0aab : splitWord true true piece21_0aa = piece21_0aab := by decide +kernel
@[expose] def plan21_0aab : Plan := (.pay 8148124150507)
theorem leaf21_0aab : check false plan21_0aab ⟨1077097267200,1089311080448,4471128064,8942256128⟩ piece21_0aab = true :=
  by decide +kernel

@[expose] def plan21_0aa : Plan := .branch true plan21_0aaa plan21_0aab
theorem leaf21_0aa : check false plan21_0aa ⟨1077097267200,1089311080448,0,8942256128⟩ piece21_0aa = true :=
  fork_pass (by decide +kernel) eq21_0aaa eq21_0aab leaf21_0aaa leaf21_0aab

@[expose] def piece21_0ab : ℕ := eval% splitWord true true piece21_0a
theorem eq21_0ab : splitWord true true piece21_0a = piece21_0ab := by decide +kernel
@[expose] def plan21_0ab : Plan := (.pay 1018516771045)
theorem leaf21_0ab : check false plan21_0ab ⟨1077097267200,1089311080448,8942256128,17884512256⟩ piece21_0ab = true :=
  by decide +kernel

@[expose] def plan21_0a : Plan := .branch true plan21_0aa plan21_0ab
theorem leaf21_0a : check false plan21_0a ⟨1077097267200,1089311080448,0,17884512256⟩ piece21_0a = true :=
  fork_pass (by decide +kernel) eq21_0aa eq21_0ab leaf21_0aa leaf21_0ab

@[expose] def piece21_0b : ℕ := eval% splitWord true true base21_0
theorem eq21_0b : splitWord true true base21_0 = piece21_0b := by decide +kernel
@[expose] def plan21_0b : Plan := (.curve 446)
theorem leaf21_0b : check false plan21_0b ⟨1077097267200,1089311080448,17884512256,35769024512⟩ piece21_0b = true :=
  by decide +kernel

@[expose] def plan21_0 : Plan := .branch true plan21_0a plan21_0b
theorem leaf21_0 : check false plan21_0 ⟨1077097267200,1089311080448,0,35769024512⟩ base21_0 = true :=
  fork_pass (by decide +kernel) eq21_0a eq21_0b leaf21_0a leaf21_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
