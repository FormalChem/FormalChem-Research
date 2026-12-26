module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F127
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F127
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece22_0a : ℕ := eval% splitWord true false base22_0
theorem eq22_0a : splitWord true false base22_0 = piece22_0a := by decide +kernel
@[expose] def piece22_0aa : ℕ := eval% splitWord true false piece22_0a
theorem eq22_0aa : splitWord true false piece22_0a = piece22_0aa := by decide +kernel
@[expose] def piece22_0aaa : ℕ := eval% splitWord true false piece22_0aa
theorem eq22_0aaa : splitWord true false piece22_0aa = piece22_0aaa := by decide +kernel
@[expose] def piece22_0aaaa : ℕ := eval% splitWord true false piece22_0aaa
theorem eq22_0aaaa : splitWord true false piece22_0aaa = piece22_0aaaa := by decide +kernel
@[expose] def piece22_0aaaaa : ℕ := eval% splitWord true false piece22_0aaaa
theorem eq22_0aaaaa : splitWord true false piece22_0aaaa = piece22_0aaaaa := by decide +kernel
@[expose] def piece22_0aaaaaa : ℕ := eval% splitWord true false piece22_0aaaaa
theorem eq22_0aaaaaa : splitWord true false piece22_0aaaaa = piece22_0aaaaaa := by decide +kernel
@[expose] def piece22_0aaaaaaa : ℕ := eval% splitWord true false piece22_0aaaaaa
theorem eq22_0aaaaaaa : splitWord true false piece22_0aaaaaa = piece22_0aaaaaaa := by decide +kernel
@[expose] def plan22_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 3029678073852852411)) (.pay 7480467875470155131)) (.pay 20631104541803950674)) (.pay 20010514007315208204)) (.pay 47217168224394337533)) (.pay 4168099732166418690))
theorem leaf22_0aaaaaaa : check false plan22_0aaaaaaa ⟨1089311080448,1096961490944,0,279445504⟩ piece22_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece22_0aaaaaab : ℕ := eval% splitWord true true piece22_0aaaaaa
theorem eq22_0aaaaaab : splitWord true true piece22_0aaaaaa = piece22_0aaaaaab := by decide +kernel
@[expose] def plan22_0aaaaaab : Plan := (.pay 126890767876180649)
theorem leaf22_0aaaaaab : check false plan22_0aaaaaab ⟨1089311080448,1096961490944,279445504,558891008⟩ piece22_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan22_0aaaaaa : Plan := .branch true plan22_0aaaaaaa plan22_0aaaaaab
theorem leaf22_0aaaaaa : check false plan22_0aaaaaa ⟨1089311080448,1096961490944,0,558891008⟩ piece22_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq22_0aaaaaaa eq22_0aaaaaab leaf22_0aaaaaaa leaf22_0aaaaaab

@[expose] def piece22_0aaaaab : ℕ := eval% splitWord true true piece22_0aaaaa
theorem eq22_0aaaaab : splitWord true true piece22_0aaaaa = piece22_0aaaaab := by decide +kernel
@[expose] def plan22_0aaaaab : Plan := (.pay 4495164476110893)
theorem leaf22_0aaaaab : check false plan22_0aaaaab ⟨1089311080448,1096961490944,558891008,1117782016⟩ piece22_0aaaaab = true :=
  by decide +kernel

@[expose] def plan22_0aaaaa : Plan := .branch true plan22_0aaaaaa plan22_0aaaaab
theorem leaf22_0aaaaa : check false plan22_0aaaaa ⟨1089311080448,1096961490944,0,1117782016⟩ piece22_0aaaaa = true :=
  fork_pass (by decide +kernel) eq22_0aaaaaa eq22_0aaaaab leaf22_0aaaaaa leaf22_0aaaaab

@[expose] def piece22_0aaaab : ℕ := eval% splitWord true true piece22_0aaaa
theorem eq22_0aaaab : splitWord true true piece22_0aaaa = piece22_0aaaab := by decide +kernel
@[expose] def plan22_0aaaab : Plan := (.pay 133040374103103)
theorem leaf22_0aaaab : check false plan22_0aaaab ⟨1089311080448,1096961490944,1117782016,2235564032⟩ piece22_0aaaab = true :=
  by decide +kernel

@[expose] def plan22_0aaaa : Plan := .branch true plan22_0aaaaa plan22_0aaaab
theorem leaf22_0aaaa : check false plan22_0aaaa ⟨1089311080448,1096961490944,0,2235564032⟩ piece22_0aaaa = true :=
  fork_pass (by decide +kernel) eq22_0aaaaa eq22_0aaaab leaf22_0aaaaa leaf22_0aaaab

@[expose] def piece22_0aaab : ℕ := eval% splitWord true true piece22_0aaa
theorem eq22_0aaab : splitWord true true piece22_0aaa = piece22_0aaab := by decide +kernel
@[expose] def plan22_0aaab : Plan := (.pay 16630046764768)
theorem leaf22_0aaab : check false plan22_0aaab ⟨1089311080448,1096961490944,2235564032,4471128064⟩ piece22_0aaab = true :=
  by decide +kernel

@[expose] def plan22_0aaa : Plan := .branch true plan22_0aaaa plan22_0aaab
theorem leaf22_0aaa : check false plan22_0aaa ⟨1089311080448,1096961490944,0,4471128064⟩ piece22_0aaa = true :=
  fork_pass (by decide +kernel) eq22_0aaaa eq22_0aaab leaf22_0aaaa leaf22_0aaab

@[expose] def piece22_0aab : ℕ := eval% splitWord true true piece22_0aa
theorem eq22_0aab : splitWord true true piece22_0aa = piece22_0aab := by decide +kernel
@[expose] def plan22_0aab : Plan := (.pay 2078755847401)
theorem leaf22_0aab : check false plan22_0aab ⟨1089311080448,1096961490944,4471128064,8942256128⟩ piece22_0aab = true :=
  by decide +kernel

@[expose] def plan22_0aa : Plan := .branch true plan22_0aaa plan22_0aab
theorem leaf22_0aa : check false plan22_0aa ⟨1089311080448,1096961490944,0,8942256128⟩ piece22_0aa = true :=
  fork_pass (by decide +kernel) eq22_0aaa eq22_0aab leaf22_0aaa leaf22_0aab

@[expose] def piece22_0ab : ℕ := eval% splitWord true true piece22_0a
theorem eq22_0ab : splitWord true true piece22_0a = piece22_0ab := by decide +kernel
@[expose] def plan22_0ab : Plan := (.pay 259844485833)
theorem leaf22_0ab : check false plan22_0ab ⟨1089311080448,1096961490944,8942256128,17884512256⟩ piece22_0ab = true :=
  by decide +kernel

@[expose] def plan22_0a : Plan := .branch true plan22_0aa plan22_0ab
theorem leaf22_0a : check false plan22_0a ⟨1089311080448,1096961490944,0,17884512256⟩ piece22_0a = true :=
  fork_pass (by decide +kernel) eq22_0aa eq22_0ab leaf22_0aa leaf22_0ab

@[expose] def piece22_0b : ℕ := eval% splitWord true true base22_0
theorem eq22_0b : splitWord true true base22_0 = piece22_0b := by decide +kernel
@[expose] def plan22_0b : Plan := (.curve 447)
theorem leaf22_0b : check false plan22_0b ⟨1089311080448,1096961490944,17884512256,35769024512⟩ piece22_0b = true :=
  by decide +kernel

@[expose] def plan22_0 : Plan := .branch true plan22_0a plan22_0b
theorem leaf22_0 : check false plan22_0 ⟨1089311080448,1096961490944,0,35769024512⟩ base22_0 = true :=
  fork_pass (by decide +kernel) eq22_0a eq22_0b leaf22_0a leaf22_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
