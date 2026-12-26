module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F087
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F087
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece11_0a : ℕ := eval% splitWord true false base11_0
theorem eq11_0a : splitWord true false base11_0 = piece11_0a := by decide +kernel
@[expose] def piece11_0aa : ℕ := eval% splitWord true false piece11_0a
theorem eq11_0aa : splitWord true false piece11_0a = piece11_0aa := by decide +kernel
@[expose] def piece11_0aaa : ℕ := eval% splitWord true false piece11_0aa
theorem eq11_0aaa : splitWord true false piece11_0aa = piece11_0aaa := by decide +kernel
@[expose] def piece11_0aaaa : ℕ := eval% splitWord true false piece11_0aaa
theorem eq11_0aaaa : splitWord true false piece11_0aaa = piece11_0aaaa := by decide +kernel
@[expose] def piece11_0aaaaa : ℕ := eval% splitWord true false piece11_0aaaa
theorem eq11_0aaaaa : splitWord true false piece11_0aaaa = piece11_0aaaaa := by decide +kernel
@[expose] def piece11_0aaaaaa : ℕ := eval% splitWord true false piece11_0aaaaa
theorem eq11_0aaaaaa : splitWord true false piece11_0aaaaa = piece11_0aaaaaa := by decide +kernel
@[expose] def piece11_0aaaaaaa : ℕ := eval% splitWord true false piece11_0aaaaaa
theorem eq11_0aaaaaaa : splitWord true false piece11_0aaaaaa = piece11_0aaaaaaa := by decide +kernel
@[expose] def plan11_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 211454131556957)) (.pay 367392512328740)) (.pay 670004522583989)) (.pay 902788481765706)) (.pay 3796048913579491)) (.pay 5796828127176753))
theorem leaf11_0aaaaaaa : check false plan11_0aaaaaaa ⟨721755832320,774167855104,0,279445504⟩ piece11_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece11_0aaaaaab : ℕ := eval% splitWord true true piece11_0aaaaaa
theorem eq11_0aaaaaab : splitWord true true piece11_0aaaaaa = piece11_0aaaaaab := by decide +kernel
@[expose] def plan11_0aaaaaab : Plan := (.pay 5157603412660208)
theorem leaf11_0aaaaaab : check false plan11_0aaaaaab ⟨721755832320,774167855104,279445504,558891008⟩ piece11_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan11_0aaaaaa : Plan := .branch true plan11_0aaaaaaa plan11_0aaaaaab
theorem leaf11_0aaaaaa : check false plan11_0aaaaaa ⟨721755832320,774167855104,0,558891008⟩ piece11_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq11_0aaaaaaa eq11_0aaaaaab leaf11_0aaaaaaa leaf11_0aaaaaab

@[expose] def piece11_0aaaaab : ℕ := eval% splitWord true true piece11_0aaaaa
theorem eq11_0aaaaab : splitWord true true piece11_0aaaaa = piece11_0aaaaab := by decide +kernel
@[expose] def plan11_0aaaaab : Plan := (.pay 14066116752417514)
theorem leaf11_0aaaaab : check false plan11_0aaaaab ⟨721755832320,774167855104,558891008,1117782016⟩ piece11_0aaaaab = true :=
  by decide +kernel

@[expose] def plan11_0aaaaa : Plan := .branch true plan11_0aaaaaa plan11_0aaaaab
theorem leaf11_0aaaaa : check false plan11_0aaaaa ⟨721755832320,774167855104,0,1117782016⟩ piece11_0aaaaa = true :=
  fork_pass (by decide +kernel) eq11_0aaaaaa eq11_0aaaaab leaf11_0aaaaaa leaf11_0aaaaab

@[expose] def piece11_0aaaab : ℕ := eval% splitWord true true piece11_0aaaa
theorem eq11_0aaaab : splitWord true true piece11_0aaaa = piece11_0aaaab := by decide +kernel
@[expose] def plan11_0aaaab : Plan := (.pay 38286712321815393)
theorem leaf11_0aaaab : check false plan11_0aaaab ⟨721755832320,774167855104,1117782016,2235564032⟩ piece11_0aaaab = true :=
  by decide +kernel

@[expose] def plan11_0aaaa : Plan := .branch true plan11_0aaaaa plan11_0aaaab
theorem leaf11_0aaaa : check false plan11_0aaaa ⟨721755832320,774167855104,0,2235564032⟩ piece11_0aaaa = true :=
  fork_pass (by decide +kernel) eq11_0aaaaa eq11_0aaaab leaf11_0aaaaa leaf11_0aaaab

@[expose] def piece11_0aaab : ℕ := eval% splitWord true true piece11_0aaa
theorem eq11_0aaab : splitWord true true piece11_0aaa = piece11_0aaab := by decide +kernel
@[expose] def plan11_0aaab : Plan := (.pay 57702578172742385)
theorem leaf11_0aaab : check false plan11_0aaab ⟨721755832320,774167855104,2235564032,4471128064⟩ piece11_0aaab = true :=
  by decide +kernel

@[expose] def plan11_0aaa : Plan := .branch true plan11_0aaaa plan11_0aaab
theorem leaf11_0aaa : check false plan11_0aaa ⟨721755832320,774167855104,0,4471128064⟩ piece11_0aaa = true :=
  fork_pass (by decide +kernel) eq11_0aaaa eq11_0aaab leaf11_0aaaa leaf11_0aaab

@[expose] def piece11_0aab : ℕ := eval% splitWord true true piece11_0aa
theorem eq11_0aab : splitWord true true piece11_0aa = piece11_0aab := by decide +kernel
@[expose] def plan11_0aab : Plan := (.pay 66770766106941819)
theorem leaf11_0aab : check false plan11_0aab ⟨721755832320,774167855104,4471128064,8942256128⟩ piece11_0aab = true :=
  by decide +kernel

@[expose] def plan11_0aa : Plan := .branch true plan11_0aaa plan11_0aab
theorem leaf11_0aa : check false plan11_0aa ⟨721755832320,774167855104,0,8942256128⟩ piece11_0aa = true :=
  fork_pass (by decide +kernel) eq11_0aaa eq11_0aab leaf11_0aaa leaf11_0aab

@[expose] def piece11_0ab : ℕ := eval% splitWord true true piece11_0a
theorem eq11_0ab : splitWord true true piece11_0a = piece11_0ab := by decide +kernel
@[expose] def plan11_0ab : Plan := (.pay 3907743778913832)
theorem leaf11_0ab : check false plan11_0ab ⟨721755832320,774167855104,8942256128,17884512256⟩ piece11_0ab = true :=
  by decide +kernel

@[expose] def plan11_0a : Plan := .branch true plan11_0aa plan11_0ab
theorem leaf11_0a : check false plan11_0a ⟨721755832320,774167855104,0,17884512256⟩ piece11_0a = true :=
  fork_pass (by decide +kernel) eq11_0aa eq11_0ab leaf11_0aa leaf11_0ab

@[expose] def piece11_0b : ℕ := eval% splitWord true true base11_0
theorem eq11_0b : splitWord true true base11_0 = piece11_0b := by decide +kernel
@[expose] def plan11_0b : Plan := (.branch true (.curve 539) (.branch true (.branch true (.curve 1058) (.curve 1171)) (.curve 822)))
theorem leaf11_0b : check false plan11_0b ⟨721755832320,774167855104,17884512256,35769024512⟩ piece11_0b = true :=
  by decide +kernel

@[expose] def plan11_0 : Plan := .branch true plan11_0a plan11_0b
theorem leaf11_0 : check false plan11_0 ⟨721755832320,774167855104,0,35769024512⟩ base11_0 = true :=
  fork_pass (by decide +kernel) eq11_0a eq11_0b leaf11_0a leaf11_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
