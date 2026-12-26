module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F121
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F121
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece18_0a : ℕ := eval% splitWord true false base18_0
theorem eq18_0a : splitWord true false base18_0 = piece18_0a := by decide +kernel
@[expose] def piece18_0aa : ℕ := eval% splitWord true false piece18_0a
theorem eq18_0aa : splitWord true false piece18_0a = piece18_0aa := by decide +kernel
@[expose] def piece18_0aaa : ℕ := eval% splitWord true false piece18_0aa
theorem eq18_0aaa : splitWord true false piece18_0aa = piece18_0aaa := by decide +kernel
@[expose] def piece18_0aaaa : ℕ := eval% splitWord true false piece18_0aaa
theorem eq18_0aaaa : splitWord true false piece18_0aaa = piece18_0aaaa := by decide +kernel
@[expose] def piece18_0aaaaa : ℕ := eval% splitWord true false piece18_0aaaa
theorem eq18_0aaaaa : splitWord true false piece18_0aaaa = piece18_0aaaaa := by decide +kernel
@[expose] def piece18_0aaaaaa : ℕ := eval% splitWord true false piece18_0aaaaa
theorem eq18_0aaaaaa : splitWord true false piece18_0aaaaa = piece18_0aaaaaa := by decide +kernel
@[expose] def piece18_0aaaaaaa : ℕ := eval% splitWord true false piece18_0aaaaaa
theorem eq18_0aaaaaaa : splitWord true false piece18_0aaaaaa = piece18_0aaaaaaa := by decide +kernel
@[expose] def plan18_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 14201088798899969)) (.pay 61585907908811859)) (.pay 80460195046746945)) (.pay 122868486409860792)) (.pay 303370108310104272)) (.pay 298142418639572206))
theorem leaf18_0aaaaaaa : check false plan18_0aaaaaaa ⟨1013343846400,1039046541312,0,279445504⟩ piece18_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece18_0aaaaaab : ℕ := eval% splitWord true true piece18_0aaaaaa
theorem eq18_0aaaaaab : splitWord true true piece18_0aaaaaa = piece18_0aaaaaab := by decide +kernel
@[expose] def plan18_0aaaaaab : Plan := (.pay 811525682938114016)
theorem leaf18_0aaaaaab : check false plan18_0aaaaaab ⟨1013343846400,1039046541312,279445504,558891008⟩ piece18_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan18_0aaaaaa : Plan := .branch true plan18_0aaaaaaa plan18_0aaaaaab
theorem leaf18_0aaaaaa : check false plan18_0aaaaaa ⟨1013343846400,1039046541312,0,558891008⟩ piece18_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq18_0aaaaaaa eq18_0aaaaaab leaf18_0aaaaaaa leaf18_0aaaaaab

@[expose] def piece18_0aaaaab : ℕ := eval% splitWord true true piece18_0aaaaa
theorem eq18_0aaaaab : splitWord true true piece18_0aaaaa = piece18_0aaaaab := by decide +kernel
@[expose] def plan18_0aaaaab : Plan := (.pay 1914890575562904742)
theorem leaf18_0aaaaab : check false plan18_0aaaaab ⟨1013343846400,1039046541312,558891008,1117782016⟩ piece18_0aaaaab = true :=
  by decide +kernel

@[expose] def plan18_0aaaaa : Plan := .branch true plan18_0aaaaaa plan18_0aaaaab
theorem leaf18_0aaaaa : check false plan18_0aaaaa ⟨1013343846400,1039046541312,0,1117782016⟩ piece18_0aaaaa = true :=
  fork_pass (by decide +kernel) eq18_0aaaaaa eq18_0aaaaab leaf18_0aaaaaa leaf18_0aaaaab

@[expose] def piece18_0aaaab : ℕ := eval% splitWord true true piece18_0aaaa
theorem eq18_0aaaab : splitWord true true piece18_0aaaa = piece18_0aaaab := by decide +kernel
@[expose] def plan18_0aaaab : Plan := (.pay 1319837453408160003)
theorem leaf18_0aaaab : check false plan18_0aaaab ⟨1013343846400,1039046541312,1117782016,2235564032⟩ piece18_0aaaab = true :=
  by decide +kernel

@[expose] def plan18_0aaaa : Plan := .branch true plan18_0aaaaa plan18_0aaaab
theorem leaf18_0aaaa : check false plan18_0aaaa ⟨1013343846400,1039046541312,0,2235564032⟩ piece18_0aaaa = true :=
  fork_pass (by decide +kernel) eq18_0aaaaa eq18_0aaaab leaf18_0aaaaa leaf18_0aaaab

@[expose] def piece18_0aaab : ℕ := eval% splitWord true true piece18_0aaa
theorem eq18_0aaab : splitWord true true piece18_0aaa = piece18_0aaab := by decide +kernel
@[expose] def plan18_0aaab : Plan := (.pay 47980109385398893)
theorem leaf18_0aaab : check false plan18_0aaab ⟨1013343846400,1039046541312,2235564032,4471128064⟩ piece18_0aaab = true :=
  by decide +kernel

@[expose] def plan18_0aaa : Plan := .branch true plan18_0aaaa plan18_0aaab
theorem leaf18_0aaa : check false plan18_0aaa ⟨1013343846400,1039046541312,0,4471128064⟩ piece18_0aaa = true :=
  fork_pass (by decide +kernel) eq18_0aaaa eq18_0aaab leaf18_0aaaa leaf18_0aaab

@[expose] def piece18_0aab : ℕ := eval% splitWord true true piece18_0aa
theorem eq18_0aab : splitWord true true piece18_0aa = piece18_0aab := by decide +kernel
@[expose] def plan18_0aab : Plan := (.pay 1475709263275188)
theorem leaf18_0aab : check false plan18_0aab ⟨1013343846400,1039046541312,4471128064,8942256128⟩ piece18_0aab = true :=
  by decide +kernel

@[expose] def plan18_0aa : Plan := .branch true plan18_0aaa plan18_0aab
theorem leaf18_0aa : check false plan18_0aa ⟨1013343846400,1039046541312,0,8942256128⟩ piece18_0aa = true :=
  fork_pass (by decide +kernel) eq18_0aaa eq18_0aab leaf18_0aaa leaf18_0aab

@[expose] def piece18_0ab : ℕ := eval% splitWord true true piece18_0a
theorem eq18_0ab : splitWord true true piece18_0a = piece18_0ab := by decide +kernel
@[expose] def plan18_0ab : Plan := (.pay 41767019985427)
theorem leaf18_0ab : check false plan18_0ab ⟨1013343846400,1039046541312,8942256128,17884512256⟩ piece18_0ab = true :=
  by decide +kernel

@[expose] def plan18_0a : Plan := .branch true plan18_0aa plan18_0ab
theorem leaf18_0a : check false plan18_0a ⟨1013343846400,1039046541312,0,17884512256⟩ piece18_0a = true :=
  fork_pass (by decide +kernel) eq18_0aa eq18_0ab leaf18_0aa leaf18_0ab

@[expose] def piece18_0b : ℕ := eval% splitWord true true base18_0
theorem eq18_0b : splitWord true true base18_0 = piece18_0b := by decide +kernel
@[expose] def plan18_0b : Plan := (.branch true (.branch true (.branch false (.curve 847) (.curve 920)) (.curve 808)) (.curve 610))
theorem leaf18_0b : check false plan18_0b ⟨1013343846400,1039046541312,17884512256,35769024512⟩ piece18_0b = true :=
  by decide +kernel

@[expose] def plan18_0 : Plan := .branch true plan18_0a plan18_0b
theorem leaf18_0 : check false plan18_0 ⟨1013343846400,1039046541312,0,35769024512⟩ base18_0 = true :=
  fork_pass (by decide +kernel) eq18_0a eq18_0b leaf18_0a leaf18_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
