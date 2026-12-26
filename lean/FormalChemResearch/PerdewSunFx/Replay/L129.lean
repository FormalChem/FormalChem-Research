module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F080
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F080
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece10_0a : ℕ := eval% splitWord true false base10_0
theorem eq10_0a : splitWord true false base10_0 = piece10_0a := by decide +kernel
@[expose] def piece10_0aa : ℕ := eval% splitWord true false piece10_0a
theorem eq10_0aa : splitWord true false piece10_0a = piece10_0aa := by decide +kernel
@[expose] def piece10_0aaa : ℕ := eval% splitWord true false piece10_0aa
theorem eq10_0aaa : splitWord true false piece10_0aa = piece10_0aaa := by decide +kernel
@[expose] def piece10_0aaaa : ℕ := eval% splitWord true false piece10_0aaa
theorem eq10_0aaaa : splitWord true false piece10_0aaa = piece10_0aaaa := by decide +kernel
@[expose] def piece10_0aaaaa : ℕ := eval% splitWord true false piece10_0aaaa
theorem eq10_0aaaaa : splitWord true false piece10_0aaaa = piece10_0aaaaa := by decide +kernel
@[expose] def piece10_0aaaaaa : ℕ := eval% splitWord true false piece10_0aaaaa
theorem eq10_0aaaaaa : splitWord true false piece10_0aaaaa = piece10_0aaaaaa := by decide +kernel
@[expose] def piece10_0aaaaaaa : ℕ := eval% splitWord true false piece10_0aaaaaa
theorem eq10_0aaaaaaa : splitWord true false piece10_0aaaaaa = piece10_0aaaaaaa := by decide +kernel
@[expose] def plan10_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 217557398571585)) (.pay 377896057558964)) (.pay 689149767776027)) (.pay 928590910580308)) (.pay 1387165337984822)) (.pay 2452188202233574))
theorem leaf10_0aaaaaaa : check false plan10_0aaaaaaa ⟨666256801792,721755832320,0,279445504⟩ piece10_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece10_0aaaaaab : ℕ := eval% splitWord true true piece10_0aaaaaa
theorem eq10_0aaaaaab : splitWord true true piece10_0aaaaaa = piece10_0aaaaaab := by decide +kernel
@[expose] def plan10_0aaaaaab : Plan := (.pay 5304962588467011)
theorem leaf10_0aaaaaab : check false plan10_0aaaaaab ⟨666256801792,721755832320,279445504,558891008⟩ piece10_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan10_0aaaaaa : Plan := .branch true plan10_0aaaaaaa plan10_0aaaaaab
theorem leaf10_0aaaaaa : check false plan10_0aaaaaa ⟨666256801792,721755832320,0,558891008⟩ piece10_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq10_0aaaaaaa eq10_0aaaaaab leaf10_0aaaaaaa leaf10_0aaaaaab

@[expose] def piece10_0aaaaab : ℕ := eval% splitWord true true piece10_0aaaaa
theorem eq10_0aaaaab : splitWord true true piece10_0aaaaa = piece10_0aaaaab := by decide +kernel
@[expose] def plan10_0aaaaab : Plan := (.pay 8584786372412131)
theorem leaf10_0aaaaab : check false plan10_0aaaaab ⟨666256801792,721755832320,558891008,1117782016⟩ piece10_0aaaaab = true :=
  by decide +kernel

@[expose] def plan10_0aaaaa : Plan := .branch true plan10_0aaaaaa plan10_0aaaaab
theorem leaf10_0aaaaa : check false plan10_0aaaaa ⟨666256801792,721755832320,0,1117782016⟩ piece10_0aaaaa = true :=
  fork_pass (by decide +kernel) eq10_0aaaaaa eq10_0aaaaab leaf10_0aaaaaa leaf10_0aaaaab

@[expose] def piece10_0aaaab : ℕ := eval% splitWord true true piece10_0aaaa
theorem eq10_0aaaab : splitWord true true piece10_0aaaa = piece10_0aaaab := by decide +kernel
@[expose] def plan10_0aaaab : Plan := (.pay 16667391266158768)
theorem leaf10_0aaaab : check false plan10_0aaaab ⟨666256801792,721755832320,1117782016,2235564032⟩ piece10_0aaaab = true :=
  by decide +kernel

@[expose] def plan10_0aaaa : Plan := .branch true plan10_0aaaaa plan10_0aaaab
theorem leaf10_0aaaa : check false plan10_0aaaa ⟨666256801792,721755832320,0,2235564032⟩ piece10_0aaaa = true :=
  fork_pass (by decide +kernel) eq10_0aaaaa eq10_0aaaab leaf10_0aaaaa leaf10_0aaaab

@[expose] def piece10_0aaab : ℕ := eval% splitWord true true piece10_0aaa
theorem eq10_0aaab : splitWord true true piece10_0aaa = piece10_0aaab := by decide +kernel
@[expose] def plan10_0aaab : Plan := (.pay 36080309385727488)
theorem leaf10_0aaab : check false plan10_0aaab ⟨666256801792,721755832320,2235564032,4471128064⟩ piece10_0aaab = true :=
  by decide +kernel

@[expose] def plan10_0aaa : Plan := .branch true plan10_0aaaa plan10_0aaab
theorem leaf10_0aaa : check false plan10_0aaa ⟨666256801792,721755832320,0,4471128064⟩ piece10_0aaa = true :=
  fork_pass (by decide +kernel) eq10_0aaaa eq10_0aaab leaf10_0aaaa leaf10_0aaab

@[expose] def piece10_0aab : ℕ := eval% splitWord true true piece10_0aa
theorem eq10_0aab : splitWord true true piece10_0aa = piece10_0aab := by decide +kernel
@[expose] def plan10_0aab : Plan := (.pay 41376188528960618)
theorem leaf10_0aab : check false plan10_0aab ⟨666256801792,721755832320,4471128064,8942256128⟩ piece10_0aab = true :=
  by decide +kernel

@[expose] def plan10_0aa : Plan := .branch true plan10_0aaa plan10_0aab
theorem leaf10_0aa : check false plan10_0aa ⟨666256801792,721755832320,0,8942256128⟩ piece10_0aa = true :=
  fork_pass (by decide +kernel) eq10_0aaa eq10_0aab leaf10_0aaa leaf10_0aab

@[expose] def piece10_0ab : ℕ := eval% splitWord true true piece10_0a
theorem eq10_0ab : splitWord true true piece10_0a = piece10_0ab := by decide +kernel
@[expose] def plan10_0ab : Plan := (.pay 4858523520705754)
theorem leaf10_0ab : check false plan10_0ab ⟨666256801792,721755832320,8942256128,17884512256⟩ piece10_0ab = true :=
  by decide +kernel

@[expose] def plan10_0a : Plan := .branch true plan10_0aa plan10_0ab
theorem leaf10_0a : check false plan10_0a ⟨666256801792,721755832320,0,17884512256⟩ piece10_0a = true :=
  fork_pass (by decide +kernel) eq10_0aa eq10_0ab leaf10_0aa leaf10_0ab

@[expose] def piece10_0b : ℕ := eval% splitWord true true base10_0
theorem eq10_0b : splitWord true true base10_0 = piece10_0b := by decide +kernel
@[expose] def plan10_0b : Plan := (.branch true (.curve 538) (.branch true (.branch true (.curve 1057) (.branch false (.curve 1293) (.branch true (.curve 1795) (.curve 1896)))) (.curve 821)))
theorem leaf10_0b : check false plan10_0b ⟨666256801792,721755832320,17884512256,35769024512⟩ piece10_0b = true :=
  by decide +kernel

@[expose] def plan10_0 : Plan := .branch true plan10_0a plan10_0b
theorem leaf10_0 : check false plan10_0 ⟨666256801792,721755832320,0,35769024512⟩ base10_0 = true :=
  fork_pass (by decide +kernel) eq10_0a eq10_0b leaf10_0a leaf10_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
