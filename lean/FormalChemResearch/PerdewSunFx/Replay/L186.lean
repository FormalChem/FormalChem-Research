module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F125
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F125
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece20_0a : ℕ := eval% splitWord true false base20_0
theorem eq20_0a : splitWord true false base20_0 = piece20_0a := by decide +kernel
@[expose] def piece20_0aa : ℕ := eval% splitWord true false piece20_0a
theorem eq20_0aa : splitWord true false piece20_0a = piece20_0aa := by decide +kernel
@[expose] def piece20_0aaa : ℕ := eval% splitWord true false piece20_0aa
theorem eq20_0aaa : splitWord true false piece20_0aa = piece20_0aaa := by decide +kernel
@[expose] def piece20_0aaaa : ℕ := eval% splitWord true false piece20_0aaa
theorem eq20_0aaaa : splitWord true false piece20_0aaa = piece20_0aaaa := by decide +kernel
@[expose] def piece20_0aaaaa : ℕ := eval% splitWord true false piece20_0aaaa
theorem eq20_0aaaaa : splitWord true false piece20_0aaaa = piece20_0aaaaa := by decide +kernel
@[expose] def piece20_0aaaaaa : ℕ := eval% splitWord true false piece20_0aaaaa
theorem eq20_0aaaaaa : splitWord true false piece20_0aaaaa = piece20_0aaaaaa := by decide +kernel
@[expose] def piece20_0aaaaaaa : ℕ := eval% splitWord true false piece20_0aaaaaa
theorem eq20_0aaaaaaa : splitWord true false piece20_0aaaaaa = piece20_0aaaaaaa := by decide +kernel
@[expose] def plan20_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 326016461440442519)) (.pay 629558027960157473)) (.pay 793096301650637159)) (.pay 1459908129199265240)) (.pay 2846162952336831300)) (.pay 5383020991789461252))
theorem leaf20_0aaaaaaa : check false plan20_0aaaaaaa ⟨1060320051200,1077097267200,0,279445504⟩ piece20_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece20_0aaaaaab : ℕ := eval% splitWord true true piece20_0aaaaaa
theorem eq20_0aaaaaab : splitWord true true piece20_0aaaaaa = piece20_0aaaaaab := by decide +kernel
@[expose] def plan20_0aaaaaab : Plan := (.pay 8686558489341594215)
theorem leaf20_0aaaaaab : check false plan20_0aaaaaab ⟨1060320051200,1077097267200,279445504,558891008⟩ piece20_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan20_0aaaaaa : Plan := .branch true plan20_0aaaaaaa plan20_0aaaaaab
theorem leaf20_0aaaaaa : check false plan20_0aaaaaa ⟨1060320051200,1077097267200,0,558891008⟩ piece20_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq20_0aaaaaaa eq20_0aaaaaab leaf20_0aaaaaaa leaf20_0aaaaaab

@[expose] def piece20_0aaaaab : ℕ := eval% splitWord true true piece20_0aaaaa
theorem eq20_0aaaaab : splitWord true true piece20_0aaaaa = piece20_0aaaaab := by decide +kernel
@[expose] def plan20_0aaaaab : Plan := (.pay 2579591623511580760)
theorem leaf20_0aaaaab : check false plan20_0aaaaab ⟨1060320051200,1077097267200,558891008,1117782016⟩ piece20_0aaaaab = true :=
  by decide +kernel

@[expose] def plan20_0aaaaa : Plan := .branch true plan20_0aaaaaa plan20_0aaaaab
theorem leaf20_0aaaaa : check false plan20_0aaaaa ⟨1060320051200,1077097267200,0,1117782016⟩ piece20_0aaaaa = true :=
  fork_pass (by decide +kernel) eq20_0aaaaaa eq20_0aaaaab leaf20_0aaaaaa leaf20_0aaaaab

@[expose] def piece20_0aaaab : ℕ := eval% splitWord true true piece20_0aaaa
theorem eq20_0aaaab : splitWord true true piece20_0aaaa = piece20_0aaaab := by decide +kernel
@[expose] def plan20_0aaaab : Plan := (.pay 68126092779941777)
theorem leaf20_0aaaab : check false plan20_0aaaab ⟨1060320051200,1077097267200,1117782016,2235564032⟩ piece20_0aaaab = true :=
  by decide +kernel

@[expose] def plan20_0aaaa : Plan := .branch true plan20_0aaaaa plan20_0aaaab
theorem leaf20_0aaaa : check false plan20_0aaaa ⟨1060320051200,1077097267200,0,2235564032⟩ piece20_0aaaa = true :=
  fork_pass (by decide +kernel) eq20_0aaaaa eq20_0aaaab leaf20_0aaaaa leaf20_0aaaab

@[expose] def piece20_0aaab : ℕ := eval% splitWord true true piece20_0aaa
theorem eq20_0aaab : splitWord true true piece20_0aaa = piece20_0aaab := by decide +kernel
@[expose] def plan20_0aaab : Plan := (.pay 2073984028415444)
theorem leaf20_0aaab : check false plan20_0aaab ⟨1060320051200,1077097267200,2235564032,4471128064⟩ piece20_0aaab = true :=
  by decide +kernel

@[expose] def plan20_0aaa : Plan := .branch true plan20_0aaaa plan20_0aaab
theorem leaf20_0aaa : check false plan20_0aaa ⟨1060320051200,1077097267200,0,4471128064⟩ piece20_0aaa = true :=
  fork_pass (by decide +kernel) eq20_0aaaa eq20_0aaab leaf20_0aaaa leaf20_0aaab

@[expose] def piece20_0aab : ℕ := eval% splitWord true true piece20_0aa
theorem eq20_0aab : splitWord true true piece20_0aa = piece20_0aab := by decide +kernel
@[expose] def plan20_0aab : Plan := (.pay 73471860655644)
theorem leaf20_0aab : check false plan20_0aab ⟨1060320051200,1077097267200,4471128064,8942256128⟩ piece20_0aab = true :=
  by decide +kernel

@[expose] def plan20_0aa : Plan := .branch true plan20_0aaa plan20_0aab
theorem leaf20_0aa : check false plan20_0aa ⟨1060320051200,1077097267200,0,8942256128⟩ piece20_0aa = true :=
  fork_pass (by decide +kernel) eq20_0aaa eq20_0aab leaf20_0aaa leaf20_0aab

@[expose] def piece20_0ab : ℕ := eval% splitWord true true piece20_0a
theorem eq20_0ab : splitWord true true piece20_0a = piece20_0ab := by decide +kernel
@[expose] def plan20_0ab : Plan := (.curve 592)
theorem leaf20_0ab : check false plan20_0ab ⟨1060320051200,1077097267200,8942256128,17884512256⟩ piece20_0ab = true :=
  by decide +kernel

@[expose] def plan20_0a : Plan := .branch true plan20_0aa plan20_0ab
theorem leaf20_0a : check false plan20_0a ⟨1060320051200,1077097267200,0,17884512256⟩ piece20_0a = true :=
  fork_pass (by decide +kernel) eq20_0aa eq20_0ab leaf20_0aa leaf20_0ab

@[expose] def piece20_0b : ℕ := eval% splitWord true true base20_0
theorem eq20_0b : splitWord true true base20_0 = piece20_0b := by decide +kernel
@[expose] def plan20_0b : Plan := (.branch true (.branch false (.curve 632) (.curve 679)) (.branch false (.branch true (.curve 1002) (.curve 1109)) (.curve 700)))
theorem leaf20_0b : check false plan20_0b ⟨1060320051200,1077097267200,17884512256,35769024512⟩ piece20_0b = true :=
  by decide +kernel

@[expose] def plan20_0 : Plan := .branch true plan20_0a plan20_0b
theorem leaf20_0 : check false plan20_0 ⟨1060320051200,1077097267200,0,35769024512⟩ base20_0 = true :=
  fork_pass (by decide +kernel) eq20_0a eq20_0b leaf20_0a leaf20_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
