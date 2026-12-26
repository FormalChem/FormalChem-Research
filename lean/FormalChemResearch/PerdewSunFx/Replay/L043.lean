module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F024
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F024
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece3_0a : ℕ := eval% splitWord true false base3_0
theorem eq3_0a : splitWord true false base3_0 = piece3_0a := by decide +kernel
@[expose] def piece3_0aa : ℕ := eval% splitWord true false piece3_0a
theorem eq3_0aa : splitWord true false piece3_0a = piece3_0aa := by decide +kernel
@[expose] def piece3_0aaa : ℕ := eval% splitWord true false piece3_0aa
theorem eq3_0aaa : splitWord true false piece3_0aa = piece3_0aaa := by decide +kernel
@[expose] def piece3_0aaaa : ℕ := eval% splitWord true false piece3_0aaa
theorem eq3_0aaaa : splitWord true false piece3_0aaa = piece3_0aaaa := by decide +kernel
@[expose] def piece3_0aaaaa : ℕ := eval% splitWord true false piece3_0aaaa
theorem eq3_0aaaaa : splitWord true false piece3_0aaaa = piece3_0aaaaa := by decide +kernel
@[expose] def piece3_0aaaaaa : ℕ := eval% splitWord true false piece3_0aaaaa
theorem eq3_0aaaaaa : splitWord true false piece3_0aaaaa = piece3_0aaaaaa := by decide +kernel
@[expose] def piece3_0aaaaaaa : ℕ := eval% splitWord true false piece3_0aaaaaa
theorem eq3_0aaaaaaa : splitWord true false piece3_0aaaaaa = piece3_0aaaaaaa := by decide +kernel
@[expose] def piece3_0aaaaaaaa : ℕ := eval% splitWord true false piece3_0aaaaaaa
theorem eq3_0aaaaaaaa : splitWord true false piece3_0aaaaaaa = piece3_0aaaaaaaa := by decide +kernel
@[expose] def plan3_0aaaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.curve 3275)) (.curve 3203)) (.curve 3071)) (.curve 2886)) (.branch true (.curve 2859) (.pay 432420193696597)))
theorem leaf3_0aaaaaaaa : check false plan3_0aaaaaaaa ⟨213339078656,283065188352,0,139722752⟩ piece3_0aaaaaaaa = true :=
  by decide +kernel

@[expose] def piece3_0aaaaaaab : ℕ := eval% splitWord true true piece3_0aaaaaaa
theorem eq3_0aaaaaaab : splitWord true true piece3_0aaaaaaa = piece3_0aaaaaaab := by decide +kernel
@[expose] def plan3_0aaaaaaab : Plan := (.branch true (.curve 2642) (.pay 826799388457814))
theorem leaf3_0aaaaaaab : check false plan3_0aaaaaaab ⟨213339078656,283065188352,139722752,279445504⟩ piece3_0aaaaaaab = true :=
  by decide +kernel

@[expose] def plan3_0aaaaaaa : Plan := .branch true plan3_0aaaaaaaa plan3_0aaaaaaab
theorem leaf3_0aaaaaaa : check false plan3_0aaaaaaa ⟨213339078656,283065188352,0,279445504⟩ piece3_0aaaaaaa = true :=
  fork_pass (by decide +kernel) eq3_0aaaaaaaa eq3_0aaaaaaab leaf3_0aaaaaaaa leaf3_0aaaaaaab

@[expose] def piece3_0aaaaaab : ℕ := eval% splitWord true true piece3_0aaaaaa
theorem eq3_0aaaaaab : splitWord true true piece3_0aaaaaa = piece3_0aaaaaab := by decide +kernel
@[expose] def plan3_0aaaaaab : Plan := (.curve 2215)
theorem leaf3_0aaaaaab : check false plan3_0aaaaaab ⟨213339078656,283065188352,279445504,558891008⟩ piece3_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan3_0aaaaaa : Plan := .branch true plan3_0aaaaaaa plan3_0aaaaaab
theorem leaf3_0aaaaaa : check false plan3_0aaaaaa ⟨213339078656,283065188352,0,558891008⟩ piece3_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq3_0aaaaaaa eq3_0aaaaaab leaf3_0aaaaaaa leaf3_0aaaaaab

@[expose] def piece3_0aaaaab : ℕ := eval% splitWord true true piece3_0aaaaa
theorem eq3_0aaaaab : splitWord true true piece3_0aaaaa = piece3_0aaaaab := by decide +kernel
@[expose] def plan3_0aaaaab : Plan := (.curve 1901)
theorem leaf3_0aaaaab : check false plan3_0aaaaab ⟨213339078656,283065188352,558891008,1117782016⟩ piece3_0aaaaab = true :=
  by decide +kernel

@[expose] def plan3_0aaaaa : Plan := .branch true plan3_0aaaaaa plan3_0aaaaab
theorem leaf3_0aaaaa : check false plan3_0aaaaa ⟨213339078656,283065188352,0,1117782016⟩ piece3_0aaaaa = true :=
  fork_pass (by decide +kernel) eq3_0aaaaaa eq3_0aaaaab leaf3_0aaaaaa leaf3_0aaaaab

@[expose] def piece3_0aaaab : ℕ := eval% splitWord true true piece3_0aaaa
theorem eq3_0aaaab : splitWord true true piece3_0aaaa = piece3_0aaaab := by decide +kernel
@[expose] def plan3_0aaaab : Plan := (.curve 1563)
theorem leaf3_0aaaab : check false plan3_0aaaab ⟨213339078656,283065188352,1117782016,2235564032⟩ piece3_0aaaab = true :=
  by decide +kernel

@[expose] def plan3_0aaaa : Plan := .branch true plan3_0aaaaa plan3_0aaaab
theorem leaf3_0aaaa : check false plan3_0aaaa ⟨213339078656,283065188352,0,2235564032⟩ piece3_0aaaa = true :=
  fork_pass (by decide +kernel) eq3_0aaaaa eq3_0aaaab leaf3_0aaaaa leaf3_0aaaab

@[expose] def piece3_0aaab : ℕ := eval% splitWord true true piece3_0aaa
theorem eq3_0aaab : splitWord true true piece3_0aaa = piece3_0aaab := by decide +kernel
@[expose] def plan3_0aaab : Plan := (.curve 1163)
theorem leaf3_0aaab : check false plan3_0aaab ⟨213339078656,283065188352,2235564032,4471128064⟩ piece3_0aaab = true :=
  by decide +kernel

@[expose] def plan3_0aaa : Plan := .branch true plan3_0aaaa plan3_0aaab
theorem leaf3_0aaa : check false plan3_0aaa ⟨213339078656,283065188352,0,4471128064⟩ piece3_0aaa = true :=
  fork_pass (by decide +kernel) eq3_0aaaa eq3_0aaab leaf3_0aaaa leaf3_0aaab

@[expose] def piece3_0aab : ℕ := eval% splitWord true true piece3_0aa
theorem eq3_0aab : splitWord true true piece3_0aa = piece3_0aab := by decide +kernel
@[expose] def plan3_0aab : Plan := (.curve 794)
theorem leaf3_0aab : check false plan3_0aab ⟨213339078656,283065188352,4471128064,8942256128⟩ piece3_0aab = true :=
  by decide +kernel

@[expose] def plan3_0aa : Plan := .branch true plan3_0aaa plan3_0aab
theorem leaf3_0aa : check false plan3_0aa ⟨213339078656,283065188352,0,8942256128⟩ piece3_0aa = true :=
  fork_pass (by decide +kernel) eq3_0aaa eq3_0aab leaf3_0aaa leaf3_0aab

@[expose] def piece3_0ab : ℕ := eval% splitWord true true piece3_0a
theorem eq3_0ab : splitWord true true piece3_0a = piece3_0ab := by decide +kernel
@[expose] def plan3_0ab : Plan := (.curve 577)
theorem leaf3_0ab : check false plan3_0ab ⟨213339078656,283065188352,8942256128,17884512256⟩ piece3_0ab = true :=
  by decide +kernel

@[expose] def plan3_0a : Plan := .branch true plan3_0aa plan3_0ab
theorem leaf3_0a : check false plan3_0a ⟨213339078656,283065188352,0,17884512256⟩ piece3_0a = true :=
  fork_pass (by decide +kernel) eq3_0aa eq3_0ab leaf3_0aa leaf3_0ab

@[expose] def piece3_0b : ℕ := eval% splitWord true true base3_0
theorem eq3_0b : splitWord true true base3_0 = piece3_0b := by decide +kernel
@[expose] def piece3_0ba : ℕ := eval% splitWord true false piece3_0b
theorem eq3_0ba : splitWord true false piece3_0b = piece3_0ba := by decide +kernel
@[expose] def plan3_0ba : Plan := (.branch true (.curve 739) (.branch true (.curve 1062) (.branch true (.branch false (.curve 1606) (.branch true (.curve 2120) (.curve 2192))) (.curve 1571))))
theorem leaf3_0ba : check false plan3_0ba ⟨213339078656,283065188352,17884512256,26826768384⟩ piece3_0ba = true :=
  by decide +kernel

@[expose] def piece3_0bb : ℕ := eval% splitWord true true piece3_0b
theorem eq3_0bb : splitWord true true piece3_0b = piece3_0bb := by decide +kernel
@[expose] def plan3_0bb : Plan := (.branch true (.curve 751) (.curve 816))
theorem leaf3_0bb : check false plan3_0bb ⟨213339078656,283065188352,26826768384,35769024512⟩ piece3_0bb = true :=
  by decide +kernel

@[expose] def plan3_0b : Plan := .branch true plan3_0ba plan3_0bb
theorem leaf3_0b : check false plan3_0b ⟨213339078656,283065188352,17884512256,35769024512⟩ piece3_0b = true :=
  fork_pass (by decide +kernel) eq3_0ba eq3_0bb leaf3_0ba leaf3_0bb

@[expose] def plan3_0 : Plan := .branch true plan3_0a plan3_0b
theorem leaf3_0 : check false plan3_0 ⟨213339078656,283065188352,0,35769024512⟩ base3_0 = true :=
  fork_pass (by decide +kernel) eq3_0a eq3_0b leaf3_0a leaf3_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
