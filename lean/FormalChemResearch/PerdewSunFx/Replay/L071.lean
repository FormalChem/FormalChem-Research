module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F041
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F041
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece5_0a : ℕ := eval% splitWord true false base5_0
theorem eq5_0a : splitWord true false base5_0 = piece5_0a := by decide +kernel
@[expose] def piece5_0aa : ℕ := eval% splitWord true false piece5_0a
theorem eq5_0aa : splitWord true false piece5_0a = piece5_0aa := by decide +kernel
@[expose] def piece5_0aaa : ℕ := eval% splitWord true false piece5_0aa
theorem eq5_0aaa : splitWord true false piece5_0aa = piece5_0aaa := by decide +kernel
@[expose] def piece5_0aaaa : ℕ := eval% splitWord true false piece5_0aaa
theorem eq5_0aaaa : splitWord true false piece5_0aaa = piece5_0aaaa := by decide +kernel
@[expose] def piece5_0aaaaa : ℕ := eval% splitWord true false piece5_0aaaa
theorem eq5_0aaaaa : splitWord true false piece5_0aaaa = piece5_0aaaaa := by decide +kernel
@[expose] def piece5_0aaaaaa : ℕ := eval% splitWord true false piece5_0aaaaa
theorem eq5_0aaaaaa : splitWord true false piece5_0aaaaa = piece5_0aaaaaa := by decide +kernel
@[expose] def piece5_0aaaaaaa : ℕ := eval% splitWord true false piece5_0aaaaaa
theorem eq5_0aaaaaaa : splitWord true false piece5_0aaaaaa = piece5_0aaaaaaa := by decide +kernel
@[expose] def piece5_0aaaaaaaa : ℕ := eval% splitWord true false piece5_0aaaaaaa
theorem eq5_0aaaaaaaa : splitWord true false piece5_0aaaaaaa = piece5_0aaaaaaaa := by decide +kernel
@[expose] def piece5_0aaaaaaaaa : ℕ := eval% splitWord true false piece5_0aaaaaaaa
theorem eq5_0aaaaaaaaa : splitWord true false piece5_0aaaaaaaa = piece5_0aaaaaaaaa := by decide +kernel
@[expose] def plan5_0aaaaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true .tail (.branch true (.pay 53503978726951) (.pay 182660662558100))) (.curve 3205)) (.curve 3073)) (.curve 2888))
theorem leaf5_0aaaaaaaaa : check false plan5_0aaaaaaaaa ⟨351583338496,418625093632,0,69861376⟩ piece5_0aaaaaaaaa = true :=
  by decide +kernel

@[expose] def piece5_0aaaaaaaab : ℕ := eval% splitWord true true piece5_0aaaaaaaa
theorem eq5_0aaaaaaaab : splitWord true true piece5_0aaaaaaaa = piece5_0aaaaaaaab := by decide +kernel
@[expose] def plan5_0aaaaaaaab : Plan := (.branch true (.pay 231607733930536) (.pay 1166595917858639))
theorem leaf5_0aaaaaaaab : check false plan5_0aaaaaaaab ⟨351583338496,418625093632,69861376,139722752⟩ piece5_0aaaaaaaab = true :=
  by decide +kernel

@[expose] def plan5_0aaaaaaaa : Plan := .branch true plan5_0aaaaaaaaa plan5_0aaaaaaaab
theorem leaf5_0aaaaaaaa : check false plan5_0aaaaaaaa ⟨351583338496,418625093632,0,139722752⟩ piece5_0aaaaaaaa = true :=
  fork_pass (by decide +kernel) eq5_0aaaaaaaaa eq5_0aaaaaaaab leaf5_0aaaaaaaaa leaf5_0aaaaaaaab

@[expose] def piece5_0aaaaaaab : ℕ := eval% splitWord true true piece5_0aaaaaaa
theorem eq5_0aaaaaaab : splitWord true true piece5_0aaaaaaa = piece5_0aaaaaaab := by decide +kernel
@[expose] def plan5_0aaaaaaab : Plan := (.curve 2481)
theorem leaf5_0aaaaaaab : check false plan5_0aaaaaaab ⟨351583338496,418625093632,139722752,279445504⟩ piece5_0aaaaaaab = true :=
  by decide +kernel

@[expose] def plan5_0aaaaaaa : Plan := .branch true plan5_0aaaaaaaa plan5_0aaaaaaab
theorem leaf5_0aaaaaaa : check false plan5_0aaaaaaa ⟨351583338496,418625093632,0,279445504⟩ piece5_0aaaaaaa = true :=
  fork_pass (by decide +kernel) eq5_0aaaaaaaa eq5_0aaaaaaab leaf5_0aaaaaaaa leaf5_0aaaaaaab

@[expose] def piece5_0aaaaaab : ℕ := eval% splitWord true true piece5_0aaaaaa
theorem eq5_0aaaaaab : splitWord true true piece5_0aaaaaa = piece5_0aaaaaab := by decide +kernel
@[expose] def plan5_0aaaaaab : Plan := (.curve 2217)
theorem leaf5_0aaaaaab : check false plan5_0aaaaaab ⟨351583338496,418625093632,279445504,558891008⟩ piece5_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan5_0aaaaaa : Plan := .branch true plan5_0aaaaaaa plan5_0aaaaaab
theorem leaf5_0aaaaaa : check false plan5_0aaaaaa ⟨351583338496,418625093632,0,558891008⟩ piece5_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq5_0aaaaaaa eq5_0aaaaaab leaf5_0aaaaaaa leaf5_0aaaaaab

@[expose] def piece5_0aaaaab : ℕ := eval% splitWord true true piece5_0aaaaa
theorem eq5_0aaaaab : splitWord true true piece5_0aaaaa = piece5_0aaaaab := by decide +kernel
@[expose] def plan5_0aaaaab : Plan := (.curve 1903)
theorem leaf5_0aaaaab : check false plan5_0aaaaab ⟨351583338496,418625093632,558891008,1117782016⟩ piece5_0aaaaab = true :=
  by decide +kernel

@[expose] def plan5_0aaaaa : Plan := .branch true plan5_0aaaaaa plan5_0aaaaab
theorem leaf5_0aaaaa : check false plan5_0aaaaa ⟨351583338496,418625093632,0,1117782016⟩ piece5_0aaaaa = true :=
  fork_pass (by decide +kernel) eq5_0aaaaaa eq5_0aaaaab leaf5_0aaaaaa leaf5_0aaaaab

@[expose] def piece5_0aaaab : ℕ := eval% splitWord true true piece5_0aaaa
theorem eq5_0aaaab : splitWord true true piece5_0aaaa = piece5_0aaaab := by decide +kernel
@[expose] def plan5_0aaaab : Plan := (.curve 1565)
theorem leaf5_0aaaab : check false plan5_0aaaab ⟨351583338496,418625093632,1117782016,2235564032⟩ piece5_0aaaab = true :=
  by decide +kernel

@[expose] def plan5_0aaaa : Plan := .branch true plan5_0aaaaa plan5_0aaaab
theorem leaf5_0aaaa : check false plan5_0aaaa ⟨351583338496,418625093632,0,2235564032⟩ piece5_0aaaa = true :=
  fork_pass (by decide +kernel) eq5_0aaaaa eq5_0aaaab leaf5_0aaaaa leaf5_0aaaab

@[expose] def piece5_0aaab : ℕ := eval% splitWord true true piece5_0aaa
theorem eq5_0aaab : splitWord true true piece5_0aaa = piece5_0aaab := by decide +kernel
@[expose] def plan5_0aaab : Plan := (.curve 1165)
theorem leaf5_0aaab : check false plan5_0aaab ⟨351583338496,418625093632,2235564032,4471128064⟩ piece5_0aaab = true :=
  by decide +kernel

@[expose] def plan5_0aaa : Plan := .branch true plan5_0aaaa plan5_0aaab
theorem leaf5_0aaa : check false plan5_0aaa ⟨351583338496,418625093632,0,4471128064⟩ piece5_0aaa = true :=
  fork_pass (by decide +kernel) eq5_0aaaa eq5_0aaab leaf5_0aaaa leaf5_0aaab

@[expose] def piece5_0aab : ℕ := eval% splitWord true true piece5_0aa
theorem eq5_0aab : splitWord true true piece5_0aa = piece5_0aab := by decide +kernel
@[expose] def plan5_0aab : Plan := (.curve 797)
theorem leaf5_0aab : check false plan5_0aab ⟨351583338496,418625093632,4471128064,8942256128⟩ piece5_0aab = true :=
  by decide +kernel

@[expose] def plan5_0aa : Plan := .branch true plan5_0aaa plan5_0aab
theorem leaf5_0aa : check false plan5_0aa ⟨351583338496,418625093632,0,8942256128⟩ piece5_0aa = true :=
  fork_pass (by decide +kernel) eq5_0aaa eq5_0aab leaf5_0aaa leaf5_0aab

@[expose] def piece5_0ab : ℕ := eval% splitWord true true piece5_0a
theorem eq5_0ab : splitWord true true piece5_0a = piece5_0ab := by decide +kernel
@[expose] def plan5_0ab : Plan := (.curve 582)
theorem leaf5_0ab : check false plan5_0ab ⟨351583338496,418625093632,8942256128,17884512256⟩ piece5_0ab = true :=
  by decide +kernel

@[expose] def plan5_0a : Plan := .branch true plan5_0aa plan5_0ab
theorem leaf5_0a : check false plan5_0a ⟨351583338496,418625093632,0,17884512256⟩ piece5_0a = true :=
  fork_pass (by decide +kernel) eq5_0aa eq5_0ab leaf5_0aa leaf5_0ab

@[expose] def piece5_0b : ℕ := eval% splitWord true true base5_0
theorem eq5_0b : splitWord true true base5_0 = piece5_0b := by decide +kernel
@[expose] def piece5_0ba : ℕ := eval% splitWord true false piece5_0b
theorem eq5_0ba : splitWord true false piece5_0b = piece5_0ba := by decide +kernel
@[expose] def piece5_0baa : ℕ := eval% splitWord true false piece5_0ba
theorem eq5_0baa : splitWord true false piece5_0ba = piece5_0baa := by decide +kernel
@[expose] def plan5_0baa : Plan := (.curve 741)
theorem leaf5_0baa : check false plan5_0baa ⟨351583338496,418625093632,17884512256,22355640320⟩ piece5_0baa = true :=
  by decide +kernel

@[expose] def piece5_0bab : ℕ := eval% splitWord true true piece5_0ba
theorem eq5_0bab : splitWord true true piece5_0ba = piece5_0bab := by decide +kernel
@[expose] def plan5_0bab : Plan := (.branch true (.curve 1064) (.branch false (.curve 1295) (.branch true (.curve 1796) (.branch false (.branch true (.curve 2403) (.curve 2463)) (.branch true (.curve 2424) (.curve 2480))))))
theorem leaf5_0bab : check false plan5_0bab ⟨351583338496,418625093632,22355640320,26826768384⟩ piece5_0bab = true :=
  by decide +kernel

@[expose] def plan5_0ba : Plan := .branch true plan5_0baa plan5_0bab
theorem leaf5_0ba : check false plan5_0ba ⟨351583338496,418625093632,17884512256,26826768384⟩ piece5_0ba = true :=
  fork_pass (by decide +kernel) eq5_0baa eq5_0bab leaf5_0baa leaf5_0bab

@[expose] def piece5_0bb : ℕ := eval% splitWord true true piece5_0b
theorem eq5_0bb : splitWord true true piece5_0b = piece5_0bb := by decide +kernel
@[expose] def plan5_0bb : Plan := (.curve 601)
theorem leaf5_0bb : check false plan5_0bb ⟨351583338496,418625093632,26826768384,35769024512⟩ piece5_0bb = true :=
  by decide +kernel

@[expose] def plan5_0b : Plan := .branch true plan5_0ba plan5_0bb
theorem leaf5_0b : check false plan5_0b ⟨351583338496,418625093632,17884512256,35769024512⟩ piece5_0b = true :=
  fork_pass (by decide +kernel) eq5_0ba eq5_0bb leaf5_0ba leaf5_0bb

@[expose] def plan5_0 : Plan := .branch true plan5_0a plan5_0b
theorem leaf5_0 : check false plan5_0 ⟨351583338496,418625093632,0,35769024512⟩ base5_0 = true :=
  fork_pass (by decide +kernel) eq5_0a eq5_0b leaf5_0a leaf5_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
