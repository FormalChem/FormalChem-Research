module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F043
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F043
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece5_6a : ℕ := eval% splitWord true false base5_6
theorem eq5_6a : splitWord true false base5_6 = piece5_6a := by decide +kernel
@[expose] def piece5_6aa : ℕ := eval% splitWord false false piece5_6a
theorem eq5_6aa : splitWord false false piece5_6a = piece5_6aa := by decide +kernel
@[expose] def piece5_6aaa : ℕ := eval% splitWord true false piece5_6aa
theorem eq5_6aaa : splitWord true false piece5_6aa = piece5_6aaa := by decide +kernel
@[expose] def plan5_6aaa : Plan := (.branch false (.curve 823) (.branch true (.curve 1450) (.branch false (.curve 1620) (.branch true (.branch false (.curve 2251) (.curve 2329)) (.curve 2199)))))
theorem leaf5_6aaa : check false plan5_6aaa ⟨351583338496,385104216064,217298501632,226660188160⟩ piece5_6aaa = true :=
  by decide +kernel

@[expose] def piece5_6aab : ℕ := eval% splitWord true true piece5_6aa
theorem eq5_6aab : splitWord true true piece5_6aa = piece5_6aab := by decide +kernel
@[expose] def plan5_6aab : Plan := (.branch false (.branch true (.branch false (.curve 1581) (.branch true (.branch false (.curve 2238) (.branch true (.curve 2623) (.curve 2688))) (.curve 2181))) (.curve 1518)) (.curve 932))
theorem leaf5_6aab : check false plan5_6aab ⟨351583338496,385104216064,226660188160,236021874688⟩ piece5_6aab = true :=
  by decide +kernel

@[expose] def plan5_6aa : Plan := .branch true plan5_6aaa plan5_6aab
theorem leaf5_6aa : check false plan5_6aa ⟨351583338496,385104216064,217298501632,236021874688⟩ piece5_6aa = true :=
  fork_pass (by decide +kernel) eq5_6aaa eq5_6aab leaf5_6aaa leaf5_6aab

@[expose] def piece5_6ab : ℕ := eval% splitWord false true piece5_6a
theorem eq5_6ab : splitWord false true piece5_6a = piece5_6ab := by decide +kernel
@[expose] def plan5_6ab : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.curve 2069) (.curve 2141)) (.curve 1637)) (.curve 1501)) (.curve 902)) (.curve 785))
theorem leaf5_6ab : check false plan5_6ab ⟨385104216064,418625093632,217298501632,236021874688⟩ piece5_6ab = true :=
  by decide +kernel

@[expose] def plan5_6a : Plan := .branch false plan5_6aa plan5_6ab
theorem leaf5_6a : check false plan5_6a ⟨351583338496,418625093632,217298501632,236021874688⟩ piece5_6a = true :=
  fork_pass (by decide +kernel) eq5_6aa eq5_6ab leaf5_6aa leaf5_6ab

@[expose] def piece5_6b : ℕ := eval% splitWord true true base5_6
theorem eq5_6b : splitWord true true base5_6 = piece5_6b := by decide +kernel
@[expose] def plan5_6b : Plan := (.curve 427)
theorem leaf5_6b : check false plan5_6b ⟨351583338496,418625093632,236021874688,254745247744⟩ piece5_6b = true :=
  by decide +kernel

@[expose] def plan5_6 : Plan := .branch true plan5_6a plan5_6b
theorem leaf5_6 : check false plan5_6 ⟨351583338496,418625093632,217298501632,254745247744⟩ base5_6 = true :=
  fork_pass (by decide +kernel) eq5_6a eq5_6b leaf5_6a leaf5_6b

end FormalChemResearch.PerdewSunFx.D128.Replay
