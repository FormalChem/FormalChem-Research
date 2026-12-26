module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F018
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F018
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece2_6a : ℕ := eval% splitWord true false base2_6
theorem eq2_6a : splitWord true false base2_6 = piece2_6a := by decide +kernel
@[expose] def piece2_6aa : ℕ := eval% splitWord true false piece2_6a
theorem eq2_6aa : splitWord true false piece2_6a = piece2_6aa := by decide +kernel
@[expose] def plan2_6aa : Plan := (.branch false (.branch true (.curve 963) (.curve 1074)) (.branch true (.curve 1006) (.branch false (.curve 1263) (.branch true (.curve 1787) (.curve 1886)))))
theorem leaf2_6aa : check false plan2_6aa ⟨142740553728,213339078656,217298501632,226660188160⟩ piece2_6aa = true :=
  by decide +kernel

@[expose] def piece2_6ab : ℕ := eval% splitWord true true piece2_6a
theorem eq2_6ab : splitWord true true piece2_6a = piece2_6ab := by decide +kernel
@[expose] def piece2_6aba : ℕ := eval% splitWord false false piece2_6ab
theorem eq2_6aba : splitWord false false piece2_6ab = piece2_6aba := by decide +kernel
@[expose] def plan2_6aba : Plan := (.branch true (.curve 986) (.branch false (.curve 1248) (.branch true (.curve 1782) (.curve 1881))))
theorem leaf2_6aba : check false plan2_6aba ⟨142740553728,178039816192,226660188160,236021874688⟩ piece2_6aba = true :=
  by decide +kernel

@[expose] def piece2_6abb : ℕ := eval% splitWord false true piece2_6ab
theorem eq2_6abb : splitWord false true piece2_6ab = piece2_6abb := by decide +kernel
@[expose] def piece2_6abba : ℕ := eval% splitWord true false piece2_6abb
theorem eq2_6abba : splitWord true false piece2_6abb = piece2_6abba := by decide +kernel
@[expose] def plan2_6abba : Plan := (.branch false (.branch true (.curve 1721) (.branch false (.curve 1951) (.curve 2032))) (.branch true (.curve 1765) (.curve 1866)))
theorem leaf2_6abba : check false plan2_6abba ⟨178039816192,213339078656,226660188160,231341031424⟩ piece2_6abba = true :=
  by decide +kernel

@[expose] def piece2_6abbb : ℕ := eval% splitWord true true piece2_6abb
theorem eq2_6abbb : splitWord true true piece2_6abb = piece2_6abbb := by decide +kernel
@[expose] def plan2_6abbb : Plan := (.branch false (.branch true (.curve 1742) (.curve 1840)) (.curve 1388))
theorem leaf2_6abbb : check false plan2_6abbb ⟨178039816192,213339078656,231341031424,236021874688⟩ piece2_6abbb = true :=
  by decide +kernel

@[expose] def plan2_6abb : Plan := .branch true plan2_6abba plan2_6abbb
theorem leaf2_6abb : check false plan2_6abb ⟨178039816192,213339078656,226660188160,236021874688⟩ piece2_6abb = true :=
  fork_pass (by decide +kernel) eq2_6abba eq2_6abbb leaf2_6abba leaf2_6abbb

@[expose] def plan2_6ab : Plan := .branch false plan2_6aba plan2_6abb
theorem leaf2_6ab : check false plan2_6ab ⟨142740553728,213339078656,226660188160,236021874688⟩ piece2_6ab = true :=
  fork_pass (by decide +kernel) eq2_6aba eq2_6abb leaf2_6aba leaf2_6abb

@[expose] def plan2_6a : Plan := .branch true plan2_6aa plan2_6ab
theorem leaf2_6a : check false plan2_6a ⟨142740553728,213339078656,217298501632,236021874688⟩ piece2_6a = true :=
  fork_pass (by decide +kernel) eq2_6aa eq2_6ab leaf2_6aa leaf2_6ab

@[expose] def piece2_6b : ℕ := eval% splitWord true true base2_6
theorem eq2_6b : splitWord true true base2_6 = piece2_6b := by decide +kernel
@[expose] def piece2_6ba : ℕ := eval% splitWord false false piece2_6b
theorem eq2_6ba : splitWord false false piece2_6b = piece2_6ba := by decide +kernel
@[expose] def piece2_6baa : ℕ := eval% splitWord true false piece2_6ba
theorem eq2_6baa : splitWord true false piece2_6ba = piece2_6baa := by decide +kernel
@[expose] def plan2_6baa : Plan := (.branch true (.branch false (.branch true (.curve 1722) (.curve 1818)) (.branch true (.curve 1768) (.curve 1870))) (.branch false (.branch true (.curve 1746) (.curve 1843)) (.curve 1398)))
theorem leaf2_6baa : check false plan2_6baa ⟨142740553728,178039816192,236021874688,245383561216⟩ piece2_6baa = true :=
  by decide +kernel

@[expose] def piece2_6bab : ℕ := eval% splitWord true true piece2_6ba
theorem eq2_6bab : splitWord true true piece2_6ba = piece2_6bab := by decide +kernel
@[expose] def plan2_6bab : Plan := (.curve 768)
theorem leaf2_6bab : check false plan2_6bab ⟨142740553728,178039816192,245383561216,254745247744⟩ piece2_6bab = true :=
  by decide +kernel

@[expose] def plan2_6ba : Plan := .branch true plan2_6baa plan2_6bab
theorem leaf2_6ba : check false plan2_6ba ⟨142740553728,178039816192,236021874688,254745247744⟩ piece2_6ba = true :=
  fork_pass (by decide +kernel) eq2_6baa eq2_6bab leaf2_6baa leaf2_6bab

@[expose] def piece2_6bb : ℕ := eval% splitWord false true piece2_6b
theorem eq2_6bb : splitWord false true piece2_6b = piece2_6bb := by decide +kernel
@[expose] def plan2_6bb : Plan := (.branch true (.curve 729) (.curve 787))
theorem leaf2_6bb : check false plan2_6bb ⟨178039816192,213339078656,236021874688,254745247744⟩ piece2_6bb = true :=
  by decide +kernel

@[expose] def plan2_6b : Plan := .branch false plan2_6ba plan2_6bb
theorem leaf2_6b : check false plan2_6b ⟨142740553728,213339078656,236021874688,254745247744⟩ piece2_6b = true :=
  fork_pass (by decide +kernel) eq2_6ba eq2_6bb leaf2_6ba leaf2_6bb

@[expose] def plan2_6 : Plan := .branch true plan2_6a plan2_6b
theorem leaf2_6 : check false plan2_6 ⟨142740553728,213339078656,217298501632,254745247744⟩ base2_6 = true :=
  fork_pass (by decide +kernel) eq2_6a eq2_6b leaf2_6a leaf2_6b

end FormalChemResearch.PerdewSunFx.D128.Replay
