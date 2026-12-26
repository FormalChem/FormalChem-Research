module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F017
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F017
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece2_4a : ℕ := eval% splitWord true false base2_4
theorem eq2_4a : splitWord true false base2_4 = piece2_4a := by decide +kernel
@[expose] def piece2_4aa : ℕ := eval% splitWord true false piece2_4a
theorem eq2_4aa : splitWord true false piece2_4a = piece2_4aa := by decide +kernel
@[expose] def plan2_4aa : Plan := (.branch false (.curve 618) (.branch true (.branch false (.curve 1205) (.curve 1323)) (.curve 1117)))
theorem leaf2_4aa : check false plan2_4aa ⟨142740553728,213339078656,143814295552,152957878272⟩ piece2_4aa = true :=
  by decide +kernel

@[expose] def piece2_4ab : ℕ := eval% splitWord true true piece2_4a
theorem eq2_4ab : splitWord true true piece2_4a = piece2_4ab := by decide +kernel
@[expose] def plan2_4ab : Plan := (.branch false (.curve 639) (.branch true (.curve 1031) (.branch false (.branch true (.curve 1741) (.curve 1839)) (.branch true (.curve 1790) (.curve 1890)))))
theorem leaf2_4ab : check false plan2_4ab ⟨142740553728,213339078656,152957878272,162101460992⟩ piece2_4ab = true :=
  by decide +kernel

@[expose] def plan2_4a : Plan := .branch true plan2_4aa plan2_4ab
theorem leaf2_4a : check false plan2_4a ⟨142740553728,213339078656,143814295552,162101460992⟩ piece2_4a = true :=
  fork_pass (by decide +kernel) eq2_4aa eq2_4ab leaf2_4aa leaf2_4ab

@[expose] def piece2_4b : ℕ := eval% splitWord true true base2_4
theorem eq2_4b : splitWord true true base2_4 = piece2_4b := by decide +kernel
@[expose] def piece2_4ba : ℕ := eval% splitWord true false piece2_4b
theorem eq2_4ba : splitWord true false piece2_4b = piece2_4ba := by decide +kernel
@[expose] def piece2_4baa : ℕ := eval% splitWord false false piece2_4ba
theorem eq2_4baa : splitWord false false piece2_4ba = piece2_4baa := by decide +kernel
@[expose] def plan2_4baa : Plan := (.branch true (.curve 974) (.branch false (.curve 1242) (.curve 1358)))
theorem leaf2_4baa : check false plan2_4baa ⟨142740553728,178039816192,162101460992,171245043712⟩ piece2_4baa = true :=
  by decide +kernel

@[expose] def piece2_4bab : ℕ := eval% splitWord false true piece2_4ba
theorem eq2_4bab : splitWord false true piece2_4ba = piece2_4bab := by decide +kernel
@[expose] def piece2_4baba : ℕ := eval% splitWord true false piece2_4bab
theorem eq2_4baba : splitWord true false piece2_4bab = piece2_4baba := by decide +kernel
@[expose] def plan2_4baba : Plan := (.branch false (.branch true (.branch false (.curve 1912) (.curve 1982)) (.curve 1813)) (.branch true (.curve 1763) (.curve 1863)))
theorem leaf2_4baba : check false plan2_4baba ⟨178039816192,213339078656,162101460992,166673252352⟩ piece2_4baba = true :=
  by decide +kernel

@[expose] def piece2_4babb : ℕ := eval% splitWord true true piece2_4bab
theorem eq2_4babb : splitWord true true piece2_4bab = piece2_4babb := by decide +kernel
@[expose] def plan2_4babb : Plan := (.branch false (.curve 1267) (.branch true (.branch false (.branch true (.branch false (.branch true (.curve 2838) (.curve 2863)) (.curve 2534)) (.curve 2444)) (.curve 2016)) (.curve 1887)))
theorem leaf2_4babb : check false plan2_4babb ⟨178039816192,213339078656,166673252352,171245043712⟩ piece2_4babb = true :=
  by decide +kernel

@[expose] def plan2_4bab : Plan := .branch true plan2_4baba plan2_4babb
theorem leaf2_4bab : check false plan2_4bab ⟨178039816192,213339078656,162101460992,171245043712⟩ piece2_4bab = true :=
  fork_pass (by decide +kernel) eq2_4baba eq2_4babb leaf2_4baba leaf2_4babb

@[expose] def plan2_4ba : Plan := .branch false plan2_4baa plan2_4bab
theorem leaf2_4ba : check false plan2_4ba ⟨142740553728,213339078656,162101460992,171245043712⟩ piece2_4ba = true :=
  fork_pass (by decide +kernel) eq2_4baa eq2_4bab leaf2_4baa leaf2_4bab

@[expose] def piece2_4bb : ℕ := eval% splitWord true true piece2_4b
theorem eq2_4bb : splitWord true true piece2_4b = piece2_4bb := by decide +kernel
@[expose] def plan2_4bb : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 1715) (.curve 1809)) (.branch true (.curve 1759) (.curve 1858))) (.branch false (.curve 1255) (.curve 1368))) (.curve 688))
theorem leaf2_4bb : check false plan2_4bb ⟨142740553728,213339078656,171245043712,180388626432⟩ piece2_4bb = true :=
  by decide +kernel

@[expose] def plan2_4b : Plan := .branch true plan2_4ba plan2_4bb
theorem leaf2_4b : check false plan2_4b ⟨142740553728,213339078656,162101460992,180388626432⟩ piece2_4b = true :=
  fork_pass (by decide +kernel) eq2_4ba eq2_4bb leaf2_4ba leaf2_4bb

@[expose] def plan2_4 : Plan := .branch true plan2_4a plan2_4b
theorem leaf2_4 : check false plan2_4 ⟨142740553728,213339078656,143814295552,180388626432⟩ base2_4 = true :=
  fork_pass (by decide +kernel) eq2_4a eq2_4b leaf2_4a leaf2_4b

end FormalChemResearch.PerdewSunFx.D128.Replay
