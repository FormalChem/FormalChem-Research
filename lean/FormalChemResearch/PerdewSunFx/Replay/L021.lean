module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F009
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F009
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece1_6a : ℕ := eval% splitWord true false base1_6
theorem eq1_6a : splitWord true false base1_6 = piece1_6a := by decide +kernel
@[expose] def piece1_6aa : ℕ := eval% splitWord true false piece1_6a
theorem eq1_6aa : splitWord true false piece1_6a = piece1_6aa := by decide +kernel
@[expose] def plan1_6aa : Plan := (.branch false (.branch true (.curve 962) (.curve 1072)) (.branch true (.branch false (.curve 1204) (.curve 1322)) (.branch false (.curve 1262) (.curve 1374))))
theorem leaf1_6aa : check false plan1_6aa ⟨71538049024,142740553728,217298501632,226660188160⟩ piece1_6aa = true :=
  by decide +kernel

@[expose] def piece1_6ab : ℕ := eval% splitWord true true piece1_6a
theorem eq1_6ab : splitWord true true piece1_6a = piece1_6ab := by decide +kernel
@[expose] def plan1_6ab : Plan := (.branch false (.curve 637) (.branch true (.curve 1030) (.branch false (.branch true (.curve 1740) (.branch false (.curve 1957) (.curve 2042))) (.curve 1387))))
theorem leaf1_6ab : check false plan1_6ab ⟨71538049024,142740553728,226660188160,236021874688⟩ piece1_6ab = true :=
  by decide +kernel

@[expose] def plan1_6a : Plan := .branch true plan1_6aa plan1_6ab
theorem leaf1_6a : check false plan1_6a ⟨71538049024,142740553728,217298501632,236021874688⟩ piece1_6a = true :=
  fork_pass (by decide +kernel) eq1_6aa eq1_6ab leaf1_6aa leaf1_6ab

@[expose] def piece1_6b : ℕ := eval% splitWord true true base1_6
theorem eq1_6b : splitWord true true base1_6 = piece1_6b := by decide +kernel
@[expose] def piece1_6ba : ℕ := eval% splitWord true false piece1_6b
theorem eq1_6ba : splitWord true false piece1_6b = piece1_6ba := by decide +kernel
@[expose] def piece1_6baa : ℕ := eval% splitWord false false piece1_6ba
theorem eq1_6baa : splitWord false false piece1_6ba = piece1_6baa := by decide +kernel
@[expose] def plan1_6baa : Plan := (.branch true (.curve 972) (.branch false (.branch true (.curve 1730) (.curve 1826)) (.curve 1357)))
theorem leaf1_6baa : check false plan1_6baa ⟨71538049024,107139301376,236021874688,245383561216⟩ piece1_6baa = true :=
  by decide +kernel

@[expose] def piece1_6bab : ℕ := eval% splitWord false true piece1_6ba
theorem eq1_6bab : splitWord false true piece1_6ba = piece1_6bab := by decide +kernel
@[expose] def plan1_6bab : Plan := (.branch true (.branch false (.curve 1209) (.curve 1329)) (.branch false (.curve 1266) (.curve 1379)))
theorem leaf1_6bab : check false plan1_6bab ⟨107139301376,142740553728,236021874688,245383561216⟩ piece1_6bab = true :=
  by decide +kernel

@[expose] def plan1_6ba : Plan := .branch false plan1_6baa plan1_6bab
theorem leaf1_6ba : check false plan1_6ba ⟨71538049024,142740553728,236021874688,245383561216⟩ piece1_6ba = true :=
  fork_pass (by decide +kernel) eq1_6baa eq1_6bab leaf1_6baa leaf1_6bab

@[expose] def piece1_6bb : ℕ := eval% splitWord true true piece1_6b
theorem eq1_6bb : splitWord true true piece1_6b = piece1_6bb := by decide +kernel
@[expose] def piece1_6bba : ℕ := eval% splitWord false false piece1_6bb
theorem eq1_6bba : splitWord false false piece1_6bb = piece1_6bba := by decide +kernel
@[expose] def plan1_6bba : Plan := (.branch true (.curve 995) (.branch false (.curve 1253) (.curve 1367)))
theorem leaf1_6bba : check false plan1_6bba ⟨71538049024,107139301376,245383561216,254745247744⟩ piece1_6bba = true :=
  by decide +kernel

@[expose] def piece1_6bbb : ℕ := eval% splitWord false true piece1_6bb
theorem eq1_6bbb : splitWord false true piece1_6bb = piece1_6bbb := by decide +kernel
@[expose] def plan1_6bbb : Plan := (.branch true (.branch false (.curve 1222) (.branch true (.branch false (.branch true (.curve 2384) (.curve 2441)) (.curve 2007)) (.curve 1868))) (.curve 1153))
theorem leaf1_6bbb : check false plan1_6bbb ⟨107139301376,142740553728,245383561216,254745247744⟩ piece1_6bbb = true :=
  by decide +kernel

@[expose] def plan1_6bb : Plan := .branch false plan1_6bba plan1_6bbb
theorem leaf1_6bb : check false plan1_6bb ⟨71538049024,142740553728,245383561216,254745247744⟩ piece1_6bb = true :=
  fork_pass (by decide +kernel) eq1_6bba eq1_6bbb leaf1_6bba leaf1_6bbb

@[expose] def plan1_6b : Plan := .branch true plan1_6ba plan1_6bb
theorem leaf1_6b : check false plan1_6b ⟨71538049024,142740553728,236021874688,254745247744⟩ piece1_6b = true :=
  fork_pass (by decide +kernel) eq1_6ba eq1_6bb leaf1_6ba leaf1_6bb

@[expose] def plan1_6 : Plan := .branch true plan1_6a plan1_6b
theorem leaf1_6 : check false plan1_6 ⟨71538049024,142740553728,217298501632,254745247744⟩ base1_6 = true :=
  fork_pass (by decide +kernel) eq1_6a eq1_6b leaf1_6a leaf1_6b

end FormalChemResearch.PerdewSunFx.D128.Replay
