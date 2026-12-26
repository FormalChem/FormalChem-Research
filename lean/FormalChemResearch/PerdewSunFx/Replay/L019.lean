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

@[expose] def piece1_4a : ℕ := eval% splitWord true false base1_4
theorem eq1_4a : splitWord true false base1_4 = piece1_4a := by decide +kernel
@[expose] def piece1_4aa : ℕ := eval% splitWord true false piece1_4a
theorem eq1_4aa : splitWord true false piece1_4a = piece1_4aa := by decide +kernel
@[expose] def piece1_4aaa : ℕ := eval% splitWord false false piece1_4aa
theorem eq1_4aaa : splitWord false false piece1_4aa = piece1_4aaa := by decide +kernel
@[expose] def plan1_4aaa : Plan := (.branch true (.branch false (.curve 1178) (.curve 1298)) (.branch false (.branch true (.curve 1727) (.curve 1822)) (.curve 1351)))
theorem leaf1_4aaa : check false plan1_4aaa ⟨71538049024,107139301376,143814295552,152957878272⟩ piece1_4aaa = true :=
  by decide +kernel

@[expose] def piece1_4aab : ℕ := eval% splitWord false true piece1_4aa
theorem eq1_4aab : splitWord false true piece1_4aa = piece1_4aab := by decide +kernel
@[expose] def plan1_4aab : Plan := (.branch true (.branch false (.branch true (.curve 1717) (.curve 1811)) (.curve 1320)) (.curve 1115))
theorem leaf1_4aab : check false plan1_4aab ⟨107139301376,142740553728,143814295552,152957878272⟩ piece1_4aab = true :=
  by decide +kernel

@[expose] def plan1_4aa : Plan := .branch false plan1_4aaa plan1_4aab
theorem leaf1_4aa : check false plan1_4aa ⟨71538049024,142740553728,143814295552,152957878272⟩ piece1_4aa = true :=
  fork_pass (by decide +kernel) eq1_4aaa eq1_4aab leaf1_4aaa leaf1_4aab

@[expose] def piece1_4ab : ℕ := eval% splitWord true true piece1_4a
theorem eq1_4ab : splitWord true true piece1_4a = piece1_4ab := by decide +kernel
@[expose] def plan1_4ab : Plan := (.curve 573)
theorem leaf1_4ab : check false plan1_4ab ⟨71538049024,142740553728,152957878272,162101460992⟩ piece1_4ab = true :=
  by decide +kernel

@[expose] def plan1_4a : Plan := .branch true plan1_4aa plan1_4ab
theorem leaf1_4a : check false plan1_4a ⟨71538049024,142740553728,143814295552,162101460992⟩ piece1_4a = true :=
  fork_pass (by decide +kernel) eq1_4aa eq1_4ab leaf1_4aa leaf1_4ab

@[expose] def piece1_4b : ℕ := eval% splitWord true true base1_4
theorem eq1_4b : splitWord true true base1_4 = piece1_4b := by decide +kernel
@[expose] def piece1_4ba : ℕ := eval% splitWord true false piece1_4b
theorem eq1_4ba : splitWord true false piece1_4b = piece1_4ba := by decide +kernel
@[expose] def plan1_4ba : Plan := (.branch false (.curve 624) (.branch true (.curve 1015) (.curve 1127)))
theorem leaf1_4ba : check false plan1_4ba ⟨71538049024,142740553728,162101460992,171245043712⟩ piece1_4ba = true :=
  by decide +kernel

@[expose] def piece1_4bb : ℕ := eval% splitWord true true piece1_4b
theorem eq1_4bb : splitWord true true piece1_4b = piece1_4bb := by decide +kernel
@[expose] def plan1_4bb : Plan := (.branch false (.branch true (.curve 993) (.curve 1103)) (.branch true (.branch false (.curve 1221) (.branch true (.curve 1766) (.curve 1867))) (.branch false (.curve 1279) (.curve 1393))))
theorem leaf1_4bb : check false plan1_4bb ⟨71538049024,142740553728,171245043712,180388626432⟩ piece1_4bb = true :=
  by decide +kernel

@[expose] def plan1_4b : Plan := .branch true plan1_4ba plan1_4bb
theorem leaf1_4b : check false plan1_4b ⟨71538049024,142740553728,162101460992,180388626432⟩ piece1_4b = true :=
  fork_pass (by decide +kernel) eq1_4ba eq1_4bb leaf1_4ba leaf1_4bb

@[expose] def plan1_4 : Plan := .branch true plan1_4a plan1_4b
theorem leaf1_4 : check false plan1_4 ⟨71538049024,142740553728,143814295552,180388626432⟩ base1_4 = true :=
  fork_pass (by decide +kernel) eq1_4a eq1_4b leaf1_4a leaf1_4b

end FormalChemResearch.PerdewSunFx.D128.Replay
