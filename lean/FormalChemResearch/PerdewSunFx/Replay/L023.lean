module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F010
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F010
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece1_8a : ℕ := eval% splitWord true false base1_8
theorem eq1_8a : splitWord true false base1_8 = piece1_8a := by decide +kernel
@[expose] def piece1_8aa : ℕ := eval% splitWord false false piece1_8a
theorem eq1_8aa : splitWord false false piece1_8a = piece1_8aa := by decide +kernel
@[expose] def plan1_8aa : Plan := (.branch true (.branch false (.branch true (.curve 1415) (.curve 1496)) (.curve 890)) (.branch false (.curve 855) (.branch true (.branch false (.curve 1596) (.curve 1666)) (.curve 1544))))
theorem leaf1_8aa : check false plan1_8aa ⟨71538049024,107139301376,292728864768,312056217600⟩ piece1_8aa = true :=
  by decide +kernel

@[expose] def piece1_8ab : ℕ := eval% splitWord false true piece1_8a
theorem eq1_8ab : splitWord false true piece1_8a = piece1_8ab := by decide +kernel
@[expose] def piece1_8aba : ℕ := eval% splitWord true false piece1_8ab
theorem eq1_8aba : splitWord true false piece1_8ab = piece1_8aba := by decide +kernel
@[expose] def plan1_8aba : Plan := (.branch false (.curve 831) (.branch true (.curve 1452) (.branch false (.curve 1621) (.curve 1686))))
theorem leaf1_8aba : check false plan1_8aba ⟨107139301376,142740553728,292728864768,302392541184⟩ piece1_8aba = true :=
  by decide +kernel

@[expose] def piece1_8abb : ℕ := eval% splitWord true true piece1_8ab
theorem eq1_8abb : splitWord true true piece1_8ab = piece1_8abb := by decide +kernel
@[expose] def plan1_8abb : Plan := (.branch false (.branch true (.branch false (.curve 1582) (.branch true (.curve 2108) (.curve 2182))) (.curve 1519)) (.curve 938))
theorem leaf1_8abb : check false plan1_8abb ⟨107139301376,142740553728,302392541184,312056217600⟩ piece1_8abb = true :=
  by decide +kernel

@[expose] def plan1_8ab : Plan := .branch true plan1_8aba plan1_8abb
theorem leaf1_8ab : check false plan1_8ab ⟨107139301376,142740553728,292728864768,312056217600⟩ piece1_8ab = true :=
  fork_pass (by decide +kernel) eq1_8aba eq1_8abb leaf1_8aba leaf1_8abb

@[expose] def plan1_8a : Plan := .branch false plan1_8aa plan1_8ab
theorem leaf1_8a : check false plan1_8a ⟨71538049024,142740553728,292728864768,312056217600⟩ piece1_8a = true :=
  fork_pass (by decide +kernel) eq1_8aa eq1_8ab leaf1_8aa leaf1_8ab

@[expose] def piece1_8b : ℕ := eval% splitWord true true base1_8
theorem eq1_8b : splitWord true true base1_8 = piece1_8b := by decide +kernel
@[expose] def plan1_8b : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 1417) (.curve 1498)) (.curve 892)) (.curve 767)) (.curve 488))
theorem leaf1_8b : check false plan1_8b ⟨71538049024,142740553728,312056217600,331383570432⟩ piece1_8b = true :=
  by decide +kernel

@[expose] def plan1_8 : Plan := .branch true plan1_8a plan1_8b
theorem leaf1_8 : check false plan1_8 ⟨71538049024,142740553728,292728864768,331383570432⟩ base1_8 = true :=
  fork_pass (by decide +kernel) eq1_8a eq1_8b leaf1_8a leaf1_8b

end FormalChemResearch.PerdewSunFx.D128.Replay
