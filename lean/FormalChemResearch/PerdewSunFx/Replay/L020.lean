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

@[expose] def piece1_5a : ℕ := eval% splitWord true false base1_5
theorem eq1_5a : splitWord true false base1_5 = piece1_5a := by decide +kernel
@[expose] def piece1_5aa : ℕ := eval% splitWord true false piece1_5a
theorem eq1_5aa : splitWord true false piece1_5a = piece1_5aa := by decide +kernel
@[expose] def piece1_5aaa : ℕ := eval% splitWord false false piece1_5aa
theorem eq1_5aaa : splitWord false false piece1_5aa = piece1_5aaa := by decide +kernel
@[expose] def plan1_5aaa : Plan := (.branch true (.branch false (.curve 1179) (.curve 1299)) (.curve 1071))
theorem leaf1_5aaa : check false plan1_5aaa ⟨71538049024,107139301376,180388626432,189616095232⟩ piece1_5aaa = true :=
  by decide +kernel

@[expose] def piece1_5aab : ℕ := eval% splitWord false true piece1_5aa
theorem eq1_5aab : splitWord false true piece1_5aa = piece1_5aab := by decide +kernel
@[expose] def plan1_5aab : Plan := (.branch true (.branch false (.branch true (.curve 1718) (.branch false (.branch true (.branch false (.curve 2495) (.curve 2537)) (.curve 2448)) (.curve 2029))) (.curve 1321)) (.curve 1116))
theorem leaf1_5aab : check false plan1_5aab ⟨107139301376,142740553728,180388626432,189616095232⟩ piece1_5aab = true :=
  by decide +kernel

@[expose] def plan1_5aa : Plan := .branch false plan1_5aaa plan1_5aab
theorem leaf1_5aa : check false plan1_5aa ⟨71538049024,142740553728,180388626432,189616095232⟩ piece1_5aa = true :=
  fork_pass (by decide +kernel) eq1_5aaa eq1_5aab leaf1_5aaa leaf1_5aab

@[expose] def piece1_5ab : ℕ := eval% splitWord true true piece1_5a
theorem eq1_5ab : splitWord true true piece1_5a = piece1_5ab := by decide +kernel
@[expose] def plan1_5ab : Plan := (.curve 574)
theorem leaf1_5ab : check false plan1_5ab ⟨71538049024,142740553728,189616095232,198843564032⟩ piece1_5ab = true :=
  by decide +kernel

@[expose] def plan1_5a : Plan := .branch true plan1_5aa plan1_5ab
theorem leaf1_5a : check false plan1_5a ⟨71538049024,142740553728,180388626432,198843564032⟩ piece1_5a = true :=
  fork_pass (by decide +kernel) eq1_5aa eq1_5ab leaf1_5aa leaf1_5ab

@[expose] def piece1_5b : ℕ := eval% splitWord true true base1_5
theorem eq1_5b : splitWord true true base1_5 = piece1_5b := by decide +kernel
@[expose] def plan1_5b : Plan := (.branch true (.curve 529) (.branch false (.branch true (.curve 994) (.curve 1104)) (.branch true (.curve 1040) (.branch false (.curve 1280) (.curve 1394)))))
theorem leaf1_5b : check false plan1_5b ⟨71538049024,142740553728,198843564032,217298501632⟩ piece1_5b = true :=
  by decide +kernel

@[expose] def plan1_5 : Plan := .branch true plan1_5a plan1_5b
theorem leaf1_5 : check false plan1_5 ⟨71538049024,142740553728,180388626432,217298501632⟩ base1_5 = true :=
  fork_pass (by decide +kernel) eq1_5a eq1_5b leaf1_5a leaf1_5b

end FormalChemResearch.PerdewSunFx.D128.Replay
