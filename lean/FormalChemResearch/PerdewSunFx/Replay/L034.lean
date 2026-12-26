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

@[expose] def piece2_5a : ℕ := eval% splitWord true false base2_5
theorem eq2_5a : splitWord true false base2_5 = piece2_5a := by decide +kernel
@[expose] def plan2_5a : Plan := (.branch true (.curve 516) (.curve 576))
theorem leaf2_5a : check false plan2_5a ⟨142740553728,213339078656,180388626432,198843564032⟩ piece2_5a = true :=
  by decide +kernel

@[expose] def piece2_5b : ℕ := eval% splitWord true true base2_5
theorem eq2_5b : splitWord true true base2_5 = piece2_5b := by decide +kernel
@[expose] def piece2_5ba : ℕ := eval% splitWord true false piece2_5b
theorem eq2_5ba : splitWord true false piece2_5b = piece2_5ba := by decide +kernel
@[expose] def plan2_5ba : Plan := (.branch false (.curve 625) (.branch true (.curve 1017) (.curve 1129)))
theorem leaf2_5ba : check false plan2_5ba ⟨142740553728,213339078656,198843564032,208071032832⟩ piece2_5ba = true :=
  by decide +kernel

@[expose] def piece2_5bb : ℕ := eval% splitWord true true piece2_5b
theorem eq2_5bb : splitWord true true piece2_5b = piece2_5bb := by decide +kernel
@[expose] def plan2_5bb : Plan := (.branch false (.curve 647) (.branch true (.curve 1042) (.branch false (.curve 1281) (.branch true (.branch false (.curve 1940) (.curve 2017)) (.curve 1892)))))
theorem leaf2_5bb : check false plan2_5bb ⟨142740553728,213339078656,208071032832,217298501632⟩ piece2_5bb = true :=
  by decide +kernel

@[expose] def plan2_5b : Plan := .branch true plan2_5ba plan2_5bb
theorem leaf2_5b : check false plan2_5b ⟨142740553728,213339078656,198843564032,217298501632⟩ piece2_5b = true :=
  fork_pass (by decide +kernel) eq2_5ba eq2_5bb leaf2_5ba leaf2_5bb

@[expose] def plan2_5 : Plan := .branch true plan2_5a plan2_5b
theorem leaf2_5 : check false plan2_5 ⟨142740553728,213339078656,180388626432,217298501632⟩ base2_5 = true :=
  fork_pass (by decide +kernel) eq2_5a eq2_5b leaf2_5a leaf2_5b

end FormalChemResearch.PerdewSunFx.D128.Replay
