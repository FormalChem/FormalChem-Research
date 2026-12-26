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

@[expose] def piece2_7a : ℕ := eval% splitWord true false base2_7
theorem eq2_7a : splitWord true false base2_7 = piece2_7a := by decide +kernel
@[expose] def plan2_7a : Plan := (.branch false (.curve 460) (.branch true (.curve 724) (.curve 783)))
theorem leaf2_7a : check false plan2_7a ⟨142740553728,213339078656,254745247744,273737056256⟩ piece2_7a = true :=
  by decide +kernel

@[expose] def piece2_7b : ℕ := eval% splitWord true true base2_7
theorem eq2_7b : splitWord true true base2_7 = piece2_7b := by decide +kernel
@[expose] def piece2_7ba : ℕ := eval% splitWord false false piece2_7b
theorem eq2_7ba : splitWord false false piece2_7b = piece2_7ba := by decide +kernel
@[expose] def plan2_7ba : Plan := (.branch true (.curve 713) (.branch false (.curve 861) (.branch true (.curve 1466) (.branch false (.branch true (.curve 2098) (.branch false (.curve 2263) (.curve 2352))) (.curve 1693)))))
theorem leaf2_7ba : check false plan2_7ba ⟨142740553728,178039816192,273737056256,292728864768⟩ piece2_7ba = true :=
  by decide +kernel

@[expose] def piece2_7bb : ℕ := eval% splitWord false true piece2_7b
theorem eq2_7bb : splitWord false true piece2_7b = piece2_7bb := by decide +kernel
@[expose] def plan2_7bb : Plan := (.branch true (.branch false (.curve 834) (.branch true (.curve 1453) (.curve 1533))) (.curve 788))
theorem leaf2_7bb : check false plan2_7bb ⟨178039816192,213339078656,273737056256,292728864768⟩ piece2_7bb = true :=
  by decide +kernel

@[expose] def plan2_7b : Plan := .branch false plan2_7ba plan2_7bb
theorem leaf2_7b : check false plan2_7b ⟨142740553728,213339078656,273737056256,292728864768⟩ piece2_7b = true :=
  fork_pass (by decide +kernel) eq2_7ba eq2_7bb leaf2_7ba leaf2_7bb

@[expose] def plan2_7 : Plan := .branch true plan2_7a plan2_7b
theorem leaf2_7 : check false plan2_7 ⟨142740553728,213339078656,254745247744,292728864768⟩ base2_7 = true :=
  fork_pass (by decide +kernel) eq2_7a eq2_7b leaf2_7a leaf2_7b

end FormalChemResearch.PerdewSunFx.D128.Replay
