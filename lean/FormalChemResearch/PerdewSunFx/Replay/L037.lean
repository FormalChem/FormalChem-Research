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

@[expose] def piece2_8a : ℕ := eval% splitWord true false base2_8
theorem eq2_8a : splitWord true false base2_8 = piece2_8a := by decide +kernel
@[expose] def plan2_8a : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 1416) (.curve 1497)) (.curve 891)) (.branch false (.curve 856) (.curve 931))) (.curve 481))
theorem leaf2_8a : check false plan2_8a ⟨142740553728,213339078656,292728864768,312056217600⟩ piece2_8a = true :=
  by decide +kernel

@[expose] def piece2_8b : ℕ := eval% splitWord true true base2_8
theorem eq2_8b : splitWord true true base2_8 = piece2_8b := by decide +kernel
@[expose] def plan2_8b : Plan := (.branch false (.branch true (.branch false (.curve 825) (.curve 893)) (.curve 769)) (.branch true (.curve 730) (.curve 789)))
theorem leaf2_8b : check false plan2_8b ⟨142740553728,213339078656,312056217600,331383570432⟩ piece2_8b = true :=
  by decide +kernel

@[expose] def plan2_8 : Plan := .branch true plan2_8a plan2_8b
theorem leaf2_8 : check false plan2_8 ⟨142740553728,213339078656,292728864768,331383570432⟩ base2_8 = true :=
  fork_pass (by decide +kernel) eq2_8a eq2_8b leaf2_8a leaf2_8b

end FormalChemResearch.PerdewSunFx.D128.Replay
