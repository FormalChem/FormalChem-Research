module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F043
public import FormalChemResearch.PerdewSunFx.Replay.F044

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan5_7 : Plan := (.curve 92)
theorem leaf5_7 : check false plan5_7 ⟨351583338496,418625093632,254745247744,292728864768⟩ base5_7 = true := by
  decide +kernel

@[expose] def plan5_8 : Plan := (.branch true (.curve 390) (.branch false (.curve 468) (.curve 491)))
theorem leaf5_8 : check false plan5_8 ⟨351583338496,418625093632,292728864768,331383570432⟩ base5_8 = true := by
  decide +kernel

@[expose] def plan5_9 : Plan := (.branch true (.curve 391) (.curve 428))
theorem leaf5_9 : check false plan5_9 ⟨351583338496,418625093632,331383570432,370776473600⟩ base5_9 = true := by
  decide +kernel

@[expose] def plan5_10 : Plan := (.branch true (.branch false (.curve 463) (.curve 484)) (.curve 429))
theorem leaf5_10 : check false plan5_10 ⟨351583338496,418625093632,370776473600,411041792000⟩ base5_10 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
