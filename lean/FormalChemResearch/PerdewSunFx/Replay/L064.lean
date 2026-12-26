module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F035
public import FormalChemResearch.PerdewSunFx.Replay.F036

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan4_7 : Plan := (.curve 70)
theorem leaf4_7 : check false plan4_7 ⟨283065188352,351583338496,254745247744,292728864768⟩ base4_7 = true := by
  decide +kernel

@[expose] def plan4_8 : Plan := (.branch true (.curve 388) (.curve 425))
theorem leaf4_8 : check false plan4_8 ⟨283065188352,351583338496,292728864768,331383570432⟩ base4_8 = true := by
  decide +kernel

@[expose] def plan4_9 : Plan := (.branch true (.branch false (.curve 462) (.curve 483)) (.branch false (.curve 467) (.curve 490)))
theorem leaf4_9 : check false plan4_9 ⟨283065188352,351583338496,331383570432,370776473600⟩ base4_9 = true := by
  decide +kernel

@[expose] def plan4_10 : Plan := (.curve 71)
theorem leaf4_10 : check false plan4_10 ⟨283065188352,351583338496,370776473600,411041792000⟩ base4_10 = true := by
  decide +kernel

@[expose] def plan4_11 : Plan := (.branch true (.curve 389) (.curve 426))
theorem leaf4_11 : check false plan4_11 ⟨283065188352,351583338496,411041792000,452313743360⟩ base4_11 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
