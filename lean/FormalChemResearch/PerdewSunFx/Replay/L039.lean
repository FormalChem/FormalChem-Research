module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F020
public import FormalChemResearch.PerdewSunFx.Replay.F021

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan2_15 : Plan := (.curve 36)
theorem leaf2_15 : check false plan2_15 ⟨142740553728,213339078656,583511572480,630152232960⟩ base2_15 = true := by
  decide +kernel

@[expose] def plan2_16 : Plan := (.curve 37)
theorem leaf2_16 : check false plan2_16 ⟨142740553728,213339078656,630152232960,678604832768⟩ base2_16 = true := by
  decide +kernel

@[expose] def plan2_17 : Plan := (.branch false (.branch true (.curve 497) (.curve 546)) (.curve 338))
theorem leaf2_17 : check false plan2_17 ⟨142740553728,213339078656,678604832768,729070698496⟩ base2_17 = true := by
  decide +kernel

@[expose] def plan2_18 : Plan := (.branch false (.branch true (.curve 498) (.curve 547)) (.curve 339))
theorem leaf2_18 : check false plan2_18 ⟨142740553728,213339078656,729070698496,781751156736⟩ base2_18 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
