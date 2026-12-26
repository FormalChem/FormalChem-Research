module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F021
public import FormalChemResearch.PerdewSunFx.Replay.F022

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan2_19 : Plan := (.branch false (.branch true (.curve 499) (.curve 548)) (.curve 340))
theorem leaf2_19 : check false plan2_19 ⟨142740553728,213339078656,781751156736,836914642944⟩ base2_19 = true := by
  decide +kernel

@[expose] def plan2_20 : Plan := (.curve 38)
theorem leaf2_20 : check false plan2_20 ⟨142740553728,213339078656,836914642944,894896701440⟩ base2_20 = true := by
  decide +kernel

@[expose] def plan2_21 : Plan := (.curve 39)
theorem leaf2_21 : check false plan2_21 ⟨142740553728,213339078656,894896701440,956032876544⟩ base2_21 = true := by
  decide +kernel

@[expose] def plan2_22 : Plan := (.curve 40)
theorem leaf2_22 : check false plan2_22 ⟨142740553728,213339078656,956032876544,1020725821440⟩ base2_22 = true := by
  decide +kernel

@[expose] def plan2_23 : Plan := (.curve 41)
theorem leaf2_23 : check false plan2_23 ⟨142740553728,213339078656,1020725821440,1089445298176⟩ base2_23 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
