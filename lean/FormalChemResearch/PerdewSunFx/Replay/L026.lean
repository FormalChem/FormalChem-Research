module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F013
public import FormalChemResearch.PerdewSunFx.Replay.F014

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan1_19 : Plan := (.branch false (.curve 305) (.branch true (.curve 510) (.curve 560)))
theorem leaf1_19 : check false plan1_19 ⟨71538049024,142740553728,781751156736,836914642944⟩ base1_19 = true := by
  decide +kernel

@[expose] def plan1_20 : Plan := (.curve 21)
theorem leaf1_20 : check false plan1_20 ⟨71538049024,142740553728,836914642944,894896701440⟩ base1_20 = true := by
  decide +kernel

@[expose] def plan1_21 : Plan := (.curve 22)
theorem leaf1_21 : check false plan1_21 ⟨71538049024,142740553728,894896701440,956032876544⟩ base1_21 = true := by
  decide +kernel

@[expose] def plan1_22 : Plan := (.curve 23)
theorem leaf1_22 : check false plan1_22 ⟨71538049024,142740553728,956032876544,1020725821440⟩ base1_22 = true := by
  decide +kernel

@[expose] def plan1_23 : Plan := (.curve 24)
theorem leaf1_23 : check false plan1_23 ⟨71538049024,142740553728,1020725821440,1089445298176⟩ base1_23 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
