module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F037
public import FormalChemResearch.PerdewSunFx.Replay.F038
public import FormalChemResearch.PerdewSunFx.Replay.F039

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan4_18 : Plan := (.curve 78)
theorem leaf4_18 : check false plan4_18 ⟨283065188352,351583338496,729070698496,781751156736⟩ base4_18 = true := by
  decide +kernel

@[expose] def plan4_19 : Plan := (.curve 79)
theorem leaf4_19 : check false plan4_19 ⟨283065188352,351583338496,781751156736,836914642944⟩ base4_19 = true := by
  decide +kernel

@[expose] def plan4_20 : Plan := (.curve 80)
theorem leaf4_20 : check false plan4_20 ⟨283065188352,351583338496,836914642944,894896701440⟩ base4_20 = true := by
  decide +kernel

@[expose] def plan4_21 : Plan := (.curve 81)
theorem leaf4_21 : check false plan4_21 ⟨283065188352,351583338496,894896701440,956032876544⟩ base4_21 = true := by
  decide +kernel

@[expose] def plan4_22 : Plan := (.curve 82)
theorem leaf4_22 : check false plan4_22 ⟨283065188352,351583338496,956032876544,1020725821440⟩ base4_22 = true := by
  decide +kernel

@[expose] def plan4_23 : Plan := (.curve 83)
theorem leaf4_23 : check false plan4_23 ⟨283065188352,351583338496,1020725821440,1089445298176⟩ base4_23 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
