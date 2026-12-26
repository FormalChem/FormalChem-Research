module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F004
public import FormalChemResearch.PerdewSunFx.Replay.F005

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan0_16 : Plan := (.curve 3)
theorem leaf0_16 : check false plan0_16 ⟨0,71538049024,630152232960,678604832768⟩ base0_16 = true := by
  decide +kernel

@[expose] def plan0_17 : Plan := (.curve 4)
theorem leaf0_17 : check false plan0_17 ⟨0,71538049024,678604832768,729070698496⟩ base0_17 = true := by
  decide +kernel

@[expose] def plan0_18 : Plan := (.curve 5)
theorem leaf0_18 : check false plan0_18 ⟨0,71538049024,729070698496,781751156736⟩ base0_18 = true := by
  decide +kernel

@[expose] def plan0_19 : Plan := (.curve 6)
theorem leaf0_19 : check false plan0_19 ⟨0,71538049024,781751156736,836914642944⟩ base0_19 = true := by
  decide +kernel

@[expose] def plan0_20 : Plan := (.curve 7)
theorem leaf0_20 : check false plan0_20 ⟨0,71538049024,836914642944,894896701440⟩ base0_20 = true := by
  decide +kernel

@[expose] def plan0_21 : Plan := (.curve 8)
theorem leaf0_21 : check false plan0_21 ⟨0,71538049024,894896701440,956032876544⟩ base0_21 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
