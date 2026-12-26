module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F028
public import FormalChemResearch.PerdewSunFx.Replay.F029

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan3_14 : Plan := (.curve 52)
theorem leaf3_14 : check false plan3_14 ⟨213339078656,283065188352,538414415872,583511572480⟩ base3_14 = true := by
  decide +kernel

@[expose] def plan3_15 : Plan := (.curve 53)
theorem leaf3_15 : check false plan3_15 ⟨213339078656,283065188352,583511572480,630152232960⟩ base3_15 = true := by
  decide +kernel

@[expose] def plan3_16 : Plan := (.curve 54)
theorem leaf3_16 : check false plan3_16 ⟨213339078656,283065188352,630152232960,678604832768⟩ base3_16 = true := by
  decide +kernel

@[expose] def plan3_17 : Plan := (.curve 55)
theorem leaf3_17 : check false plan3_17 ⟨213339078656,283065188352,678604832768,729070698496⟩ base3_17 = true := by
  decide +kernel

@[expose] def plan3_18 : Plan := (.curve 56)
theorem leaf3_18 : check false plan3_18 ⟨213339078656,283065188352,729070698496,781751156736⟩ base3_18 = true := by
  decide +kernel

@[expose] def plan3_19 : Plan := (.curve 57)
theorem leaf3_19 : check false plan3_19 ⟨213339078656,283065188352,781751156736,836914642944⟩ base3_19 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
