module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F109
public import FormalChemResearch.PerdewSunFx.Replay.F110

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan14_15 : Plan := (.curve 267)
theorem leaf14_15 : check false plan14_15 ⟨869059788800,911069937664,583511572480,630152232960⟩ base14_15 = true := by
  decide +kernel

@[expose] def plan14_16 : Plan := (.curve 268)
theorem leaf14_16 : check false plan14_16 ⟨869059788800,911069937664,630152232960,678604832768⟩ base14_16 = true := by
  decide +kernel

@[expose] def plan14_17 : Plan := (.curve 269)
theorem leaf14_17 : check false plan14_17 ⟨869059788800,911069937664,678604832768,729070698496⟩ base14_17 = true := by
  decide +kernel

@[expose] def plan14_18 : Plan := (.branch false (.curve 329) (.branch false (.curve 457) (.branch true (.curve 722) (.curve 780))))
theorem leaf14_18 : check false plan14_18 ⟨869059788800,911069937664,729070698496,781751156736⟩ base14_18 = true := by
  decide +kernel

@[expose] def plan14_19 : Plan := (.branch false (.branch false (.curve 451) (.curve 472)) (.curve 367))
theorem leaf14_19 : check false plan14_19 ⟨869059788800,911069937664,781751156736,836914642944⟩ base14_19 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
