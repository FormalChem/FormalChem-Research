module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F103
public import FormalChemResearch.PerdewSunFx.Replay.F104
public import FormalChemResearch.PerdewSunFx.Replay.F105

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan13_15 : Plan := (.curve 252)
theorem leaf13_15 : check false plan13_15 ⟨823358652416,869059788800,583511572480,630152232960⟩ base13_15 = true := by
  decide +kernel

@[expose] def plan13_16 : Plan := (.curve 253)
theorem leaf13_16 : check false plan13_16 ⟨823358652416,869059788800,630152232960,678604832768⟩ base13_16 = true := by
  decide +kernel

@[expose] def plan13_17 : Plan := (.curve 254)
theorem leaf13_17 : check false plan13_17 ⟨823358652416,869059788800,678604832768,729070698496⟩ base13_17 = true := by
  decide +kernel

@[expose] def plan13_18 : Plan := (.curve 255)
theorem leaf13_18 : check false plan13_18 ⟨823358652416,869059788800,729070698496,781751156736⟩ base13_18 = true := by
  decide +kernel

@[expose] def plan13_19 : Plan := (.curve 256)
theorem leaf13_19 : check false plan13_19 ⟨823358652416,869059788800,781751156736,836914642944⟩ base13_19 = true := by
  decide +kernel

@[expose] def plan13_20 : Plan := (.branch false (.pay 173379748) (.curve 362))
theorem leaf13_20 : check false plan13_20 ⟨823358652416,869059788800,836914642944,894896701440⟩ base13_20 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
