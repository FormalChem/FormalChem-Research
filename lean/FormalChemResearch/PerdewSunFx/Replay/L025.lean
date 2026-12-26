module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F011
public import FormalChemResearch.PerdewSunFx.Replay.F012

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan1_14 : Plan := (.curve 18)
theorem leaf1_14 : check false plan1_14 ⟨71538049024,142740553728,538414415872,583511572480⟩ base1_14 = true := by
  decide +kernel

@[expose] def plan1_15 : Plan := (.branch true (.curve 382) (.curve 416))
theorem leaf1_15 : check false plan1_15 ⟨71538049024,142740553728,583511572480,630152232960⟩ base1_15 = true := by
  decide +kernel

@[expose] def plan1_16 : Plan := (.curve 19)
theorem leaf1_16 : check false plan1_16 ⟨71538049024,142740553728,630152232960,678604832768⟩ base1_16 = true := by
  decide +kernel

@[expose] def plan1_17 : Plan := (.branch false (.curve 304) (.branch true (.curve 509) (.curve 559)))
theorem leaf1_17 : check false plan1_17 ⟨71538049024,142740553728,678604832768,729070698496⟩ base1_17 = true := by
  decide +kernel

@[expose] def plan1_18 : Plan := (.curve 20)
theorem leaf1_18 : check false plan1_18 ⟨71538049024,142740553728,729070698496,781751156736⟩ base1_18 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
