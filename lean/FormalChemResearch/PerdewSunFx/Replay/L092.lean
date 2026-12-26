module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F053
public import FormalChemResearch.PerdewSunFx.Replay.F054

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan6_12 : Plan := (.curve 115)
theorem leaf6_12 : check false plan6_12 ⟨418625093632,483854909440,452313743360,494726545408⟩ base6_12 = true := by
  decide +kernel

@[expose] def plan6_13 : Plan := (.branch false (.curve 309) (.curve 343))
theorem leaf6_13 : check false plan6_13 ⟨418625093632,483854909440,494726545408,538414415872⟩ base6_13 = true := by
  decide +kernel

@[expose] def plan6_14 : Plan := (.curve 116)
theorem leaf6_14 : check false plan6_14 ⟨418625093632,483854909440,538414415872,583511572480⟩ base6_14 = true := by
  decide +kernel

@[expose] def plan6_15 : Plan := (.curve 117)
theorem leaf6_15 : check false plan6_15 ⟨418625093632,483854909440,583511572480,630152232960⟩ base6_15 = true := by
  decide +kernel

@[expose] def plan6_16 : Plan := (.curve 118)
theorem leaf6_16 : check false plan6_16 ⟨418625093632,483854909440,630152232960,678604832768⟩ base6_16 = true := by
  decide +kernel

@[expose] def plan6_18 : Plan := (.curve 119)
theorem leaf6_18 : check false plan6_18 ⟨418625093632,483854909440,729070698496,781751156736⟩ base6_18 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
