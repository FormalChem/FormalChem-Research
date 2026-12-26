module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F114

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan15_13 : Plan := (.curve 278)
theorem leaf15_13 : check false plan15_13 ⟨911069937664,949187772416,494726545408,538414415872⟩ base15_13 = true := by
  decide +kernel

@[expose] def plan15_14 : Plan := (.curve 279)
theorem leaf15_14 : check false plan15_14 ⟨911069937664,949187772416,538414415872,583511572480⟩ base15_14 = true := by
  decide +kernel

@[expose] def plan15_15 : Plan := (.branch false (.curve 332) (.branch false .plain (.branch true (.curve 723) (.branch false (.curve 864) (.curve 937)))))
theorem leaf15_15 : check false plan15_15 ⟨911069937664,949187772416,583511572480,630152232960⟩ base15_15 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
