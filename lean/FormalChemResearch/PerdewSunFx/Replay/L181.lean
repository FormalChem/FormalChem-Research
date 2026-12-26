module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F122

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan18_1 : Plan := (.branch true (.curve 404) (.branch false (.curve 469) (.branch true (.branch false (.curve 837) (.branch true (.curve 1454) (.pay 131009617891))) (.pay 86551767641))))
theorem leaf18_1 : check false plan18_1 ⟨1013343846400,1039046541312,35769024512,71605157888⟩ base18_1 = true := by
  decide +kernel

@[expose] def plan18_2 : Plan := (.branch true (.curve 405) (.curve 444))
theorem leaf18_2 : check false plan18_2 ⟨1013343846400,1039046541312,71605157888,107575508992⟩ base18_2 = true := by
  decide +kernel

@[expose] def plan18_3 : Plan := (.curve 293)
theorem leaf18_3 : check false plan18_3 ⟨1013343846400,1039046541312,107575508992,143814295552⟩ base18_3 = true := by
  decide +kernel

@[expose] def plan18_4 : Plan := (.curve 294)
theorem leaf18_4 : check false plan18_4 ⟨1013343846400,1039046541312,143814295552,180388626432⟩ base18_4 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
