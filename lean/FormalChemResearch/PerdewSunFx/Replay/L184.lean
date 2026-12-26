module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F124
public import FormalChemResearch.PerdewSunFx.Replay.F125

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan19_1 : Plan := (.branch true (.branch false (.branch true (.curve 710) (.branch false (.curve 859) (.branch true (.curve 1465) (.pay 343937843836)))) (.curve 487)) (.curve 445))
theorem leaf19_1 : check false plan19_1 ⟨1039046541312,1060320051200,35769024512,71605157888⟩ base19_1 = true := by
  decide +kernel

@[expose] def plan19_2 : Plan := (.curve 295)
theorem leaf19_2 : check false plan19_2 ⟨1039046541312,1060320051200,71605157888,107575508992⟩ base19_2 = true := by
  decide +kernel

@[expose] def plan19_3 : Plan := (.curve 296)
theorem leaf19_3 : check false plan19_3 ⟨1039046541312,1060320051200,107575508992,143814295552⟩ base19_3 = true := by
  decide +kernel

@[expose] def plan19_4 : Plan := (.curve 297)
theorem leaf19_4 : check false plan19_4 ⟨1039046541312,1060320051200,143814295552,180388626432⟩ base19_4 = true := by
  decide +kernel

@[expose] def plan19_5 : Plan := (.curve 298)
theorem leaf19_5 : check false plan19_5 ⟨1039046541312,1060320051200,180388626432,217298501632⟩ base19_5 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
