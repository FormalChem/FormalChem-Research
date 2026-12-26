module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F005
public import FormalChemResearch.PerdewSunFx.Replay.F006

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan0_22 : Plan := (.curve 9)
theorem leaf0_22 : check false plan0_22 ⟨0,71538049024,956032876544,1020725821440⟩ base0_22 = true := by
  decide +kernel

@[expose] def plan0_23 : Plan := (.curve 10)
theorem leaf0_23 : check false plan0_23 ⟨0,71538049024,1020725821440,1089445298176⟩ base0_23 = true := by
  decide +kernel

@[expose] def plan0_41 : Plan := (.branch true (.branch false (.branch true .plain (.branch false (.branch true (.curve 1436) .plain) .plain)) (.branch true .plain .plain)) (.curve 409))
theorem leaf0_41 : check true plan0_41 ⟨0,71538049024,630152232960,678604832768⟩ base0_41 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
