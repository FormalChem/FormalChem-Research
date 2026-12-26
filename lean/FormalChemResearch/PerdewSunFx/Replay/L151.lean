module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F099

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan12_21 : Plan := (.curve 240)
theorem leaf12_21 : check false plan12_21 ⟨774167855104,823358652416,894896701440,956032876544⟩ base12_21 = true := by
  decide +kernel

@[expose] def plan12_22 : Plan := (.branch false (.pay 125383706) (.branch false (.curve 456) (.curve 475)))
theorem leaf12_22 : check false plan12_22 ⟨774167855104,823358652416,956032876544,1020725821440⟩ base12_22 = true := by
  decide +kernel

@[expose] def plan12_23 : Plan := (.branch false (.branch false (.curve 449) (.curve 470)) (.curve 359))
theorem leaf12_23 : check false plan12_23 ⟨774167855104,823358652416,1020725821440,1089445298176⟩ base12_23 = true := by
  decide +kernel

@[expose] def plan12_24 : Plan := (.curve 241)
theorem leaf12_24 : check false plan12_24 ⟨774167855104,823358652416,1089445298176,1099511627776⟩ base12_24 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
