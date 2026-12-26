module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F079

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan9_22 : Plan := (.curve 186)
theorem leaf9_22 : check false plan9_22 ⟨607939198976,666256801792,956032876544,1020725821440⟩ base9_22 = true := by
  decide +kernel

@[expose] def plan9_45 : Plan := (.branch false (.branch true (.curve 504) (.curve 556)) (.branch true .plain (.branch false (.curve 636) .plain)))
theorem leaf9_45 : check true plan9_45 ⟨607939198976,666256801792,836914642944,894896701440⟩ base9_45 = true := by
  decide +kernel

@[expose] def plan9_46 : Plan := (.branch false (.curve 318) (.branch true (.branch false (.curve 615) (.curve 658)) (.curve 569)))
theorem leaf9_46 : check true plan9_46 ⟨607939198976,666256801792,894896701440,956032876544⟩ base9_46 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
