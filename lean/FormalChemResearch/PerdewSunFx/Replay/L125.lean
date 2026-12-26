module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F076
public import FormalChemResearch.PerdewSunFx.Replay.F077

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan9_10 : Plan := (.curve 176)
theorem leaf9_10 : check false plan9_10 ⟨607939198976,666256801792,370776473600,411041792000⟩ base9_10 = true := by
  decide +kernel

@[expose] def plan9_11 : Plan := (.branch false (.curve 316) (.curve 349))
theorem leaf9_11 : check false plan9_11 ⟨607939198976,666256801792,411041792000,452313743360⟩ base9_11 = true := by
  decide +kernel

@[expose] def plan9_12 : Plan := (.curve 177)
theorem leaf9_12 : check false plan9_12 ⟨607939198976,666256801792,452313743360,494726545408⟩ base9_12 = true := by
  decide +kernel

@[expose] def plan9_13 : Plan := (.curve 178)
theorem leaf9_13 : check false plan9_13 ⟨607939198976,666256801792,494726545408,538414415872⟩ base9_13 = true := by
  decide +kernel

@[expose] def plan9_14 : Plan := (.curve 179)
theorem leaf9_14 : check false plan9_14 ⟨607939198976,666256801792,538414415872,583511572480⟩ base9_14 = true := by
  decide +kernel

@[expose] def plan9_15 : Plan := (.curve 180)
theorem leaf9_15 : check false plan9_15 ⟨607939198976,666256801792,583511572480,630152232960⟩ base9_15 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
