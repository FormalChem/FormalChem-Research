module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F077
public import FormalChemResearch.PerdewSunFx.Replay.F078

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan9_16 : Plan := (.curve 181)
theorem leaf9_16 : check false plan9_16 ⟨607939198976,666256801792,630152232960,678604832768⟩ base9_16 = true := by
  decide +kernel

@[expose] def plan9_17 : Plan := (.curve 182)
theorem leaf9_17 : check false plan9_17 ⟨607939198976,666256801792,678604832768,729070698496⟩ base9_17 = true := by
  decide +kernel

@[expose] def plan9_18 : Plan := (.curve 183)
theorem leaf9_18 : check false plan9_18 ⟨607939198976,666256801792,729070698496,781751156736⟩ base9_18 = true := by
  decide +kernel

@[expose] def plan9_19 : Plan := (.branch false (.curve 317) (.curve 350))
theorem leaf9_19 : check false plan9_19 ⟨607939198976,666256801792,781751156736,836914642944⟩ base9_19 = true := by
  decide +kernel

@[expose] def plan9_20 : Plan := (.curve 184)
theorem leaf9_20 : check false plan9_20 ⟨607939198976,666256801792,836914642944,894896701440⟩ base9_20 = true := by
  decide +kernel

@[expose] def plan9_21 : Plan := (.curve 185)
theorem leaf9_21 : check false plan9_21 ⟨607939198976,666256801792,894896701440,956032876544⟩ base9_21 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
