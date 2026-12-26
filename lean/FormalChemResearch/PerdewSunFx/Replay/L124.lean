module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F074
public import FormalChemResearch.PerdewSunFx.Replay.F075

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan9_4 : Plan := (.curve 170)
theorem leaf9_4 : check false plan9_4 ⟨607939198976,666256801792,143814295552,180388626432⟩ base9_4 = true := by
  decide +kernel

@[expose] def plan9_5 : Plan := (.curve 171)
theorem leaf9_5 : check false plan9_5 ⟨607939198976,666256801792,180388626432,217298501632⟩ base9_5 = true := by
  decide +kernel

@[expose] def plan9_6 : Plan := (.curve 172)
theorem leaf9_6 : check false plan9_6 ⟨607939198976,666256801792,217298501632,254745247744⟩ base9_6 = true := by
  decide +kernel

@[expose] def plan9_7 : Plan := (.curve 173)
theorem leaf9_7 : check false plan9_7 ⟨607939198976,666256801792,254745247744,292728864768⟩ base9_7 = true := by
  decide +kernel

@[expose] def plan9_8 : Plan := (.curve 174)
theorem leaf9_8 : check false plan9_8 ⟨607939198976,666256801792,292728864768,331383570432⟩ base9_8 = true := by
  decide +kernel

@[expose] def plan9_9 : Plan := (.curve 175)
theorem leaf9_9 : check false plan9_9 ⟨607939198976,666256801792,331383570432,370776473600⟩ base9_9 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
