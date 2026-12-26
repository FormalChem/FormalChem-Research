module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F074

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan9_2 : Plan := (.branch true (.branch true (.branch false (.curve 623) (.branch true (.curve 1011) (.curve 1123))) (.curve 587)) (.branch true (.branch false (.curve 630) (.curve 677)) (.branch false (.curve 653) (.branch true (.curve 1048) (.curve 1157)))))
theorem leaf9_2 : check false plan9_2 ⟨607939198976,666256801792,71605157888,107575508992⟩ base9_2 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
