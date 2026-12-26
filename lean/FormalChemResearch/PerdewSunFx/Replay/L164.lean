module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F110

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan14_20 : Plan := (.branch false (.curve 330) .plain)
theorem leaf14_20 : check false plan14_20 ⟨869059788800,911069937664,836914642944,894896701440⟩ base14_20 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
