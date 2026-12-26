module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F118

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan16_15 : Plan := (.branch false (.branch false (.curve 453) .plain) .plain)
theorem leaf16_15 : check false plan16_15 ⟨949187772416,983346184192,583511572480,630152232960⟩ base16_15 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
