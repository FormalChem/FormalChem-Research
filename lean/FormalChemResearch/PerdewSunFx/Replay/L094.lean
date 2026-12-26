module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F056

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan6_42 : Plan := (.branch false (.branch true .plain (.branch false (.branch true .plain (.curve 1090)) .plain)) .plain)
theorem leaf6_42 : check true plan6_42 ⟨418625093632,483854909440,678604832768,729070698496⟩ base6_42 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
