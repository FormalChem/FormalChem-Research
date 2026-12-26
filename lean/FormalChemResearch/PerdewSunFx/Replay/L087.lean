module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F050

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan6_2 : Plan := (.branch true (.branch true (.curve 519) (.branch true (.branch false (.curve 852) (.curve 925)) (.curve 813))) (.branch true (.curve 532) (.branch false (.curve 650) (.curve 691))))
theorem leaf6_2 : check false plan6_2 ⟨418625093632,483854909440,71605157888,107575508992⟩ base6_2 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
