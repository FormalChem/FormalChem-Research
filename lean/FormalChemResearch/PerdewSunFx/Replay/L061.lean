module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F034

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan4_4 : Plan := (.branch true (.branch true (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 1908) (.curve 1978)) (.curve 1802)) (.curve 1303)) (.curve 1076)) (.curve 662)) (.curve 581)) (.branch true (.curve 530) (.branch false (.curve 648) (.curve 690))))
theorem leaf4_4 : check false plan4_4 ⟨283065188352,351583338496,143814295552,180388626432⟩ base4_4 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
