module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F001

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan0_6 : Plan := (.branch true (.branch true (.curve 515) (.curve 571)) (.branch true (.branch false (.branch true (.curve 971) (.curve 1083)) (.curve 671)) (.branch false (.curve 646) (.branch true (.branch false (.curve 1220) (.curve 1340)) (.branch false (.curve 1278) (.curve 1392))))))
theorem leaf0_6 : check false plan0_6 ⟨0,71538049024,217298501632,254745247744⟩ base0_6 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
