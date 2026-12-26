module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F087

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan11_1 : Plan := (.branch true (.branch true (.curve 526) (.branch true (.curve 748) (.branch false (.curve 881) (.curve 952)))) (.branch true (.branch true (.branch false (.branch true (.curve 1428) (.curve 1511)) (.curve 919)) (.curve 807)) (.curve 607)))
theorem leaf11_1 : check false plan11_1 ⟨721755832320,774167855104,35769024512,71605157888⟩ base11_1 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
