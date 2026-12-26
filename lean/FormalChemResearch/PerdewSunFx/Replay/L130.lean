module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F080

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan10_1 : Plan := (.branch true (.branch true (.curve 524) (.branch true (.curve 747) (.branch false (.curve 880) (.curve 951)))) (.branch true (.branch true (.branch false (.curve 846) (.branch true (.curve 1457) (.curve 1539))) (.curve 806)) (.branch false (.curve 655) (.curve 697))))
theorem leaf10_1 : check false plan10_1 ⟨666256801792,721755832320,35769024512,71605157888⟩ base10_1 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
