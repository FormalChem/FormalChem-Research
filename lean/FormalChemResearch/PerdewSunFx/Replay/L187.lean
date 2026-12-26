module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F125
public import FormalChemResearch.PerdewSunFx.Replay.F126

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan20_1 : Plan := (.curve 300)
theorem leaf20_1 : check false plan20_1 ⟨1060320051200,1077097267200,35769024512,71605157888⟩ base20_1 = true := by
  decide +kernel

@[expose] def plan20_3 : Plan := (.curve 301)
theorem leaf20_3 : check false plan20_3 ⟨1060320051200,1077097267200,107575508992,143814295552⟩ base20_3 = true := by
  decide +kernel

@[expose] def plan20_4 : Plan := (.curve 302)
theorem leaf20_4 : check false plan20_4 ⟨1060320051200,1077097267200,143814295552,180388626432⟩ base20_4 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
