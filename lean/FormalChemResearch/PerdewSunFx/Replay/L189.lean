module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F126

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan21_1 : Plan := (.curve 303)
theorem leaf21_1 : check false plan21_1 ⟨1077097267200,1089311080448,35769024512,71605157888⟩ base21_1 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
