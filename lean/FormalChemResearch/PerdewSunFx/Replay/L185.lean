module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F125

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan19_6 : Plan := (.curve 299)
theorem leaf19_6 : check false plan19_6 ⟨1039046541312,1060320051200,217298501632,254745247744⟩ base19_6 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
