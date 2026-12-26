module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F039

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan4_24 : Plan := (.curve 84)
theorem leaf4_24 : check false plan4_24 ⟨283065188352,351583338496,1089445298176,1099511627776⟩ base4_24 = true := by
  decide +kernel

@[expose] def plan4_41 : Plan := (.branch false (.branch true .plain (.curve 551)) .plain)
theorem leaf4_41 : check true plan4_41 ⟨283065188352,351583338496,630152232960,678604832768⟩ base4_41 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
