module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F044
public import FormalChemResearch.PerdewSunFx.Replay.F045

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan5_11 : Plan := (.branch true (.curve 392) (.curve 430))
theorem leaf5_11 : check false plan5_11 ⟨351583338496,418625093632,411041792000,452313743360⟩ base5_11 = true := by
  decide +kernel

@[expose] def plan5_12 : Plan := (.curve 93)
theorem leaf5_12 : check false plan5_12 ⟨351583338496,418625093632,452313743360,494726545408⟩ base5_12 = true := by
  decide +kernel

@[expose] def plan5_13 : Plan := (.curve 94)
theorem leaf5_13 : check false plan5_13 ⟨351583338496,418625093632,494726545408,538414415872⟩ base5_13 = true := by
  decide +kernel

@[expose] def plan5_14 : Plan := (.curve 95)
theorem leaf5_14 : check false plan5_14 ⟨351583338496,418625093632,538414415872,583511572480⟩ base5_14 = true := by
  decide +kernel

@[expose] def plan5_15 : Plan := (.curve 96)
theorem leaf5_15 : check false plan5_15 ⟨351583338496,418625093632,583511572480,630152232960⟩ base5_15 = true := by
  decide +kernel

@[expose] def plan5_16 : Plan := (.branch false (.curve 307) (.curve 342))
theorem leaf5_16 : check false plan5_16 ⟨351583338496,418625093632,630152232960,678604832768⟩ base5_16 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
