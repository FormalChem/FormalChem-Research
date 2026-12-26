module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F036
public import FormalChemResearch.PerdewSunFx.Replay.F037

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan4_12 : Plan := (.curve 72)
theorem leaf4_12 : check false plan4_12 ⟨283065188352,351583338496,452313743360,494726545408⟩ base4_12 = true := by
  decide +kernel

@[expose] def plan4_13 : Plan := (.curve 73)
theorem leaf4_13 : check false plan4_13 ⟨283065188352,351583338496,494726545408,538414415872⟩ base4_13 = true := by
  decide +kernel

@[expose] def plan4_14 : Plan := (.curve 74)
theorem leaf4_14 : check false plan4_14 ⟨283065188352,351583338496,538414415872,583511572480⟩ base4_14 = true := by
  decide +kernel

@[expose] def plan4_15 : Plan := (.curve 75)
theorem leaf4_15 : check false plan4_15 ⟨283065188352,351583338496,583511572480,630152232960⟩ base4_15 = true := by
  decide +kernel

@[expose] def plan4_16 : Plan := (.curve 76)
theorem leaf4_16 : check false plan4_16 ⟨283065188352,351583338496,630152232960,678604832768⟩ base4_16 = true := by
  decide +kernel

@[expose] def plan4_17 : Plan := (.curve 77)
theorem leaf4_17 : check false plan4_17 ⟨283065188352,351583338496,678604832768,729070698496⟩ base4_17 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
