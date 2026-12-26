module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F090
public import FormalChemResearch.PerdewSunFx.Replay.F091
public import FormalChemResearch.PerdewSunFx.Replay.F092

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan11_14 : Plan := (.curve 216)
theorem leaf11_14 : check false plan11_14 ⟨721755832320,774167855104,538414415872,583511572480⟩ base11_14 = true := by
  decide +kernel

@[expose] def plan11_15 : Plan := (.curve 217)
theorem leaf11_15 : check false plan11_15 ⟨721755832320,774167855104,583511572480,630152232960⟩ base11_15 = true := by
  decide +kernel

@[expose] def plan11_16 : Plan := (.curve 218)
theorem leaf11_16 : check false plan11_16 ⟨721755832320,774167855104,630152232960,678604832768⟩ base11_16 = true := by
  decide +kernel

@[expose] def plan11_17 : Plan := (.curve 219)
theorem leaf11_17 : check false plan11_17 ⟨721755832320,774167855104,678604832768,729070698496⟩ base11_17 = true := by
  decide +kernel

@[expose] def plan11_18 : Plan := (.curve 220)
theorem leaf11_18 : check false plan11_18 ⟨721755832320,774167855104,729070698496,781751156736⟩ base11_18 = true := by
  decide +kernel

@[expose] def plan11_19 : Plan := (.curve 221)
theorem leaf11_19 : check false plan11_19 ⟨721755832320,774167855104,781751156736,836914642944⟩ base11_19 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
