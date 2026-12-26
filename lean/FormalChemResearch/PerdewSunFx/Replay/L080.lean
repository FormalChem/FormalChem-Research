module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F046
public import FormalChemResearch.PerdewSunFx.Replay.F047

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan5_17 : Plan := (.curve 97)
theorem leaf5_17 : check false plan5_17 ⟨351583338496,418625093632,678604832768,729070698496⟩ base5_17 = true := by
  decide +kernel

@[expose] def plan5_18 : Plan := (.curve 98)
theorem leaf5_18 : check false plan5_18 ⟨351583338496,418625093632,729070698496,781751156736⟩ base5_18 = true := by
  decide +kernel

@[expose] def plan5_19 : Plan := (.curve 99)
theorem leaf5_19 : check false plan5_19 ⟨351583338496,418625093632,781751156736,836914642944⟩ base5_19 = true := by
  decide +kernel

@[expose] def plan5_20 : Plan := (.curve 100)
theorem leaf5_20 : check false plan5_20 ⟨351583338496,418625093632,836914642944,894896701440⟩ base5_20 = true := by
  decide +kernel

@[expose] def plan5_21 : Plan := (.curve 101)
theorem leaf5_21 : check false plan5_21 ⟨351583338496,418625093632,894896701440,956032876544⟩ base5_21 = true := by
  decide +kernel

@[expose] def plan5_22 : Plan := (.curve 102)
theorem leaf5_22 : check false plan5_22 ⟨351583338496,418625093632,956032876544,1020725821440⟩ base5_22 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
