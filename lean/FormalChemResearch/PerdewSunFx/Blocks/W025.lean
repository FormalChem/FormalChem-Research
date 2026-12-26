module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M118
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R05
public import FormalChemResearch.PerdewSunFx.Blocks.R06
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M118
meta import FormalChemResearch.PerdewSunFx.Blocks.M119
meta import FormalChemResearch.PerdewSunFx.Blocks.M120
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R05
meta import FormalChemResearch.PerdewSunFx.Blocks.R06
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word5_43 : List ℕ := eval% encoded dataR05 dataM118
theorem word5_43_ok : gridOK dataR05 dataM118 word5_43 = true := by decide +kernel

@[expose] def word5_44 : List ℕ := eval% encoded dataR05 dataM119
theorem word5_44_ok : gridOK dataR05 dataM119 word5_44 = true := by decide +kernel

@[expose] def word5_45 : List ℕ := eval% encoded dataR05 dataM120
theorem word5_45_ok : gridOK dataR05 dataM120 word5_45 = true := by decide +kernel

@[expose] def word5_46 : List ℕ := eval% encoded dataR05 dataM121
theorem word5_46_ok : gridOK dataR05 dataM121 word5_46 = true := by decide +kernel

@[expose] def word5_47 : List ℕ := eval% encoded dataR05 dataM122
theorem word5_47_ok : gridOK dataR05 dataM122 word5_47 = true := by decide +kernel

@[expose] def word5_48 : List ℕ := eval% encoded dataR05 dataM123
theorem word5_48_ok : gridOK dataR05 dataM123 word5_48 = true := by decide +kernel

@[expose] def word5_49 : List ℕ := eval% encoded dataR05 dataM124
theorem word5_49_ok : gridOK dataR05 dataM124 word5_49 = true := by decide +kernel

@[expose] def word6_0 : List ℕ := eval% encoded dataR06 dataM000
theorem word6_0_ok : gridOK dataR06 dataM000 word6_0 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
