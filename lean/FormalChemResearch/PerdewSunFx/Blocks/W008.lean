module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M117
public import FormalChemResearch.PerdewSunFx.Blocks.M118
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M117
meta import FormalChemResearch.PerdewSunFx.Blocks.M118
meta import FormalChemResearch.PerdewSunFx.Blocks.M119
meta import FormalChemResearch.PerdewSunFx.Blocks.M120
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word1_42 : List ℕ := eval% encoded dataR01 dataM117
theorem word1_42_ok : gridOK dataR01 dataM117 word1_42 = true := by decide +kernel

@[expose] def word1_43 : List ℕ := eval% encoded dataR01 dataM118
theorem word1_43_ok : gridOK dataR01 dataM118 word1_43 = true := by decide +kernel

@[expose] def word1_44 : List ℕ := eval% encoded dataR01 dataM119
theorem word1_44_ok : gridOK dataR01 dataM119 word1_44 = true := by decide +kernel

@[expose] def word1_45 : List ℕ := eval% encoded dataR01 dataM120
theorem word1_45_ok : gridOK dataR01 dataM120 word1_45 = true := by decide +kernel

@[expose] def word1_46 : List ℕ := eval% encoded dataR01 dataM121
theorem word1_46_ok : gridOK dataR01 dataM121 word1_46 = true := by decide +kernel

@[expose] def word1_47 : List ℕ := eval% encoded dataR01 dataM122
theorem word1_47_ok : gridOK dataR01 dataM122 word1_47 = true := by decide +kernel

@[expose] def word1_48 : List ℕ := eval% encoded dataR01 dataM123
theorem word1_48_ok : gridOK dataR01 dataM123 word1_48 = true := by decide +kernel

@[expose] def word1_49 : List ℕ := eval% encoded dataR01 dataM124
theorem word1_49_ok : gridOK dataR01 dataM124 word1_49 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
