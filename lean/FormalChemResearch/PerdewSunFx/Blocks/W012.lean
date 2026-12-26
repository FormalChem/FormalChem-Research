module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.M116
public import FormalChemResearch.PerdewSunFx.Blocks.M117
public import FormalChemResearch.PerdewSunFx.Blocks.M118
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.R02
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M116
meta import FormalChemResearch.PerdewSunFx.Blocks.M117
meta import FormalChemResearch.PerdewSunFx.Blocks.M118
meta import FormalChemResearch.PerdewSunFx.Blocks.M119
meta import FormalChemResearch.PerdewSunFx.Blocks.M120
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.R02
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word2_24 : List ℕ := eval% encoded dataR02 dataM024
theorem word2_24_ok : gridOK dataR02 dataM024 word2_24 = true := by decide +kernel

@[expose] def word2_41 : List ℕ := eval% encoded dataR02 dataM116
theorem word2_41_ok : gridOK dataR02 dataM116 word2_41 = true := by decide +kernel

@[expose] def word2_42 : List ℕ := eval% encoded dataR02 dataM117
theorem word2_42_ok : gridOK dataR02 dataM117 word2_42 = true := by decide +kernel

@[expose] def word2_43 : List ℕ := eval% encoded dataR02 dataM118
theorem word2_43_ok : gridOK dataR02 dataM118 word2_43 = true := by decide +kernel

@[expose] def word2_44 : List ℕ := eval% encoded dataR02 dataM119
theorem word2_44_ok : gridOK dataR02 dataM119 word2_44 = true := by decide +kernel

@[expose] def word2_45 : List ℕ := eval% encoded dataR02 dataM120
theorem word2_45_ok : gridOK dataR02 dataM120 word2_45 = true := by decide +kernel

@[expose] def word2_46 : List ℕ := eval% encoded dataR02 dataM121
theorem word2_46_ok : gridOK dataR02 dataM121 word2_46 = true := by decide +kernel

@[expose] def word2_47 : List ℕ := eval% encoded dataR02 dataM122
theorem word2_47_ok : gridOK dataR02 dataM122 word2_47 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
