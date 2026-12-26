module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R00
public import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M119
meta import FormalChemResearch.PerdewSunFx.Blocks.M120
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word0_44 : List ℕ := eval% encoded dataR00 dataM119
theorem word0_44_ok : gridOK dataR00 dataM119 word0_44 = true := by decide +kernel

@[expose] def word0_45 : List ℕ := eval% encoded dataR00 dataM120
theorem word0_45_ok : gridOK dataR00 dataM120 word0_45 = true := by decide +kernel

@[expose] def word0_46 : List ℕ := eval% encoded dataR00 dataM121
theorem word0_46_ok : gridOK dataR00 dataM121 word0_46 = true := by decide +kernel

@[expose] def word0_47 : List ℕ := eval% encoded dataR00 dataM122
theorem word0_47_ok : gridOK dataR00 dataM122 word0_47 = true := by decide +kernel

@[expose] def word0_48 : List ℕ := eval% encoded dataR00 dataM123
theorem word0_48_ok : gridOK dataR00 dataM123 word0_48 = true := by decide +kernel

@[expose] def word0_49 : List ℕ := eval% encoded dataR00 dataM124
theorem word0_49_ok : gridOK dataR00 dataM124 word0_49 = true := by decide +kernel

@[expose] def word1_0 : List ℕ := eval% encoded dataR01 dataM000
theorem word1_0_ok : gridOK dataR01 dataM000 word1_0 = true := by decide +kernel

@[expose] def word1_1 : List ℕ := eval% encoded dataR01 dataM001
theorem word1_1_ok : gridOK dataR01 dataM001 word1_1 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
