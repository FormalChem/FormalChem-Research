module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R08
public import FormalChemResearch.PerdewSunFx.Blocks.R09
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M119
meta import FormalChemResearch.PerdewSunFx.Blocks.M120
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R08
meta import FormalChemResearch.PerdewSunFx.Blocks.R09
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word8_24 : List ℕ := eval% encoded dataR08 dataM024
theorem word8_24_ok : gridOK dataR08 dataM024 word8_24 = true := by decide +kernel

@[expose] def word8_44 : List ℕ := eval% encoded dataR08 dataM119
theorem word8_44_ok : gridOK dataR08 dataM119 word8_44 = true := by decide +kernel

@[expose] def word8_45 : List ℕ := eval% encoded dataR08 dataM120
theorem word8_45_ok : gridOK dataR08 dataM120 word8_45 = true := by decide +kernel

@[expose] def word8_46 : List ℕ := eval% encoded dataR08 dataM121
theorem word8_46_ok : gridOK dataR08 dataM121 word8_46 = true := by decide +kernel

@[expose] def word8_47 : List ℕ := eval% encoded dataR08 dataM122
theorem word8_47_ok : gridOK dataR08 dataM122 word8_47 = true := by decide +kernel

@[expose] def word8_48 : List ℕ := eval% encoded dataR08 dataM123
theorem word8_48_ok : gridOK dataR08 dataM123 word8_48 = true := by decide +kernel

@[expose] def word8_49 : List ℕ := eval% encoded dataR08 dataM124
theorem word8_49_ok : gridOK dataR08 dataM124 word8_49 = true := by decide +kernel

@[expose] def word9_0 : List ℕ := eval% encoded dataR09 dataM000
theorem word9_0_ok : gridOK dataR09 dataM000 word9_0 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
