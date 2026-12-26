module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.M013
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.M015
public import FormalChemResearch.PerdewSunFx.Blocks.R16
public import FormalChemResearch.PerdewSunFx.Blocks.R17
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.R16
meta import FormalChemResearch.PerdewSunFx.Blocks.R17
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word16_11 : List ℕ := eval% encoded dataR16 dataM011
theorem word16_11_ok : gridOK dataR16 dataM011 word16_11 = true := by decide +kernel

@[expose] def word16_12 : List ℕ := eval% encoded dataR16 dataM012
theorem word16_12_ok : gridOK dataR16 dataM012 word16_12 = true := by decide +kernel

@[expose] def word16_13 : List ℕ := eval% encoded dataR16 dataM013
theorem word16_13_ok : gridOK dataR16 dataM013 word16_13 = true := by decide +kernel

@[expose] def word16_14 : List ℕ := eval% encoded dataR16 dataM014
theorem word16_14_ok : gridOK dataR16 dataM014 word16_14 = true := by decide +kernel

@[expose] def word16_15 : List ℕ := eval% encoded dataR16 dataM015
theorem word16_15_ok : gridOK dataR16 dataM015 word16_15 = true := by decide +kernel

@[expose] def word17_0 : List ℕ := eval% encoded dataR17 dataM000
theorem word17_0_ok : gridOK dataR17 dataM000 word17_0 = true := by decide +kernel

@[expose] def word17_1 : List ℕ := eval% encoded dataR17 dataM001
theorem word17_1_ok : gridOK dataR17 dataM001 word17_1 = true := by decide +kernel

@[expose] def word17_2 : List ℕ := eval% encoded dataR17 dataM002
theorem word17_2_ok : gridOK dataR17 dataM002 word17_2 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
