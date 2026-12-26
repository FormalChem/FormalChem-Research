module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M010
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.M013
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.M015
public import FormalChemResearch.PerdewSunFx.Blocks.M016
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.R14
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.R14
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word14_10 : List ℕ := eval% encoded dataR14 dataM010
theorem word14_10_ok : gridOK dataR14 dataM010 word14_10 = true := by decide +kernel

@[expose] def word14_11 : List ℕ := eval% encoded dataR14 dataM011
theorem word14_11_ok : gridOK dataR14 dataM011 word14_11 = true := by decide +kernel

@[expose] def word14_12 : List ℕ := eval% encoded dataR14 dataM012
theorem word14_12_ok : gridOK dataR14 dataM012 word14_12 = true := by decide +kernel

@[expose] def word14_13 : List ℕ := eval% encoded dataR14 dataM013
theorem word14_13_ok : gridOK dataR14 dataM013 word14_13 = true := by decide +kernel

@[expose] def word14_14 : List ℕ := eval% encoded dataR14 dataM014
theorem word14_14_ok : gridOK dataR14 dataM014 word14_14 = true := by decide +kernel

@[expose] def word14_15 : List ℕ := eval% encoded dataR14 dataM015
theorem word14_15_ok : gridOK dataR14 dataM015 word14_15 = true := by decide +kernel

@[expose] def word14_16 : List ℕ := eval% encoded dataR14 dataM016
theorem word14_16_ok : gridOK dataR14 dataM016 word14_16 = true := by decide +kernel

@[expose] def word14_17 : List ℕ := eval% encoded dataR14 dataM017
theorem word14_17_ok : gridOK dataR14 dataM017 word14_17 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
