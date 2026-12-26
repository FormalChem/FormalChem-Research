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
public import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word1_10 : List ℕ := eval% encoded dataR01 dataM010
theorem word1_10_ok : gridOK dataR01 dataM010 word1_10 = true := by decide +kernel

@[expose] def word1_11 : List ℕ := eval% encoded dataR01 dataM011
theorem word1_11_ok : gridOK dataR01 dataM011 word1_11 = true := by decide +kernel

@[expose] def word1_12 : List ℕ := eval% encoded dataR01 dataM012
theorem word1_12_ok : gridOK dataR01 dataM012 word1_12 = true := by decide +kernel

@[expose] def word1_13 : List ℕ := eval% encoded dataR01 dataM013
theorem word1_13_ok : gridOK dataR01 dataM013 word1_13 = true := by decide +kernel

@[expose] def word1_14 : List ℕ := eval% encoded dataR01 dataM014
theorem word1_14_ok : gridOK dataR01 dataM014 word1_14 = true := by decide +kernel

@[expose] def word1_15 : List ℕ := eval% encoded dataR01 dataM015
theorem word1_15_ok : gridOK dataR01 dataM015 word1_15 = true := by decide +kernel

@[expose] def word1_16 : List ℕ := eval% encoded dataR01 dataM016
theorem word1_16_ok : gridOK dataR01 dataM016 word1_16 = true := by decide +kernel

@[expose] def word1_17 : List ℕ := eval% encoded dataR01 dataM017
theorem word1_17_ok : gridOK dataR01 dataM017 word1_17 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
