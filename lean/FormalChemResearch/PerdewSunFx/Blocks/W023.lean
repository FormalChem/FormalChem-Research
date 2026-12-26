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
public import FormalChemResearch.PerdewSunFx.Blocks.R05
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.R05
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word5_10 : List ℕ := eval% encoded dataR05 dataM010
theorem word5_10_ok : gridOK dataR05 dataM010 word5_10 = true := by decide +kernel

@[expose] def word5_11 : List ℕ := eval% encoded dataR05 dataM011
theorem word5_11_ok : gridOK dataR05 dataM011 word5_11 = true := by decide +kernel

@[expose] def word5_12 : List ℕ := eval% encoded dataR05 dataM012
theorem word5_12_ok : gridOK dataR05 dataM012 word5_12 = true := by decide +kernel

@[expose] def word5_13 : List ℕ := eval% encoded dataR05 dataM013
theorem word5_13_ok : gridOK dataR05 dataM013 word5_13 = true := by decide +kernel

@[expose] def word5_14 : List ℕ := eval% encoded dataR05 dataM014
theorem word5_14_ok : gridOK dataR05 dataM014 word5_14 = true := by decide +kernel

@[expose] def word5_15 : List ℕ := eval% encoded dataR05 dataM015
theorem word5_15_ok : gridOK dataR05 dataM015 word5_15 = true := by decide +kernel

@[expose] def word5_16 : List ℕ := eval% encoded dataR05 dataM016
theorem word5_16_ok : gridOK dataR05 dataM016 word5_16 = true := by decide +kernel

@[expose] def word5_17 : List ℕ := eval% encoded dataR05 dataM017
theorem word5_17_ok : gridOK dataR05 dataM017 word5_17 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
