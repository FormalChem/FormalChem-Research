module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.M010
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.M013
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.M015
public import FormalChemResearch.PerdewSunFx.Blocks.M016
public import FormalChemResearch.PerdewSunFx.Blocks.R13
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.R13
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word13_9 : List ℕ := eval% encoded dataR13 dataM009
theorem word13_9_ok : gridOK dataR13 dataM009 word13_9 = true := by decide +kernel

@[expose] def word13_10 : List ℕ := eval% encoded dataR13 dataM010
theorem word13_10_ok : gridOK dataR13 dataM010 word13_10 = true := by decide +kernel

@[expose] def word13_11 : List ℕ := eval% encoded dataR13 dataM011
theorem word13_11_ok : gridOK dataR13 dataM011 word13_11 = true := by decide +kernel

@[expose] def word13_12 : List ℕ := eval% encoded dataR13 dataM012
theorem word13_12_ok : gridOK dataR13 dataM012 word13_12 = true := by decide +kernel

@[expose] def word13_13 : List ℕ := eval% encoded dataR13 dataM013
theorem word13_13_ok : gridOK dataR13 dataM013 word13_13 = true := by decide +kernel

@[expose] def word13_14 : List ℕ := eval% encoded dataR13 dataM014
theorem word13_14_ok : gridOK dataR13 dataM014 word13_14 = true := by decide +kernel

@[expose] def word13_15 : List ℕ := eval% encoded dataR13 dataM015
theorem word13_15_ok : gridOK dataR13 dataM015 word13_15 = true := by decide +kernel

@[expose] def word13_16 : List ℕ := eval% encoded dataR13 dataM016
theorem word13_16_ok : gridOK dataR13 dataM016 word13_16 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
