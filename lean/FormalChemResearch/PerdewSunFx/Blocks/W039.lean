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
public import FormalChemResearch.PerdewSunFx.Blocks.R09
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.R09
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word9_9 : List ℕ := eval% encoded dataR09 dataM009
theorem word9_9_ok : gridOK dataR09 dataM009 word9_9 = true := by decide +kernel

@[expose] def word9_10 : List ℕ := eval% encoded dataR09 dataM010
theorem word9_10_ok : gridOK dataR09 dataM010 word9_10 = true := by decide +kernel

@[expose] def word9_11 : List ℕ := eval% encoded dataR09 dataM011
theorem word9_11_ok : gridOK dataR09 dataM011 word9_11 = true := by decide +kernel

@[expose] def word9_12 : List ℕ := eval% encoded dataR09 dataM012
theorem word9_12_ok : gridOK dataR09 dataM012 word9_12 = true := by decide +kernel

@[expose] def word9_13 : List ℕ := eval% encoded dataR09 dataM013
theorem word9_13_ok : gridOK dataR09 dataM013 word9_13 = true := by decide +kernel

@[expose] def word9_14 : List ℕ := eval% encoded dataR09 dataM014
theorem word9_14_ok : gridOK dataR09 dataM014 word9_14 = true := by decide +kernel

@[expose] def word9_15 : List ℕ := eval% encoded dataR09 dataM015
theorem word9_15_ok : gridOK dataR09 dataM015 word9_15 = true := by decide +kernel

@[expose] def word9_16 : List ℕ := eval% encoded dataR09 dataM016
theorem word9_16_ok : gridOK dataR09 dataM016 word9_16 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
