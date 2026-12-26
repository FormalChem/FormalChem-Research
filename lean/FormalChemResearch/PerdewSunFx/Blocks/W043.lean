module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.M013
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.M015
public import FormalChemResearch.PerdewSunFx.Blocks.M016
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.R10
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.R10
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word10_11 : List ℕ := eval% encoded dataR10 dataM011
theorem word10_11_ok : gridOK dataR10 dataM011 word10_11 = true := by decide +kernel

@[expose] def word10_12 : List ℕ := eval% encoded dataR10 dataM012
theorem word10_12_ok : gridOK dataR10 dataM012 word10_12 = true := by decide +kernel

@[expose] def word10_13 : List ℕ := eval% encoded dataR10 dataM013
theorem word10_13_ok : gridOK dataR10 dataM013 word10_13 = true := by decide +kernel

@[expose] def word10_14 : List ℕ := eval% encoded dataR10 dataM014
theorem word10_14_ok : gridOK dataR10 dataM014 word10_14 = true := by decide +kernel

@[expose] def word10_15 : List ℕ := eval% encoded dataR10 dataM015
theorem word10_15_ok : gridOK dataR10 dataM015 word10_15 = true := by decide +kernel

@[expose] def word10_16 : List ℕ := eval% encoded dataR10 dataM016
theorem word10_16_ok : gridOK dataR10 dataM016 word10_16 = true := by decide +kernel

@[expose] def word10_17 : List ℕ := eval% encoded dataR10 dataM017
theorem word10_17_ok : gridOK dataR10 dataM017 word10_17 = true := by decide +kernel

@[expose] def word10_18 : List ℕ := eval% encoded dataR10 dataM018
theorem word10_18_ok : gridOK dataR10 dataM018 word10_18 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
