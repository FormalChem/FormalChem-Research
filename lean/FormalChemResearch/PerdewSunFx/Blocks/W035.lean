module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.M010
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.M013
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.M015
public import FormalChemResearch.PerdewSunFx.Blocks.R08
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.R08
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word8_8 : List ℕ := eval% encoded dataR08 dataM008
theorem word8_8_ok : gridOK dataR08 dataM008 word8_8 = true := by decide +kernel

@[expose] def word8_9 : List ℕ := eval% encoded dataR08 dataM009
theorem word8_9_ok : gridOK dataR08 dataM009 word8_9 = true := by decide +kernel

@[expose] def word8_10 : List ℕ := eval% encoded dataR08 dataM010
theorem word8_10_ok : gridOK dataR08 dataM010 word8_10 = true := by decide +kernel

@[expose] def word8_11 : List ℕ := eval% encoded dataR08 dataM011
theorem word8_11_ok : gridOK dataR08 dataM011 word8_11 = true := by decide +kernel

@[expose] def word8_12 : List ℕ := eval% encoded dataR08 dataM012
theorem word8_12_ok : gridOK dataR08 dataM012 word8_12 = true := by decide +kernel

@[expose] def word8_13 : List ℕ := eval% encoded dataR08 dataM013
theorem word8_13_ok : gridOK dataR08 dataM013 word8_13 = true := by decide +kernel

@[expose] def word8_14 : List ℕ := eval% encoded dataR08 dataM014
theorem word8_14_ok : gridOK dataR08 dataM014 word8_14 = true := by decide +kernel

@[expose] def word8_15 : List ℕ := eval% encoded dataR08 dataM015
theorem word8_15_ok : gridOK dataR08 dataM015 word8_15 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
