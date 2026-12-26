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
public import FormalChemResearch.PerdewSunFx.Blocks.R02
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.R02
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word2_8 : List ℕ := eval% encoded dataR02 dataM008
theorem word2_8_ok : gridOK dataR02 dataM008 word2_8 = true := by decide +kernel

@[expose] def word2_9 : List ℕ := eval% encoded dataR02 dataM009
theorem word2_9_ok : gridOK dataR02 dataM009 word2_9 = true := by decide +kernel

@[expose] def word2_10 : List ℕ := eval% encoded dataR02 dataM010
theorem word2_10_ok : gridOK dataR02 dataM010 word2_10 = true := by decide +kernel

@[expose] def word2_11 : List ℕ := eval% encoded dataR02 dataM011
theorem word2_11_ok : gridOK dataR02 dataM011 word2_11 = true := by decide +kernel

@[expose] def word2_12 : List ℕ := eval% encoded dataR02 dataM012
theorem word2_12_ok : gridOK dataR02 dataM012 word2_12 = true := by decide +kernel

@[expose] def word2_13 : List ℕ := eval% encoded dataR02 dataM013
theorem word2_13_ok : gridOK dataR02 dataM013 word2_13 = true := by decide +kernel

@[expose] def word2_14 : List ℕ := eval% encoded dataR02 dataM014
theorem word2_14_ok : gridOK dataR02 dataM014 word2_14 = true := by decide +kernel

@[expose] def word2_15 : List ℕ := eval% encoded dataR02 dataM015
theorem word2_15_ok : gridOK dataR02 dataM015 word2_15 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
