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
public import FormalChemResearch.PerdewSunFx.Blocks.R07
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.R07
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word7_8 : List ℕ := eval% encoded dataR07 dataM008
theorem word7_8_ok : gridOK dataR07 dataM008 word7_8 = true := by decide +kernel

@[expose] def word7_9 : List ℕ := eval% encoded dataR07 dataM009
theorem word7_9_ok : gridOK dataR07 dataM009 word7_9 = true := by decide +kernel

@[expose] def word7_10 : List ℕ := eval% encoded dataR07 dataM010
theorem word7_10_ok : gridOK dataR07 dataM010 word7_10 = true := by decide +kernel

@[expose] def word7_11 : List ℕ := eval% encoded dataR07 dataM011
theorem word7_11_ok : gridOK dataR07 dataM011 word7_11 = true := by decide +kernel

@[expose] def word7_12 : List ℕ := eval% encoded dataR07 dataM012
theorem word7_12_ok : gridOK dataR07 dataM012 word7_12 = true := by decide +kernel

@[expose] def word7_13 : List ℕ := eval% encoded dataR07 dataM013
theorem word7_13_ok : gridOK dataR07 dataM013 word7_13 = true := by decide +kernel

@[expose] def word7_14 : List ℕ := eval% encoded dataR07 dataM014
theorem word7_14_ok : gridOK dataR07 dataM014 word7_14 = true := by decide +kernel

@[expose] def word7_15 : List ℕ := eval% encoded dataR07 dataM015
theorem word7_15_ok : gridOK dataR07 dataM015 word7_15 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
