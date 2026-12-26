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
public import FormalChemResearch.PerdewSunFx.Blocks.R06
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.R06
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word6_9 : List ℕ := eval% encoded dataR06 dataM009
theorem word6_9_ok : gridOK dataR06 dataM009 word6_9 = true := by decide +kernel

@[expose] def word6_10 : List ℕ := eval% encoded dataR06 dataM010
theorem word6_10_ok : gridOK dataR06 dataM010 word6_10 = true := by decide +kernel

@[expose] def word6_11 : List ℕ := eval% encoded dataR06 dataM011
theorem word6_11_ok : gridOK dataR06 dataM011 word6_11 = true := by decide +kernel

@[expose] def word6_12 : List ℕ := eval% encoded dataR06 dataM012
theorem word6_12_ok : gridOK dataR06 dataM012 word6_12 = true := by decide +kernel

@[expose] def word6_13 : List ℕ := eval% encoded dataR06 dataM013
theorem word6_13_ok : gridOK dataR06 dataM013 word6_13 = true := by decide +kernel

@[expose] def word6_14 : List ℕ := eval% encoded dataR06 dataM014
theorem word6_14_ok : gridOK dataR06 dataM014 word6_14 = true := by decide +kernel

@[expose] def word6_15 : List ℕ := eval% encoded dataR06 dataM015
theorem word6_15_ok : gridOK dataR06 dataM015 word6_15 = true := by decide +kernel

@[expose] def word6_16 : List ℕ := eval% encoded dataR06 dataM016
theorem word6_16_ok : gridOK dataR06 dataM016 word6_16 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
