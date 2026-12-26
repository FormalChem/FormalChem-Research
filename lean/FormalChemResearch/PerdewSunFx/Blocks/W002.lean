module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.M013
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.M015
public import FormalChemResearch.PerdewSunFx.Blocks.M016
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word0_12 : List ℕ := eval% encoded dataR00 dataM012
theorem word0_12_ok : gridOK dataR00 dataM012 word0_12 = true := by decide +kernel

@[expose] def word0_13 : List ℕ := eval% encoded dataR00 dataM013
theorem word0_13_ok : gridOK dataR00 dataM013 word0_13 = true := by decide +kernel

@[expose] def word0_14 : List ℕ := eval% encoded dataR00 dataM014
theorem word0_14_ok : gridOK dataR00 dataM014 word0_14 = true := by decide +kernel

@[expose] def word0_15 : List ℕ := eval% encoded dataR00 dataM015
theorem word0_15_ok : gridOK dataR00 dataM015 word0_15 = true := by decide +kernel

@[expose] def word0_16 : List ℕ := eval% encoded dataR00 dataM016
theorem word0_16_ok : gridOK dataR00 dataM016 word0_16 = true := by decide +kernel

@[expose] def word0_17 : List ℕ := eval% encoded dataR00 dataM017
theorem word0_17_ok : gridOK dataR00 dataM017 word0_17 = true := by decide +kernel

@[expose] def word0_18 : List ℕ := eval% encoded dataR00 dataM018
theorem word0_18_ok : gridOK dataR00 dataM018 word0_18 = true := by decide +kernel

@[expose] def word0_19 : List ℕ := eval% encoded dataR00 dataM019
theorem word0_19_ok : gridOK dataR00 dataM019 word0_19 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
