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
public import FormalChemResearch.PerdewSunFx.Blocks.R04
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.R04
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word4_12 : List ℕ := eval% encoded dataR04 dataM012
theorem word4_12_ok : gridOK dataR04 dataM012 word4_12 = true := by decide +kernel

@[expose] def word4_13 : List ℕ := eval% encoded dataR04 dataM013
theorem word4_13_ok : gridOK dataR04 dataM013 word4_13 = true := by decide +kernel

@[expose] def word4_14 : List ℕ := eval% encoded dataR04 dataM014
theorem word4_14_ok : gridOK dataR04 dataM014 word4_14 = true := by decide +kernel

@[expose] def word4_15 : List ℕ := eval% encoded dataR04 dataM015
theorem word4_15_ok : gridOK dataR04 dataM015 word4_15 = true := by decide +kernel

@[expose] def word4_16 : List ℕ := eval% encoded dataR04 dataM016
theorem word4_16_ok : gridOK dataR04 dataM016 word4_16 = true := by decide +kernel

@[expose] def word4_17 : List ℕ := eval% encoded dataR04 dataM017
theorem word4_17_ok : gridOK dataR04 dataM017 word4_17 = true := by decide +kernel

@[expose] def word4_18 : List ℕ := eval% encoded dataR04 dataM018
theorem word4_18_ok : gridOK dataR04 dataM018 word4_18 = true := by decide +kernel

@[expose] def word4_19 : List ℕ := eval% encoded dataR04 dataM019
theorem word4_19_ok : gridOK dataR04 dataM019 word4_19 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
