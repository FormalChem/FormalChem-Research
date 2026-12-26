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
public import FormalChemResearch.PerdewSunFx.Blocks.R12
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.R12
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word12_10 : List ℕ := eval% encoded dataR12 dataM010
theorem word12_10_ok : gridOK dataR12 dataM010 word12_10 = true := by decide +kernel

@[expose] def word12_11 : List ℕ := eval% encoded dataR12 dataM011
theorem word12_11_ok : gridOK dataR12 dataM011 word12_11 = true := by decide +kernel

@[expose] def word12_12 : List ℕ := eval% encoded dataR12 dataM012
theorem word12_12_ok : gridOK dataR12 dataM012 word12_12 = true := by decide +kernel

@[expose] def word12_13 : List ℕ := eval% encoded dataR12 dataM013
theorem word12_13_ok : gridOK dataR12 dataM013 word12_13 = true := by decide +kernel

@[expose] def word12_14 : List ℕ := eval% encoded dataR12 dataM014
theorem word12_14_ok : gridOK dataR12 dataM014 word12_14 = true := by decide +kernel

@[expose] def word12_15 : List ℕ := eval% encoded dataR12 dataM015
theorem word12_15_ok : gridOK dataR12 dataM015 word12_15 = true := by decide +kernel

@[expose] def word12_16 : List ℕ := eval% encoded dataR12 dataM016
theorem word12_16_ok : gridOK dataR12 dataM016 word12_16 = true := by decide +kernel

@[expose] def word12_17 : List ℕ := eval% encoded dataR12 dataM017
theorem word12_17_ok : gridOK dataR12 dataM017 word12_17 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
