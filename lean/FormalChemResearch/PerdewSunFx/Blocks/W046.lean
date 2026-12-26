module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.M010
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.M013
public import FormalChemResearch.PerdewSunFx.Blocks.R11
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.R11
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word11_6 : List ℕ := eval% encoded dataR11 dataM006
theorem word11_6_ok : gridOK dataR11 dataM006 word11_6 = true := by decide +kernel

@[expose] def word11_7 : List ℕ := eval% encoded dataR11 dataM007
theorem word11_7_ok : gridOK dataR11 dataM007 word11_7 = true := by decide +kernel

@[expose] def word11_8 : List ℕ := eval% encoded dataR11 dataM008
theorem word11_8_ok : gridOK dataR11 dataM008 word11_8 = true := by decide +kernel

@[expose] def word11_9 : List ℕ := eval% encoded dataR11 dataM009
theorem word11_9_ok : gridOK dataR11 dataM009 word11_9 = true := by decide +kernel

@[expose] def word11_10 : List ℕ := eval% encoded dataR11 dataM010
theorem word11_10_ok : gridOK dataR11 dataM010 word11_10 = true := by decide +kernel

@[expose] def word11_11 : List ℕ := eval% encoded dataR11 dataM011
theorem word11_11_ok : gridOK dataR11 dataM011 word11_11 = true := by decide +kernel

@[expose] def word11_12 : List ℕ := eval% encoded dataR11 dataM012
theorem word11_12_ok : gridOK dataR11 dataM012 word11_12 = true := by decide +kernel

@[expose] def word11_13 : List ℕ := eval% encoded dataR11 dataM013
theorem word11_13_ok : gridOK dataR11 dataM013 word11_13 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
