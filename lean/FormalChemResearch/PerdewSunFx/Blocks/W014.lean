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
public import FormalChemResearch.PerdewSunFx.Blocks.R03
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.R03
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word3_6 : List ℕ := eval% encoded dataR03 dataM006
theorem word3_6_ok : gridOK dataR03 dataM006 word3_6 = true := by decide +kernel

@[expose] def word3_7 : List ℕ := eval% encoded dataR03 dataM007
theorem word3_7_ok : gridOK dataR03 dataM007 word3_7 = true := by decide +kernel

@[expose] def word3_8 : List ℕ := eval% encoded dataR03 dataM008
theorem word3_8_ok : gridOK dataR03 dataM008 word3_8 = true := by decide +kernel

@[expose] def word3_9 : List ℕ := eval% encoded dataR03 dataM009
theorem word3_9_ok : gridOK dataR03 dataM009 word3_9 = true := by decide +kernel

@[expose] def word3_10 : List ℕ := eval% encoded dataR03 dataM010
theorem word3_10_ok : gridOK dataR03 dataM010 word3_10 = true := by decide +kernel

@[expose] def word3_11 : List ℕ := eval% encoded dataR03 dataM011
theorem word3_11_ok : gridOK dataR03 dataM011 word3_11 = true := by decide +kernel

@[expose] def word3_12 : List ℕ := eval% encoded dataR03 dataM012
theorem word3_12_ok : gridOK dataR03 dataM012 word3_12 = true := by decide +kernel

@[expose] def word3_13 : List ℕ := eval% encoded dataR03 dataM013
theorem word3_13_ok : gridOK dataR03 dataM013 word3_13 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
