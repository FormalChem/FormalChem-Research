module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.M010
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.R15
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.R15
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word15_5 : List ℕ := eval% encoded dataR15 dataM005
theorem word15_5_ok : gridOK dataR15 dataM005 word15_5 = true := by decide +kernel

@[expose] def word15_6 : List ℕ := eval% encoded dataR15 dataM006
theorem word15_6_ok : gridOK dataR15 dataM006 word15_6 = true := by decide +kernel

@[expose] def word15_7 : List ℕ := eval% encoded dataR15 dataM007
theorem word15_7_ok : gridOK dataR15 dataM007 word15_7 = true := by decide +kernel

@[expose] def word15_8 : List ℕ := eval% encoded dataR15 dataM008
theorem word15_8_ok : gridOK dataR15 dataM008 word15_8 = true := by decide +kernel

@[expose] def word15_9 : List ℕ := eval% encoded dataR15 dataM009
theorem word15_9_ok : gridOK dataR15 dataM009 word15_9 = true := by decide +kernel

@[expose] def word15_10 : List ℕ := eval% encoded dataR15 dataM010
theorem word15_10_ok : gridOK dataR15 dataM010 word15_10 = true := by decide +kernel

@[expose] def word15_11 : List ℕ := eval% encoded dataR15 dataM011
theorem word15_11_ok : gridOK dataR15 dataM011 word15_11 = true := by decide +kernel

@[expose] def word15_12 : List ℕ := eval% encoded dataR15 dataM012
theorem word15_12_ok : gridOK dataR15 dataM012 word15_12 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
