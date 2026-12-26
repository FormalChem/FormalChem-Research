module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.M010
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word0_4 : List ℕ := eval% encoded dataR00 dataM004
theorem word0_4_ok : gridOK dataR00 dataM004 word0_4 = true := by decide +kernel

@[expose] def word0_5 : List ℕ := eval% encoded dataR00 dataM005
theorem word0_5_ok : gridOK dataR00 dataM005 word0_5 = true := by decide +kernel

@[expose] def word0_6 : List ℕ := eval% encoded dataR00 dataM006
theorem word0_6_ok : gridOK dataR00 dataM006 word0_6 = true := by decide +kernel

@[expose] def word0_7 : List ℕ := eval% encoded dataR00 dataM007
theorem word0_7_ok : gridOK dataR00 dataM007 word0_7 = true := by decide +kernel

@[expose] def word0_8 : List ℕ := eval% encoded dataR00 dataM008
theorem word0_8_ok : gridOK dataR00 dataM008 word0_8 = true := by decide +kernel

@[expose] def word0_9 : List ℕ := eval% encoded dataR00 dataM009
theorem word0_9_ok : gridOK dataR00 dataM009 word0_9 = true := by decide +kernel

@[expose] def word0_10 : List ℕ := eval% encoded dataR00 dataM010
theorem word0_10_ok : gridOK dataR00 dataM010 word0_10 = true := by decide +kernel

@[expose] def word0_11 : List ℕ := eval% encoded dataR00 dataM011
theorem word0_11_ok : gridOK dataR00 dataM011 word0_11 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
