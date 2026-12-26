module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.M010
public import FormalChemResearch.PerdewSunFx.Blocks.R16
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.R16
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word16_3 : List ℕ := eval% encoded dataR16 dataM003
theorem word16_3_ok : gridOK dataR16 dataM003 word16_3 = true := by decide +kernel

@[expose] def word16_4 : List ℕ := eval% encoded dataR16 dataM004
theorem word16_4_ok : gridOK dataR16 dataM004 word16_4 = true := by decide +kernel

@[expose] def word16_5 : List ℕ := eval% encoded dataR16 dataM005
theorem word16_5_ok : gridOK dataR16 dataM005 word16_5 = true := by decide +kernel

@[expose] def word16_6 : List ℕ := eval% encoded dataR16 dataM006
theorem word16_6_ok : gridOK dataR16 dataM006 word16_6 = true := by decide +kernel

@[expose] def word16_7 : List ℕ := eval% encoded dataR16 dataM007
theorem word16_7_ok : gridOK dataR16 dataM007 word16_7 = true := by decide +kernel

@[expose] def word16_8 : List ℕ := eval% encoded dataR16 dataM008
theorem word16_8_ok : gridOK dataR16 dataM008 word16_8 = true := by decide +kernel

@[expose] def word16_9 : List ℕ := eval% encoded dataR16 dataM009
theorem word16_9_ok : gridOK dataR16 dataM009 word16_9 = true := by decide +kernel

@[expose] def word16_10 : List ℕ := eval% encoded dataR16 dataM010
theorem word16_10_ok : gridOK dataR16 dataM010 word16_10 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
