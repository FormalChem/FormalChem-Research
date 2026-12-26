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
public import FormalChemResearch.PerdewSunFx.Blocks.R17
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.R17
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word17_3 : List ℕ := eval% encoded dataR17 dataM003
theorem word17_3_ok : gridOK dataR17 dataM003 word17_3 = true := by decide +kernel

@[expose] def word17_4 : List ℕ := eval% encoded dataR17 dataM004
theorem word17_4_ok : gridOK dataR17 dataM004 word17_4 = true := by decide +kernel

@[expose] def word17_5 : List ℕ := eval% encoded dataR17 dataM005
theorem word17_5_ok : gridOK dataR17 dataM005 word17_5 = true := by decide +kernel

@[expose] def word17_6 : List ℕ := eval% encoded dataR17 dataM006
theorem word17_6_ok : gridOK dataR17 dataM006 word17_6 = true := by decide +kernel

@[expose] def word17_7 : List ℕ := eval% encoded dataR17 dataM007
theorem word17_7_ok : gridOK dataR17 dataM007 word17_7 = true := by decide +kernel

@[expose] def word17_8 : List ℕ := eval% encoded dataR17 dataM008
theorem word17_8_ok : gridOK dataR17 dataM008 word17_8 = true := by decide +kernel

@[expose] def word17_9 : List ℕ := eval% encoded dataR17 dataM009
theorem word17_9_ok : gridOK dataR17 dataM009 word17_9 = true := by decide +kernel

@[expose] def word17_10 : List ℕ := eval% encoded dataR17 dataM010
theorem word17_10_ok : gridOK dataR17 dataM010 word17_10 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
