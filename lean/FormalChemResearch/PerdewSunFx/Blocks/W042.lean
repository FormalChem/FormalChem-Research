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
public import FormalChemResearch.PerdewSunFx.Blocks.R10
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.R10
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word10_3 : List ℕ := eval% encoded dataR10 dataM003
theorem word10_3_ok : gridOK dataR10 dataM003 word10_3 = true := by decide +kernel

@[expose] def word10_4 : List ℕ := eval% encoded dataR10 dataM004
theorem word10_4_ok : gridOK dataR10 dataM004 word10_4 = true := by decide +kernel

@[expose] def word10_5 : List ℕ := eval% encoded dataR10 dataM005
theorem word10_5_ok : gridOK dataR10 dataM005 word10_5 = true := by decide +kernel

@[expose] def word10_6 : List ℕ := eval% encoded dataR10 dataM006
theorem word10_6_ok : gridOK dataR10 dataM006 word10_6 = true := by decide +kernel

@[expose] def word10_7 : List ℕ := eval% encoded dataR10 dataM007
theorem word10_7_ok : gridOK dataR10 dataM007 word10_7 = true := by decide +kernel

@[expose] def word10_8 : List ℕ := eval% encoded dataR10 dataM008
theorem word10_8_ok : gridOK dataR10 dataM008 word10_8 = true := by decide +kernel

@[expose] def word10_9 : List ℕ := eval% encoded dataR10 dataM009
theorem word10_9_ok : gridOK dataR10 dataM009 word10_9 = true := by decide +kernel

@[expose] def word10_10 : List ℕ := eval% encoded dataR10 dataM010
theorem word10_10_ok : gridOK dataR10 dataM010 word10_10 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
