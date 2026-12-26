module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word1_2 : List ℕ := eval% encoded dataR01 dataM002
theorem word1_2_ok : gridOK dataR01 dataM002 word1_2 = true := by decide +kernel

@[expose] def word1_3 : List ℕ := eval% encoded dataR01 dataM003
theorem word1_3_ok : gridOK dataR01 dataM003 word1_3 = true := by decide +kernel

@[expose] def word1_4 : List ℕ := eval% encoded dataR01 dataM004
theorem word1_4_ok : gridOK dataR01 dataM004 word1_4 = true := by decide +kernel

@[expose] def word1_5 : List ℕ := eval% encoded dataR01 dataM005
theorem word1_5_ok : gridOK dataR01 dataM005 word1_5 = true := by decide +kernel

@[expose] def word1_6 : List ℕ := eval% encoded dataR01 dataM006
theorem word1_6_ok : gridOK dataR01 dataM006 word1_6 = true := by decide +kernel

@[expose] def word1_7 : List ℕ := eval% encoded dataR01 dataM007
theorem word1_7_ok : gridOK dataR01 dataM007 word1_7 = true := by decide +kernel

@[expose] def word1_8 : List ℕ := eval% encoded dataR01 dataM008
theorem word1_8_ok : gridOK dataR01 dataM008 word1_8 = true := by decide +kernel

@[expose] def word1_9 : List ℕ := eval% encoded dataR01 dataM009
theorem word1_9_ok : gridOK dataR01 dataM009 word1_9 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
