module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.R13
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.R13
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word13_1 : List ℕ := eval% encoded dataR13 dataM001
theorem word13_1_ok : gridOK dataR13 dataM001 word13_1 = true := by decide +kernel

@[expose] def word13_2 : List ℕ := eval% encoded dataR13 dataM002
theorem word13_2_ok : gridOK dataR13 dataM002 word13_2 = true := by decide +kernel

@[expose] def word13_3 : List ℕ := eval% encoded dataR13 dataM003
theorem word13_3_ok : gridOK dataR13 dataM003 word13_3 = true := by decide +kernel

@[expose] def word13_4 : List ℕ := eval% encoded dataR13 dataM004
theorem word13_4_ok : gridOK dataR13 dataM004 word13_4 = true := by decide +kernel

@[expose] def word13_5 : List ℕ := eval% encoded dataR13 dataM005
theorem word13_5_ok : gridOK dataR13 dataM005 word13_5 = true := by decide +kernel

@[expose] def word13_6 : List ℕ := eval% encoded dataR13 dataM006
theorem word13_6_ok : gridOK dataR13 dataM006 word13_6 = true := by decide +kernel

@[expose] def word13_7 : List ℕ := eval% encoded dataR13 dataM007
theorem word13_7_ok : gridOK dataR13 dataM007 word13_7 = true := by decide +kernel

@[expose] def word13_8 : List ℕ := eval% encoded dataR13 dataM008
theorem word13_8_ok : gridOK dataR13 dataM008 word13_8 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
