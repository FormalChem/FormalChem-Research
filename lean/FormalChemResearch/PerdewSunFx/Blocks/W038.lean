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
public import FormalChemResearch.PerdewSunFx.Blocks.R09
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.R09
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word9_1 : List ℕ := eval% encoded dataR09 dataM001
theorem word9_1_ok : gridOK dataR09 dataM001 word9_1 = true := by decide +kernel

@[expose] def word9_2 : List ℕ := eval% encoded dataR09 dataM002
theorem word9_2_ok : gridOK dataR09 dataM002 word9_2 = true := by decide +kernel

@[expose] def word9_3 : List ℕ := eval% encoded dataR09 dataM003
theorem word9_3_ok : gridOK dataR09 dataM003 word9_3 = true := by decide +kernel

@[expose] def word9_4 : List ℕ := eval% encoded dataR09 dataM004
theorem word9_4_ok : gridOK dataR09 dataM004 word9_4 = true := by decide +kernel

@[expose] def word9_5 : List ℕ := eval% encoded dataR09 dataM005
theorem word9_5_ok : gridOK dataR09 dataM005 word9_5 = true := by decide +kernel

@[expose] def word9_6 : List ℕ := eval% encoded dataR09 dataM006
theorem word9_6_ok : gridOK dataR09 dataM006 word9_6 = true := by decide +kernel

@[expose] def word9_7 : List ℕ := eval% encoded dataR09 dataM007
theorem word9_7_ok : gridOK dataR09 dataM007 word9_7 = true := by decide +kernel

@[expose] def word9_8 : List ℕ := eval% encoded dataR09 dataM008
theorem word9_8_ok : gridOK dataR09 dataM008 word9_8 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
