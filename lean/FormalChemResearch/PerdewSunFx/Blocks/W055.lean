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
public import FormalChemResearch.PerdewSunFx.Blocks.R14
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.R14
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word14_2 : List ℕ := eval% encoded dataR14 dataM002
theorem word14_2_ok : gridOK dataR14 dataM002 word14_2 = true := by decide +kernel

@[expose] def word14_3 : List ℕ := eval% encoded dataR14 dataM003
theorem word14_3_ok : gridOK dataR14 dataM003 word14_3 = true := by decide +kernel

@[expose] def word14_4 : List ℕ := eval% encoded dataR14 dataM004
theorem word14_4_ok : gridOK dataR14 dataM004 word14_4 = true := by decide +kernel

@[expose] def word14_5 : List ℕ := eval% encoded dataR14 dataM005
theorem word14_5_ok : gridOK dataR14 dataM005 word14_5 = true := by decide +kernel

@[expose] def word14_6 : List ℕ := eval% encoded dataR14 dataM006
theorem word14_6_ok : gridOK dataR14 dataM006 word14_6 = true := by decide +kernel

@[expose] def word14_7 : List ℕ := eval% encoded dataR14 dataM007
theorem word14_7_ok : gridOK dataR14 dataM007 word14_7 = true := by decide +kernel

@[expose] def word14_8 : List ℕ := eval% encoded dataR14 dataM008
theorem word14_8_ok : gridOK dataR14 dataM008 word14_8 = true := by decide +kernel

@[expose] def word14_9 : List ℕ := eval% encoded dataR14 dataM009
theorem word14_9_ok : gridOK dataR14 dataM009 word14_9 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
