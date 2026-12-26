module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.R08
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.R08
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word8_0 : List ℕ := eval% encoded dataR08 dataM000
theorem word8_0_ok : gridOK dataR08 dataM000 word8_0 = true := by decide +kernel

@[expose] def word8_1 : List ℕ := eval% encoded dataR08 dataM001
theorem word8_1_ok : gridOK dataR08 dataM001 word8_1 = true := by decide +kernel

@[expose] def word8_2 : List ℕ := eval% encoded dataR08 dataM002
theorem word8_2_ok : gridOK dataR08 dataM002 word8_2 = true := by decide +kernel

@[expose] def word8_3 : List ℕ := eval% encoded dataR08 dataM003
theorem word8_3_ok : gridOK dataR08 dataM003 word8_3 = true := by decide +kernel

@[expose] def word8_4 : List ℕ := eval% encoded dataR08 dataM004
theorem word8_4_ok : gridOK dataR08 dataM004 word8_4 = true := by decide +kernel

@[expose] def word8_5 : List ℕ := eval% encoded dataR08 dataM005
theorem word8_5_ok : gridOK dataR08 dataM005 word8_5 = true := by decide +kernel

@[expose] def word8_6 : List ℕ := eval% encoded dataR08 dataM006
theorem word8_6_ok : gridOK dataR08 dataM006 word8_6 = true := by decide +kernel

@[expose] def word8_7 : List ℕ := eval% encoded dataR08 dataM007
theorem word8_7_ok : gridOK dataR08 dataM007 word8_7 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
