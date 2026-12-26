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
public import FormalChemResearch.PerdewSunFx.Blocks.R02
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.R02
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word2_0 : List ℕ := eval% encoded dataR02 dataM000
theorem word2_0_ok : gridOK dataR02 dataM000 word2_0 = true := by decide +kernel

@[expose] def word2_1 : List ℕ := eval% encoded dataR02 dataM001
theorem word2_1_ok : gridOK dataR02 dataM001 word2_1 = true := by decide +kernel

@[expose] def word2_2 : List ℕ := eval% encoded dataR02 dataM002
theorem word2_2_ok : gridOK dataR02 dataM002 word2_2 = true := by decide +kernel

@[expose] def word2_3 : List ℕ := eval% encoded dataR02 dataM003
theorem word2_3_ok : gridOK dataR02 dataM003 word2_3 = true := by decide +kernel

@[expose] def word2_4 : List ℕ := eval% encoded dataR02 dataM004
theorem word2_4_ok : gridOK dataR02 dataM004 word2_4 = true := by decide +kernel

@[expose] def word2_5 : List ℕ := eval% encoded dataR02 dataM005
theorem word2_5_ok : gridOK dataR02 dataM005 word2_5 = true := by decide +kernel

@[expose] def word2_6 : List ℕ := eval% encoded dataR02 dataM006
theorem word2_6_ok : gridOK dataR02 dataM006 word2_6 = true := by decide +kernel

@[expose] def word2_7 : List ℕ := eval% encoded dataR02 dataM007
theorem word2_7_ok : gridOK dataR02 dataM007 word2_7 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
