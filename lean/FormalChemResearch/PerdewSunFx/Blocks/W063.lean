module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.R17
public import FormalChemResearch.PerdewSunFx.Blocks.R18
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.M012
meta import FormalChemResearch.PerdewSunFx.Blocks.R17
meta import FormalChemResearch.PerdewSunFx.Blocks.R18
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word17_11 : List ℕ := eval% encoded dataR17 dataM011
theorem word17_11_ok : gridOK dataR17 dataM011 word17_11 = true := by decide +kernel

@[expose] def word17_12 : List ℕ := eval% encoded dataR17 dataM012
theorem word17_12_ok : gridOK dataR17 dataM012 word17_12 = true := by decide +kernel

@[expose] def word18_0 : List ℕ := eval% encoded dataR18 dataM000
theorem word18_0_ok : gridOK dataR18 dataM000 word18_0 = true := by decide +kernel

@[expose] def word18_1 : List ℕ := eval% encoded dataR18 dataM001
theorem word18_1_ok : gridOK dataR18 dataM001 word18_1 = true := by decide +kernel

@[expose] def word18_2 : List ℕ := eval% encoded dataR18 dataM002
theorem word18_2_ok : gridOK dataR18 dataM002 word18_2 = true := by decide +kernel

@[expose] def word18_3 : List ℕ := eval% encoded dataR18 dataM003
theorem word18_3_ok : gridOK dataR18 dataM003 word18_3 = true := by decide +kernel

@[expose] def word18_4 : List ℕ := eval% encoded dataR18 dataM004
theorem word18_4_ok : gridOK dataR18 dataM004 word18_4 = true := by decide +kernel

@[expose] def word18_5 : List ℕ := eval% encoded dataR18 dataM005
theorem word18_5_ok : gridOK dataR18 dataM005 word18_5 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
