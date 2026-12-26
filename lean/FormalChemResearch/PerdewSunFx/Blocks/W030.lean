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
public import FormalChemResearch.PerdewSunFx.Blocks.R07
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.R07
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word7_0 : List ℕ := eval% encoded dataR07 dataM000
theorem word7_0_ok : gridOK dataR07 dataM000 word7_0 = true := by decide +kernel

@[expose] def word7_1 : List ℕ := eval% encoded dataR07 dataM001
theorem word7_1_ok : gridOK dataR07 dataM001 word7_1 = true := by decide +kernel

@[expose] def word7_2 : List ℕ := eval% encoded dataR07 dataM002
theorem word7_2_ok : gridOK dataR07 dataM002 word7_2 = true := by decide +kernel

@[expose] def word7_3 : List ℕ := eval% encoded dataR07 dataM003
theorem word7_3_ok : gridOK dataR07 dataM003 word7_3 = true := by decide +kernel

@[expose] def word7_4 : List ℕ := eval% encoded dataR07 dataM004
theorem word7_4_ok : gridOK dataR07 dataM004 word7_4 = true := by decide +kernel

@[expose] def word7_5 : List ℕ := eval% encoded dataR07 dataM005
theorem word7_5_ok : gridOK dataR07 dataM005 word7_5 = true := by decide +kernel

@[expose] def word7_6 : List ℕ := eval% encoded dataR07 dataM006
theorem word7_6_ok : gridOK dataR07 dataM006 word7_6 = true := by decide +kernel

@[expose] def word7_7 : List ℕ := eval% encoded dataR07 dataM007
theorem word7_7_ok : gridOK dataR07 dataM007 word7_7 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
