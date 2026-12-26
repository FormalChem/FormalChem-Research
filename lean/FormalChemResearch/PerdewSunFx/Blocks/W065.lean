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
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.R19
meta import FormalChemResearch.PerdewSunFx.Blocks.R20
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word19_4 : List ℕ := eval% encoded dataR19 dataM004
theorem word19_4_ok : gridOK dataR19 dataM004 word19_4 = true := by decide +kernel

@[expose] def word19_5 : List ℕ := eval% encoded dataR19 dataM005
theorem word19_5_ok : gridOK dataR19 dataM005 word19_5 = true := by decide +kernel

@[expose] def word19_6 : List ℕ := eval% encoded dataR19 dataM006
theorem word19_6_ok : gridOK dataR19 dataM006 word19_6 = true := by decide +kernel

@[expose] def word19_7 : List ℕ := eval% encoded dataR19 dataM007
theorem word19_7_ok : gridOK dataR19 dataM007 word19_7 = true := by decide +kernel

@[expose] def word20_0 : List ℕ := eval% encoded dataR20 dataM000
theorem word20_0_ok : gridOK dataR20 dataM000 word20_0 = true := by decide +kernel

@[expose] def word20_1 : List ℕ := eval% encoded dataR20 dataM001
theorem word20_1_ok : gridOK dataR20 dataM001 word20_1 = true := by decide +kernel

@[expose] def word20_2 : List ℕ := eval% encoded dataR20 dataM002
theorem word20_2_ok : gridOK dataR20 dataM002 word20_2 = true := by decide +kernel

@[expose] def word20_3 : List ℕ := eval% encoded dataR20 dataM003
theorem word20_3_ok : gridOK dataR20 dataM003 word20_3 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
