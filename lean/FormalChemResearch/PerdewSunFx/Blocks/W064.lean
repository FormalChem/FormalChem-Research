module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.R18
public import FormalChemResearch.PerdewSunFx.Blocks.R19
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.R18
meta import FormalChemResearch.PerdewSunFx.Blocks.R19
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word18_6 : List ℕ := eval% encoded dataR18 dataM006
theorem word18_6_ok : gridOK dataR18 dataM006 word18_6 = true := by decide +kernel

@[expose] def word18_7 : List ℕ := eval% encoded dataR18 dataM007
theorem word18_7_ok : gridOK dataR18 dataM007 word18_7 = true := by decide +kernel

@[expose] def word18_8 : List ℕ := eval% encoded dataR18 dataM008
theorem word18_8_ok : gridOK dataR18 dataM008 word18_8 = true := by decide +kernel

@[expose] def word18_9 : List ℕ := eval% encoded dataR18 dataM009
theorem word18_9_ok : gridOK dataR18 dataM009 word18_9 = true := by decide +kernel

@[expose] def word19_0 : List ℕ := eval% encoded dataR19 dataM000
theorem word19_0_ok : gridOK dataR19 dataM000 word19_0 = true := by decide +kernel

@[expose] def word19_1 : List ℕ := eval% encoded dataR19 dataM001
theorem word19_1_ok : gridOK dataR19 dataM001 word19_1 = true := by decide +kernel

@[expose] def word19_2 : List ℕ := eval% encoded dataR19 dataM002
theorem word19_2_ok : gridOK dataR19 dataM002 word19_2 = true := by decide +kernel

@[expose] def word19_3 : List ℕ := eval% encoded dataR19 dataM003
theorem word19_3_ok : gridOK dataR19 dataM003 word19_3 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
