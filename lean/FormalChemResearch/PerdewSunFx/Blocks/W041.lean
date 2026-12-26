module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R09
public import FormalChemResearch.PerdewSunFx.Blocks.R10
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M120
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R09
meta import FormalChemResearch.PerdewSunFx.Blocks.R10
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word9_45 : List ℕ := eval% encoded dataR09 dataM120
theorem word9_45_ok : gridOK dataR09 dataM120 word9_45 = true := by decide +kernel

@[expose] def word9_46 : List ℕ := eval% encoded dataR09 dataM121
theorem word9_46_ok : gridOK dataR09 dataM121 word9_46 = true := by decide +kernel

@[expose] def word9_47 : List ℕ := eval% encoded dataR09 dataM122
theorem word9_47_ok : gridOK dataR09 dataM122 word9_47 = true := by decide +kernel

@[expose] def word9_48 : List ℕ := eval% encoded dataR09 dataM123
theorem word9_48_ok : gridOK dataR09 dataM123 word9_48 = true := by decide +kernel

@[expose] def word9_49 : List ℕ := eval% encoded dataR09 dataM124
theorem word9_49_ok : gridOK dataR09 dataM124 word9_49 = true := by decide +kernel

@[expose] def word10_0 : List ℕ := eval% encoded dataR10 dataM000
theorem word10_0_ok : gridOK dataR10 dataM000 word10_0 = true := by decide +kernel

@[expose] def word10_1 : List ℕ := eval% encoded dataR10 dataM001
theorem word10_1_ok : gridOK dataR10 dataM001 word10_1 = true := by decide +kernel

@[expose] def word10_2 : List ℕ := eval% encoded dataR10 dataM002
theorem word10_2_ok : gridOK dataR10 dataM002 word10_2 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
