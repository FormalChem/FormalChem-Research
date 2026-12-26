module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R10
public import FormalChemResearch.PerdewSunFx.Blocks.R11
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R10
meta import FormalChemResearch.PerdewSunFx.Blocks.R11
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word10_48 : List ℕ := eval% encoded dataR10 dataM123
theorem word10_48_ok : gridOK dataR10 dataM123 word10_48 = true := by decide +kernel

@[expose] def word10_49 : List ℕ := eval% encoded dataR10 dataM124
theorem word10_49_ok : gridOK dataR10 dataM124 word10_49 = true := by decide +kernel

@[expose] def word11_0 : List ℕ := eval% encoded dataR11 dataM000
theorem word11_0_ok : gridOK dataR11 dataM000 word11_0 = true := by decide +kernel

@[expose] def word11_1 : List ℕ := eval% encoded dataR11 dataM001
theorem word11_1_ok : gridOK dataR11 dataM001 word11_1 = true := by decide +kernel

@[expose] def word11_2 : List ℕ := eval% encoded dataR11 dataM002
theorem word11_2_ok : gridOK dataR11 dataM002 word11_2 = true := by decide +kernel

@[expose] def word11_3 : List ℕ := eval% encoded dataR11 dataM003
theorem word11_3_ok : gridOK dataR11 dataM003 word11_3 = true := by decide +kernel

@[expose] def word11_4 : List ℕ := eval% encoded dataR11 dataM004
theorem word11_4_ok : gridOK dataR11 dataM004 word11_4 = true := by decide +kernel

@[expose] def word11_5 : List ℕ := eval% encoded dataR11 dataM005
theorem word11_5_ok : gridOK dataR11 dataM005 word11_5 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
