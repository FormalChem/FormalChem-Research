module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.R14
public import FormalChemResearch.PerdewSunFx.Blocks.R15
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.R14
meta import FormalChemResearch.PerdewSunFx.Blocks.R15
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word14_18 : List ℕ := eval% encoded dataR14 dataM018
theorem word14_18_ok : gridOK dataR14 dataM018 word14_18 = true := by decide +kernel

@[expose] def word14_19 : List ℕ := eval% encoded dataR14 dataM019
theorem word14_19_ok : gridOK dataR14 dataM019 word14_19 = true := by decide +kernel

@[expose] def word14_20 : List ℕ := eval% encoded dataR14 dataM020
theorem word14_20_ok : gridOK dataR14 dataM020 word14_20 = true := by decide +kernel

@[expose] def word15_0 : List ℕ := eval% encoded dataR15 dataM000
theorem word15_0_ok : gridOK dataR15 dataM000 word15_0 = true := by decide +kernel

@[expose] def word15_1 : List ℕ := eval% encoded dataR15 dataM001
theorem word15_1_ok : gridOK dataR15 dataM001 word15_1 = true := by decide +kernel

@[expose] def word15_2 : List ℕ := eval% encoded dataR15 dataM002
theorem word15_2_ok : gridOK dataR15 dataM002 word15_2 = true := by decide +kernel

@[expose] def word15_3 : List ℕ := eval% encoded dataR15 dataM003
theorem word15_3_ok : gridOK dataR15 dataM003 word15_3 = true := by decide +kernel

@[expose] def word15_4 : List ℕ := eval% encoded dataR15 dataM004
theorem word15_4_ok : gridOK dataR15 dataM004 word15_4 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
