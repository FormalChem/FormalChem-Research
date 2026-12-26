module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.R13
public import FormalChemResearch.PerdewSunFx.Blocks.R14
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.R13
meta import FormalChemResearch.PerdewSunFx.Blocks.R14
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word13_17 : List ℕ := eval% encoded dataR13 dataM017
theorem word13_17_ok : gridOK dataR13 dataM017 word13_17 = true := by decide +kernel

@[expose] def word13_18 : List ℕ := eval% encoded dataR13 dataM018
theorem word13_18_ok : gridOK dataR13 dataM018 word13_18 = true := by decide +kernel

@[expose] def word13_19 : List ℕ := eval% encoded dataR13 dataM019
theorem word13_19_ok : gridOK dataR13 dataM019 word13_19 = true := by decide +kernel

@[expose] def word13_20 : List ℕ := eval% encoded dataR13 dataM020
theorem word13_20_ok : gridOK dataR13 dataM020 word13_20 = true := by decide +kernel

@[expose] def word13_21 : List ℕ := eval% encoded dataR13 dataM021
theorem word13_21_ok : gridOK dataR13 dataM021 word13_21 = true := by decide +kernel

@[expose] def word13_22 : List ℕ := eval% encoded dataR13 dataM022
theorem word13_22_ok : gridOK dataR13 dataM022 word13_22 = true := by decide +kernel

@[expose] def word14_0 : List ℕ := eval% encoded dataR14 dataM000
theorem word14_0_ok : gridOK dataR14 dataM000 word14_0 = true := by decide +kernel

@[expose] def word14_1 : List ℕ := eval% encoded dataR14 dataM001
theorem word14_1_ok : gridOK dataR14 dataM001 word14_1 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
