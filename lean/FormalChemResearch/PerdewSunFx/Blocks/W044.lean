module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.R10
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.R10
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word10_19 : List ℕ := eval% encoded dataR10 dataM019
theorem word10_19_ok : gridOK dataR10 dataM019 word10_19 = true := by decide +kernel

@[expose] def word10_20 : List ℕ := eval% encoded dataR10 dataM020
theorem word10_20_ok : gridOK dataR10 dataM020 word10_20 = true := by decide +kernel

@[expose] def word10_21 : List ℕ := eval% encoded dataR10 dataM021
theorem word10_21_ok : gridOK dataR10 dataM021 word10_21 = true := by decide +kernel

@[expose] def word10_22 : List ℕ := eval% encoded dataR10 dataM022
theorem word10_22_ok : gridOK dataR10 dataM022 word10_22 = true := by decide +kernel

@[expose] def word10_23 : List ℕ := eval% encoded dataR10 dataM023
theorem word10_23_ok : gridOK dataR10 dataM023 word10_23 = true := by decide +kernel

@[expose] def word10_24 : List ℕ := eval% encoded dataR10 dataM024
theorem word10_24_ok : gridOK dataR10 dataM024 word10_24 = true := by decide +kernel

@[expose] def word10_46 : List ℕ := eval% encoded dataR10 dataM121
theorem word10_46_ok : gridOK dataR10 dataM121 word10_46 = true := by decide +kernel

@[expose] def word10_47 : List ℕ := eval% encoded dataR10 dataM122
theorem word10_47_ok : gridOK dataR10 dataM122 word10_47 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
