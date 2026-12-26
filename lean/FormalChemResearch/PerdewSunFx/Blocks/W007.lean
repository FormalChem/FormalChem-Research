module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.M116
public import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M116
meta import FormalChemResearch.PerdewSunFx.Blocks.R01
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word1_18 : List ℕ := eval% encoded dataR01 dataM018
theorem word1_18_ok : gridOK dataR01 dataM018 word1_18 = true := by decide +kernel

@[expose] def word1_19 : List ℕ := eval% encoded dataR01 dataM019
theorem word1_19_ok : gridOK dataR01 dataM019 word1_19 = true := by decide +kernel

@[expose] def word1_20 : List ℕ := eval% encoded dataR01 dataM020
theorem word1_20_ok : gridOK dataR01 dataM020 word1_20 = true := by decide +kernel

@[expose] def word1_21 : List ℕ := eval% encoded dataR01 dataM021
theorem word1_21_ok : gridOK dataR01 dataM021 word1_21 = true := by decide +kernel

@[expose] def word1_22 : List ℕ := eval% encoded dataR01 dataM022
theorem word1_22_ok : gridOK dataR01 dataM022 word1_22 = true := by decide +kernel

@[expose] def word1_23 : List ℕ := eval% encoded dataR01 dataM023
theorem word1_23_ok : gridOK dataR01 dataM023 word1_23 = true := by decide +kernel

@[expose] def word1_24 : List ℕ := eval% encoded dataR01 dataM024
theorem word1_24_ok : gridOK dataR01 dataM024 word1_24 = true := by decide +kernel

@[expose] def word1_41 : List ℕ := eval% encoded dataR01 dataM116
theorem word1_41_ok : gridOK dataR01 dataM116 word1_41 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
