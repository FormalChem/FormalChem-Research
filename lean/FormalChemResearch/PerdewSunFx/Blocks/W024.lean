module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.M117
public import FormalChemResearch.PerdewSunFx.Blocks.R05
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M117
meta import FormalChemResearch.PerdewSunFx.Blocks.R05
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word5_18 : List ℕ := eval% encoded dataR05 dataM018
theorem word5_18_ok : gridOK dataR05 dataM018 word5_18 = true := by decide +kernel

@[expose] def word5_19 : List ℕ := eval% encoded dataR05 dataM019
theorem word5_19_ok : gridOK dataR05 dataM019 word5_19 = true := by decide +kernel

@[expose] def word5_20 : List ℕ := eval% encoded dataR05 dataM020
theorem word5_20_ok : gridOK dataR05 dataM020 word5_20 = true := by decide +kernel

@[expose] def word5_21 : List ℕ := eval% encoded dataR05 dataM021
theorem word5_21_ok : gridOK dataR05 dataM021 word5_21 = true := by decide +kernel

@[expose] def word5_22 : List ℕ := eval% encoded dataR05 dataM022
theorem word5_22_ok : gridOK dataR05 dataM022 word5_22 = true := by decide +kernel

@[expose] def word5_23 : List ℕ := eval% encoded dataR05 dataM023
theorem word5_23_ok : gridOK dataR05 dataM023 word5_23 = true := by decide +kernel

@[expose] def word5_24 : List ℕ := eval% encoded dataR05 dataM024
theorem word5_24_ok : gridOK dataR05 dataM024 word5_24 = true := by decide +kernel

@[expose] def word5_42 : List ℕ := eval% encoded dataR05 dataM117
theorem word5_42_ok : gridOK dataR05 dataM117 word5_42 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
