module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M016
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.R08
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.R08
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word8_16 : List ℕ := eval% encoded dataR08 dataM016
theorem word8_16_ok : gridOK dataR08 dataM016 word8_16 = true := by decide +kernel

@[expose] def word8_17 : List ℕ := eval% encoded dataR08 dataM017
theorem word8_17_ok : gridOK dataR08 dataM017 word8_17 = true := by decide +kernel

@[expose] def word8_18 : List ℕ := eval% encoded dataR08 dataM018
theorem word8_18_ok : gridOK dataR08 dataM018 word8_18 = true := by decide +kernel

@[expose] def word8_19 : List ℕ := eval% encoded dataR08 dataM019
theorem word8_19_ok : gridOK dataR08 dataM019 word8_19 = true := by decide +kernel

@[expose] def word8_20 : List ℕ := eval% encoded dataR08 dataM020
theorem word8_20_ok : gridOK dataR08 dataM020 word8_20 = true := by decide +kernel

@[expose] def word8_21 : List ℕ := eval% encoded dataR08 dataM021
theorem word8_21_ok : gridOK dataR08 dataM021 word8_21 = true := by decide +kernel

@[expose] def word8_22 : List ℕ := eval% encoded dataR08 dataM022
theorem word8_22_ok : gridOK dataR08 dataM022 word8_22 = true := by decide +kernel

@[expose] def word8_23 : List ℕ := eval% encoded dataR08 dataM023
theorem word8_23_ok : gridOK dataR08 dataM023 word8_23 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
