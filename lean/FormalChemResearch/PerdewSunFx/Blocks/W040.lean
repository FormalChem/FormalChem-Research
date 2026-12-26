module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.R09
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.R09
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word9_17 : List ℕ := eval% encoded dataR09 dataM017
theorem word9_17_ok : gridOK dataR09 dataM017 word9_17 = true := by decide +kernel

@[expose] def word9_18 : List ℕ := eval% encoded dataR09 dataM018
theorem word9_18_ok : gridOK dataR09 dataM018 word9_18 = true := by decide +kernel

@[expose] def word9_19 : List ℕ := eval% encoded dataR09 dataM019
theorem word9_19_ok : gridOK dataR09 dataM019 word9_19 = true := by decide +kernel

@[expose] def word9_20 : List ℕ := eval% encoded dataR09 dataM020
theorem word9_20_ok : gridOK dataR09 dataM020 word9_20 = true := by decide +kernel

@[expose] def word9_21 : List ℕ := eval% encoded dataR09 dataM021
theorem word9_21_ok : gridOK dataR09 dataM021 word9_21 = true := by decide +kernel

@[expose] def word9_22 : List ℕ := eval% encoded dataR09 dataM022
theorem word9_22_ok : gridOK dataR09 dataM022 word9_22 = true := by decide +kernel

@[expose] def word9_23 : List ℕ := eval% encoded dataR09 dataM023
theorem word9_23_ok : gridOK dataR09 dataM023 word9_23 = true := by decide +kernel

@[expose] def word9_24 : List ℕ := eval% encoded dataR09 dataM024
theorem word9_24_ok : gridOK dataR09 dataM024 word9_24 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
