module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.R13
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.R12
meta import FormalChemResearch.PerdewSunFx.Blocks.R13
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word12_18 : List ℕ := eval% encoded dataR12 dataM018
theorem word12_18_ok : gridOK dataR12 dataM018 word12_18 = true := by decide +kernel

@[expose] def word12_19 : List ℕ := eval% encoded dataR12 dataM019
theorem word12_19_ok : gridOK dataR12 dataM019 word12_19 = true := by decide +kernel

@[expose] def word12_20 : List ℕ := eval% encoded dataR12 dataM020
theorem word12_20_ok : gridOK dataR12 dataM020 word12_20 = true := by decide +kernel

@[expose] def word12_21 : List ℕ := eval% encoded dataR12 dataM021
theorem word12_21_ok : gridOK dataR12 dataM021 word12_21 = true := by decide +kernel

@[expose] def word12_22 : List ℕ := eval% encoded dataR12 dataM022
theorem word12_22_ok : gridOK dataR12 dataM022 word12_22 = true := by decide +kernel

@[expose] def word12_23 : List ℕ := eval% encoded dataR12 dataM023
theorem word12_23_ok : gridOK dataR12 dataM023 word12_23 = true := by decide +kernel

@[expose] def word12_24 : List ℕ := eval% encoded dataR12 dataM024
theorem word12_24_ok : gridOK dataR12 dataM024 word12_24 = true := by decide +kernel

@[expose] def word13_0 : List ℕ := eval% encoded dataR13 dataM000
theorem word13_0_ok : gridOK dataR13 dataM000 word13_0 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
