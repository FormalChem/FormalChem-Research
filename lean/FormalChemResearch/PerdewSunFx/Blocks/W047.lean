module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.M015
public import FormalChemResearch.PerdewSunFx.Blocks.M016
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.R11
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.R11
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word11_14 : List ℕ := eval% encoded dataR11 dataM014
theorem word11_14_ok : gridOK dataR11 dataM014 word11_14 = true := by decide +kernel

@[expose] def word11_15 : List ℕ := eval% encoded dataR11 dataM015
theorem word11_15_ok : gridOK dataR11 dataM015 word11_15 = true := by decide +kernel

@[expose] def word11_16 : List ℕ := eval% encoded dataR11 dataM016
theorem word11_16_ok : gridOK dataR11 dataM016 word11_16 = true := by decide +kernel

@[expose] def word11_17 : List ℕ := eval% encoded dataR11 dataM017
theorem word11_17_ok : gridOK dataR11 dataM017 word11_17 = true := by decide +kernel

@[expose] def word11_18 : List ℕ := eval% encoded dataR11 dataM018
theorem word11_18_ok : gridOK dataR11 dataM018 word11_18 = true := by decide +kernel

@[expose] def word11_19 : List ℕ := eval% encoded dataR11 dataM019
theorem word11_19_ok : gridOK dataR11 dataM019 word11_19 = true := by decide +kernel

@[expose] def word11_20 : List ℕ := eval% encoded dataR11 dataM020
theorem word11_20_ok : gridOK dataR11 dataM020 word11_20 = true := by decide +kernel

@[expose] def word11_21 : List ℕ := eval% encoded dataR11 dataM021
theorem word11_21_ok : gridOK dataR11 dataM021 word11_21 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
