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
public import FormalChemResearch.PerdewSunFx.Blocks.R03
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.R03
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word3_14 : List ℕ := eval% encoded dataR03 dataM014
theorem word3_14_ok : gridOK dataR03 dataM014 word3_14 = true := by decide +kernel

@[expose] def word3_15 : List ℕ := eval% encoded dataR03 dataM015
theorem word3_15_ok : gridOK dataR03 dataM015 word3_15 = true := by decide +kernel

@[expose] def word3_16 : List ℕ := eval% encoded dataR03 dataM016
theorem word3_16_ok : gridOK dataR03 dataM016 word3_16 = true := by decide +kernel

@[expose] def word3_17 : List ℕ := eval% encoded dataR03 dataM017
theorem word3_17_ok : gridOK dataR03 dataM017 word3_17 = true := by decide +kernel

@[expose] def word3_18 : List ℕ := eval% encoded dataR03 dataM018
theorem word3_18_ok : gridOK dataR03 dataM018 word3_18 = true := by decide +kernel

@[expose] def word3_19 : List ℕ := eval% encoded dataR03 dataM019
theorem word3_19_ok : gridOK dataR03 dataM019 word3_19 = true := by decide +kernel

@[expose] def word3_20 : List ℕ := eval% encoded dataR03 dataM020
theorem word3_20_ok : gridOK dataR03 dataM020 word3_20 = true := by decide +kernel

@[expose] def word3_21 : List ℕ := eval% encoded dataR03 dataM021
theorem word3_21_ok : gridOK dataR03 dataM021 word3_21 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
