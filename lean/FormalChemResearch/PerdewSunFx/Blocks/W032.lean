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
public import FormalChemResearch.PerdewSunFx.Blocks.R07
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.R07
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word7_16 : List ℕ := eval% encoded dataR07 dataM016
theorem word7_16_ok : gridOK dataR07 dataM016 word7_16 = true := by decide +kernel

@[expose] def word7_17 : List ℕ := eval% encoded dataR07 dataM017
theorem word7_17_ok : gridOK dataR07 dataM017 word7_17 = true := by decide +kernel

@[expose] def word7_18 : List ℕ := eval% encoded dataR07 dataM018
theorem word7_18_ok : gridOK dataR07 dataM018 word7_18 = true := by decide +kernel

@[expose] def word7_19 : List ℕ := eval% encoded dataR07 dataM019
theorem word7_19_ok : gridOK dataR07 dataM019 word7_19 = true := by decide +kernel

@[expose] def word7_20 : List ℕ := eval% encoded dataR07 dataM020
theorem word7_20_ok : gridOK dataR07 dataM020 word7_20 = true := by decide +kernel

@[expose] def word7_21 : List ℕ := eval% encoded dataR07 dataM021
theorem word7_21_ok : gridOK dataR07 dataM021 word7_21 = true := by decide +kernel

@[expose] def word7_22 : List ℕ := eval% encoded dataR07 dataM022
theorem word7_22_ok : gridOK dataR07 dataM022 word7_22 = true := by decide +kernel

@[expose] def word7_23 : List ℕ := eval% encoded dataR07 dataM023
theorem word7_23_ok : gridOK dataR07 dataM023 word7_23 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
