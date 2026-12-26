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
public import FormalChemResearch.PerdewSunFx.Blocks.R06
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.M018
meta import FormalChemResearch.PerdewSunFx.Blocks.M019
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.R06
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word6_17 : List ℕ := eval% encoded dataR06 dataM017
theorem word6_17_ok : gridOK dataR06 dataM017 word6_17 = true := by decide +kernel

@[expose] def word6_18 : List ℕ := eval% encoded dataR06 dataM018
theorem word6_18_ok : gridOK dataR06 dataM018 word6_18 = true := by decide +kernel

@[expose] def word6_19 : List ℕ := eval% encoded dataR06 dataM019
theorem word6_19_ok : gridOK dataR06 dataM019 word6_19 = true := by decide +kernel

@[expose] def word6_20 : List ℕ := eval% encoded dataR06 dataM020
theorem word6_20_ok : gridOK dataR06 dataM020 word6_20 = true := by decide +kernel

@[expose] def word6_21 : List ℕ := eval% encoded dataR06 dataM021
theorem word6_21_ok : gridOK dataR06 dataM021 word6_21 = true := by decide +kernel

@[expose] def word6_22 : List ℕ := eval% encoded dataR06 dataM022
theorem word6_22_ok : gridOK dataR06 dataM022 word6_22 = true := by decide +kernel

@[expose] def word6_23 : List ℕ := eval% encoded dataR06 dataM023
theorem word6_23_ok : gridOK dataR06 dataM023 word6_23 = true := by decide +kernel

@[expose] def word6_24 : List ℕ := eval% encoded dataR06 dataM024
theorem word6_24_ok : gridOK dataR06 dataM024 word6_24 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
