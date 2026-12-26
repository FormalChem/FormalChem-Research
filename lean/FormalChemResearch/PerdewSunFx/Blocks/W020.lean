module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.M116
public import FormalChemResearch.PerdewSunFx.Blocks.M117
public import FormalChemResearch.PerdewSunFx.Blocks.M118
public import FormalChemResearch.PerdewSunFx.Blocks.R04
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M116
meta import FormalChemResearch.PerdewSunFx.Blocks.M117
meta import FormalChemResearch.PerdewSunFx.Blocks.M118
meta import FormalChemResearch.PerdewSunFx.Blocks.R04
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word4_20 : List ℕ := eval% encoded dataR04 dataM020
theorem word4_20_ok : gridOK dataR04 dataM020 word4_20 = true := by decide +kernel

@[expose] def word4_21 : List ℕ := eval% encoded dataR04 dataM021
theorem word4_21_ok : gridOK dataR04 dataM021 word4_21 = true := by decide +kernel

@[expose] def word4_22 : List ℕ := eval% encoded dataR04 dataM022
theorem word4_22_ok : gridOK dataR04 dataM022 word4_22 = true := by decide +kernel

@[expose] def word4_23 : List ℕ := eval% encoded dataR04 dataM023
theorem word4_23_ok : gridOK dataR04 dataM023 word4_23 = true := by decide +kernel

@[expose] def word4_24 : List ℕ := eval% encoded dataR04 dataM024
theorem word4_24_ok : gridOK dataR04 dataM024 word4_24 = true := by decide +kernel

@[expose] def word4_41 : List ℕ := eval% encoded dataR04 dataM116
theorem word4_41_ok : gridOK dataR04 dataM116 word4_41 = true := by decide +kernel

@[expose] def word4_42 : List ℕ := eval% encoded dataR04 dataM117
theorem word4_42_ok : gridOK dataR04 dataM117 word4_42 = true := by decide +kernel

@[expose] def word4_43 : List ℕ := eval% encoded dataR04 dataM118
theorem word4_43_ok : gridOK dataR04 dataM118 word4_43 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
