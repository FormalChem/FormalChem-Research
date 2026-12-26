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
public import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M020
meta import FormalChemResearch.PerdewSunFx.Blocks.M021
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M116
meta import FormalChemResearch.PerdewSunFx.Blocks.M117
meta import FormalChemResearch.PerdewSunFx.Blocks.M118
meta import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word0_20 : List ℕ := eval% encoded dataR00 dataM020
theorem word0_20_ok : gridOK dataR00 dataM020 word0_20 = true := by decide +kernel

@[expose] def word0_21 : List ℕ := eval% encoded dataR00 dataM021
theorem word0_21_ok : gridOK dataR00 dataM021 word0_21 = true := by decide +kernel

@[expose] def word0_22 : List ℕ := eval% encoded dataR00 dataM022
theorem word0_22_ok : gridOK dataR00 dataM022 word0_22 = true := by decide +kernel

@[expose] def word0_23 : List ℕ := eval% encoded dataR00 dataM023
theorem word0_23_ok : gridOK dataR00 dataM023 word0_23 = true := by decide +kernel

@[expose] def word0_24 : List ℕ := eval% encoded dataR00 dataM024
theorem word0_24_ok : gridOK dataR00 dataM024 word0_24 = true := by decide +kernel

@[expose] def word0_41 : List ℕ := eval% encoded dataR00 dataM116
theorem word0_41_ok : gridOK dataR00 dataM116 word0_41 = true := by decide +kernel

@[expose] def word0_42 : List ℕ := eval% encoded dataR00 dataM117
theorem word0_42_ok : gridOK dataR00 dataM117 word0_42 = true := by decide +kernel

@[expose] def word0_43 : List ℕ := eval% encoded dataR00 dataM118
theorem word0_43_ok : gridOK dataR00 dataM118 word0_43 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
