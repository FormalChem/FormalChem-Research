module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.M116
public import FormalChemResearch.PerdewSunFx.Blocks.M117
public import FormalChemResearch.PerdewSunFx.Blocks.M118
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.R03
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M116
meta import FormalChemResearch.PerdewSunFx.Blocks.M117
meta import FormalChemResearch.PerdewSunFx.Blocks.M118
meta import FormalChemResearch.PerdewSunFx.Blocks.M119
meta import FormalChemResearch.PerdewSunFx.Blocks.M120
meta import FormalChemResearch.PerdewSunFx.Blocks.R03
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word3_22 : List ℕ := eval% encoded dataR03 dataM022
theorem word3_22_ok : gridOK dataR03 dataM022 word3_22 = true := by decide +kernel

@[expose] def word3_23 : List ℕ := eval% encoded dataR03 dataM023
theorem word3_23_ok : gridOK dataR03 dataM023 word3_23 = true := by decide +kernel

@[expose] def word3_24 : List ℕ := eval% encoded dataR03 dataM024
theorem word3_24_ok : gridOK dataR03 dataM024 word3_24 = true := by decide +kernel

@[expose] def word3_41 : List ℕ := eval% encoded dataR03 dataM116
theorem word3_41_ok : gridOK dataR03 dataM116 word3_41 = true := by decide +kernel

@[expose] def word3_42 : List ℕ := eval% encoded dataR03 dataM117
theorem word3_42_ok : gridOK dataR03 dataM117 word3_42 = true := by decide +kernel

@[expose] def word3_43 : List ℕ := eval% encoded dataR03 dataM118
theorem word3_43_ok : gridOK dataR03 dataM118 word3_43 = true := by decide +kernel

@[expose] def word3_44 : List ℕ := eval% encoded dataR03 dataM119
theorem word3_44_ok : gridOK dataR03 dataM119 word3_44 = true := by decide +kernel

@[expose] def word3_45 : List ℕ := eval% encoded dataR03 dataM120
theorem word3_45_ok : gridOK dataR03 dataM120 word3_45 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
