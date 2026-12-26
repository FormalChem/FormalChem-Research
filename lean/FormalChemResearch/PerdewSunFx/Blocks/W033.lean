module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.M118
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R07
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M118
meta import FormalChemResearch.PerdewSunFx.Blocks.M119
meta import FormalChemResearch.PerdewSunFx.Blocks.M120
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R07
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word7_24 : List ℕ := eval% encoded dataR07 dataM024
theorem word7_24_ok : gridOK dataR07 dataM024 word7_24 = true := by decide +kernel

@[expose] def word7_43 : List ℕ := eval% encoded dataR07 dataM118
theorem word7_43_ok : gridOK dataR07 dataM118 word7_43 = true := by decide +kernel

@[expose] def word7_44 : List ℕ := eval% encoded dataR07 dataM119
theorem word7_44_ok : gridOK dataR07 dataM119 word7_44 = true := by decide +kernel

@[expose] def word7_45 : List ℕ := eval% encoded dataR07 dataM120
theorem word7_45_ok : gridOK dataR07 dataM120 word7_45 = true := by decide +kernel

@[expose] def word7_46 : List ℕ := eval% encoded dataR07 dataM121
theorem word7_46_ok : gridOK dataR07 dataM121 word7_46 = true := by decide +kernel

@[expose] def word7_47 : List ℕ := eval% encoded dataR07 dataM122
theorem word7_47_ok : gridOK dataR07 dataM122 word7_47 = true := by decide +kernel

@[expose] def word7_48 : List ℕ := eval% encoded dataR07 dataM123
theorem word7_48_ok : gridOK dataR07 dataM123 word7_48 = true := by decide +kernel

@[expose] def word7_49 : List ℕ := eval% encoded dataR07 dataM124
theorem word7_49_ok : gridOK dataR07 dataM124 word7_49 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
