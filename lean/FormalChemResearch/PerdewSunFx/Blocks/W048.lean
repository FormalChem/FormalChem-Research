module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R11
public import FormalChemResearch.PerdewSunFx.Blocks.R12
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M022
meta import FormalChemResearch.PerdewSunFx.Blocks.M023
meta import FormalChemResearch.PerdewSunFx.Blocks.M024
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R11
meta import FormalChemResearch.PerdewSunFx.Blocks.R12
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word11_22 : List ℕ := eval% encoded dataR11 dataM022
theorem word11_22_ok : gridOK dataR11 dataM022 word11_22 = true := by decide +kernel

@[expose] def word11_23 : List ℕ := eval% encoded dataR11 dataM023
theorem word11_23_ok : gridOK dataR11 dataM023 word11_23 = true := by decide +kernel

@[expose] def word11_24 : List ℕ := eval% encoded dataR11 dataM024
theorem word11_24_ok : gridOK dataR11 dataM024 word11_24 = true := by decide +kernel

@[expose] def word11_47 : List ℕ := eval% encoded dataR11 dataM122
theorem word11_47_ok : gridOK dataR11 dataM122 word11_47 = true := by decide +kernel

@[expose] def word11_48 : List ℕ := eval% encoded dataR11 dataM123
theorem word11_48_ok : gridOK dataR11 dataM123 word11_48 = true := by decide +kernel

@[expose] def word11_49 : List ℕ := eval% encoded dataR11 dataM124
theorem word11_49_ok : gridOK dataR11 dataM124 word11_49 = true := by decide +kernel

@[expose] def word12_0 : List ℕ := eval% encoded dataR12 dataM000
theorem word12_0_ok : gridOK dataR12 dataM000 word12_0 = true := by decide +kernel

@[expose] def word12_1 : List ℕ := eval% encoded dataR12 dataM001
theorem word12_1_ok : gridOK dataR12 dataM001 word12_1 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
