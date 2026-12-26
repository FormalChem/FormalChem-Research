module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R03
public import FormalChemResearch.PerdewSunFx.Blocks.R04
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R03
meta import FormalChemResearch.PerdewSunFx.Blocks.R04
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word3_46 : List ℕ := eval% encoded dataR03 dataM121
theorem word3_46_ok : gridOK dataR03 dataM121 word3_46 = true := by decide +kernel

@[expose] def word3_47 : List ℕ := eval% encoded dataR03 dataM122
theorem word3_47_ok : gridOK dataR03 dataM122 word3_47 = true := by decide +kernel

@[expose] def word3_48 : List ℕ := eval% encoded dataR03 dataM123
theorem word3_48_ok : gridOK dataR03 dataM123 word3_48 = true := by decide +kernel

@[expose] def word3_49 : List ℕ := eval% encoded dataR03 dataM124
theorem word3_49_ok : gridOK dataR03 dataM124 word3_49 = true := by decide +kernel

@[expose] def word4_0 : List ℕ := eval% encoded dataR04 dataM000
theorem word4_0_ok : gridOK dataR04 dataM000 word4_0 = true := by decide +kernel

@[expose] def word4_1 : List ℕ := eval% encoded dataR04 dataM001
theorem word4_1_ok : gridOK dataR04 dataM001 word4_1 = true := by decide +kernel

@[expose] def word4_2 : List ℕ := eval% encoded dataR04 dataM002
theorem word4_2_ok : gridOK dataR04 dataM002 word4_2 = true := by decide +kernel

@[expose] def word4_3 : List ℕ := eval% encoded dataR04 dataM003
theorem word4_3_ok : gridOK dataR04 dataM003 word4_3 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
