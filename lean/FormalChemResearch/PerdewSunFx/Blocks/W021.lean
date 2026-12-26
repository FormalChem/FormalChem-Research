module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R04
public import FormalChemResearch.PerdewSunFx.Blocks.R05
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M119
meta import FormalChemResearch.PerdewSunFx.Blocks.M120
meta import FormalChemResearch.PerdewSunFx.Blocks.M121
meta import FormalChemResearch.PerdewSunFx.Blocks.M122
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R04
meta import FormalChemResearch.PerdewSunFx.Blocks.R05
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word4_44 : List ℕ := eval% encoded dataR04 dataM119
theorem word4_44_ok : gridOK dataR04 dataM119 word4_44 = true := by decide +kernel

@[expose] def word4_45 : List ℕ := eval% encoded dataR04 dataM120
theorem word4_45_ok : gridOK dataR04 dataM120 word4_45 = true := by decide +kernel

@[expose] def word4_46 : List ℕ := eval% encoded dataR04 dataM121
theorem word4_46_ok : gridOK dataR04 dataM121 word4_46 = true := by decide +kernel

@[expose] def word4_47 : List ℕ := eval% encoded dataR04 dataM122
theorem word4_47_ok : gridOK dataR04 dataM122 word4_47 = true := by decide +kernel

@[expose] def word4_48 : List ℕ := eval% encoded dataR04 dataM123
theorem word4_48_ok : gridOK dataR04 dataM123 word4_48 = true := by decide +kernel

@[expose] def word4_49 : List ℕ := eval% encoded dataR04 dataM124
theorem word4_49_ok : gridOK dataR04 dataM124 word4_49 = true := by decide +kernel

@[expose] def word5_0 : List ℕ := eval% encoded dataR05 dataM000
theorem word5_0_ok : gridOK dataR05 dataM000 word5_0 = true := by decide +kernel

@[expose] def word5_1 : List ℕ := eval% encoded dataR05 dataM001
theorem word5_1_ok : gridOK dataR05 dataM001 word5_1 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
