module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R02
public import FormalChemResearch.PerdewSunFx.Blocks.R03
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M123
meta import FormalChemResearch.PerdewSunFx.Blocks.M124
meta import FormalChemResearch.PerdewSunFx.Blocks.R02
meta import FormalChemResearch.PerdewSunFx.Blocks.R03
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word2_48 : List ℕ := eval% encoded dataR02 dataM123
theorem word2_48_ok : gridOK dataR02 dataM123 word2_48 = true := by decide +kernel

@[expose] def word2_49 : List ℕ := eval% encoded dataR02 dataM124
theorem word2_49_ok : gridOK dataR02 dataM124 word2_49 = true := by decide +kernel

@[expose] def word3_0 : List ℕ := eval% encoded dataR03 dataM000
theorem word3_0_ok : gridOK dataR03 dataM000 word3_0 = true := by decide +kernel

@[expose] def word3_1 : List ℕ := eval% encoded dataR03 dataM001
theorem word3_1_ok : gridOK dataR03 dataM001 word3_1 = true := by decide +kernel

@[expose] def word3_2 : List ℕ := eval% encoded dataR03 dataM002
theorem word3_2_ok : gridOK dataR03 dataM002 word3_2 = true := by decide +kernel

@[expose] def word3_3 : List ℕ := eval% encoded dataR03 dataM003
theorem word3_3_ok : gridOK dataR03 dataM003 word3_3 = true := by decide +kernel

@[expose] def word3_4 : List ℕ := eval% encoded dataR03 dataM004
theorem word3_4_ok : gridOK dataR03 dataM004 word3_4 = true := by decide +kernel

@[expose] def word3_5 : List ℕ := eval% encoded dataR03 dataM005
theorem word3_5_ok : gridOK dataR03 dataM005 word3_5 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
