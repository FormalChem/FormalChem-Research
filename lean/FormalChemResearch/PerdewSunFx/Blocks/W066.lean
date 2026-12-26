module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.R20
meta import FormalChemResearch.PerdewSunFx.Blocks.R21
meta import FormalChemResearch.PerdewSunFx.Blocks.R22
meta import FormalChemResearch.PerdewSunFx.Blocks.R23
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word20_4 : List ℕ := eval% encoded dataR20 dataM004
theorem word20_4_ok : gridOK dataR20 dataM004 word20_4 = true := by decide +kernel

@[expose] def word21_0 : List ℕ := eval% encoded dataR21 dataM000
theorem word21_0_ok : gridOK dataR21 dataM000 word21_0 = true := by decide +kernel

@[expose] def word21_1 : List ℕ := eval% encoded dataR21 dataM001
theorem word21_1_ok : gridOK dataR21 dataM001 word21_1 = true := by decide +kernel

@[expose] def word21_2 : List ℕ := eval% encoded dataR21 dataM002
theorem word21_2_ok : gridOK dataR21 dataM002 word21_2 = true := by decide +kernel

@[expose] def word22_0 : List ℕ := eval% encoded dataR22 dataM000
theorem word22_0_ok : gridOK dataR22 dataM000 word22_0 = true := by decide +kernel

@[expose] def word23_0 : List ℕ := eval% encoded dataR23 dataM000
theorem word23_0_ok : gridOK dataR23 dataM000 word23_0 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
