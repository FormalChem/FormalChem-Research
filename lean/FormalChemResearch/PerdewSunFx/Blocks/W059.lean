module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M013
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.M015
public import FormalChemResearch.PerdewSunFx.Blocks.M016
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.R15
public import FormalChemResearch.PerdewSunFx.Blocks.R16
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M013
meta import FormalChemResearch.PerdewSunFx.Blocks.M014
meta import FormalChemResearch.PerdewSunFx.Blocks.M015
meta import FormalChemResearch.PerdewSunFx.Blocks.M016
meta import FormalChemResearch.PerdewSunFx.Blocks.M017
meta import FormalChemResearch.PerdewSunFx.Blocks.R15
meta import FormalChemResearch.PerdewSunFx.Blocks.R16
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word15_13 : List ℕ := eval% encoded dataR15 dataM013
theorem word15_13_ok : gridOK dataR15 dataM013 word15_13 = true := by decide +kernel

@[expose] def word15_14 : List ℕ := eval% encoded dataR15 dataM014
theorem word15_14_ok : gridOK dataR15 dataM014 word15_14 = true := by decide +kernel

@[expose] def word15_15 : List ℕ := eval% encoded dataR15 dataM015
theorem word15_15_ok : gridOK dataR15 dataM015 word15_15 = true := by decide +kernel

@[expose] def word15_16 : List ℕ := eval% encoded dataR15 dataM016
theorem word15_16_ok : gridOK dataR15 dataM016 word15_16 = true := by decide +kernel

@[expose] def word15_17 : List ℕ := eval% encoded dataR15 dataM017
theorem word15_17_ok : gridOK dataR15 dataM017 word15_17 = true := by decide +kernel

@[expose] def word16_0 : List ℕ := eval% encoded dataR16 dataM000
theorem word16_0_ok : gridOK dataR16 dataM000 word16_0 = true := by decide +kernel

@[expose] def word16_1 : List ℕ := eval% encoded dataR16 dataM001
theorem word16_1_ok : gridOK dataR16 dataM001 word16_1 = true := by decide +kernel

@[expose] def word16_2 : List ℕ := eval% encoded dataR16 dataM002
theorem word16_2_ok : gridOK dataR16 dataM002 word16_2 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
