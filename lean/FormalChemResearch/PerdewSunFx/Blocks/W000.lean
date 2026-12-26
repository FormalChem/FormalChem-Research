module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M000
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word0_0 : List ℕ := eval% encoded dataR00 dataM000
theorem word0_0_ok : gridOK dataR00 dataM000 word0_0 = true := by decide +kernel

@[expose] def word0_1 : List ℕ := eval% encoded dataR00 dataM001
theorem word0_1_ok : gridOK dataR00 dataM001 word0_1 = true := by decide +kernel

@[expose] def word0_2 : List ℕ := eval% encoded dataR00 dataM002
theorem word0_2_ok : gridOK dataR00 dataM002 word0_2 = true := by decide +kernel

@[expose] def word0_3 : List ℕ := eval% encoded dataR00 dataM003
theorem word0_3_ok : gridOK dataR00 dataM003 word0_3 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
