module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.R06
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M001
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.R06
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word6_1 : List ℕ := eval% encoded dataR06 dataM001
theorem word6_1_ok : gridOK dataR06 dataM001 word6_1 = true := by decide +kernel

@[expose] def word6_2 : List ℕ := eval% encoded dataR06 dataM002
theorem word6_2_ok : gridOK dataR06 dataM002 word6_2 = true := by decide +kernel

@[expose] def word6_3 : List ℕ := eval% encoded dataR06 dataM003
theorem word6_3_ok : gridOK dataR06 dataM003 word6_3 = true := by decide +kernel

@[expose] def word6_4 : List ℕ := eval% encoded dataR06 dataM004
theorem word6_4_ok : gridOK dataR06 dataM004 word6_4 = true := by decide +kernel

@[expose] def word6_5 : List ℕ := eval% encoded dataR06 dataM005
theorem word6_5_ok : gridOK dataR06 dataM005 word6_5 = true := by decide +kernel

@[expose] def word6_6 : List ℕ := eval% encoded dataR06 dataM006
theorem word6_6_ok : gridOK dataR06 dataM006 word6_6 = true := by decide +kernel

@[expose] def word6_7 : List ℕ := eval% encoded dataR06 dataM007
theorem word6_7_ok : gridOK dataR06 dataM007 word6_7 = true := by decide +kernel

@[expose] def word6_8 : List ℕ := eval% encoded dataR06 dataM008
theorem word6_8_ok : gridOK dataR06 dataM008 word6_8 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
