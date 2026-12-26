module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.R05
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.R05
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word5_2 : List ℕ := eval% encoded dataR05 dataM002
theorem word5_2_ok : gridOK dataR05 dataM002 word5_2 = true := by decide +kernel

@[expose] def word5_3 : List ℕ := eval% encoded dataR05 dataM003
theorem word5_3_ok : gridOK dataR05 dataM003 word5_3 = true := by decide +kernel

@[expose] def word5_4 : List ℕ := eval% encoded dataR05 dataM004
theorem word5_4_ok : gridOK dataR05 dataM004 word5_4 = true := by decide +kernel

@[expose] def word5_5 : List ℕ := eval% encoded dataR05 dataM005
theorem word5_5_ok : gridOK dataR05 dataM005 word5_5 = true := by decide +kernel

@[expose] def word5_6 : List ℕ := eval% encoded dataR05 dataM006
theorem word5_6_ok : gridOK dataR05 dataM006 word5_6 = true := by decide +kernel

@[expose] def word5_7 : List ℕ := eval% encoded dataR05 dataM007
theorem word5_7_ok : gridOK dataR05 dataM007 word5_7 = true := by decide +kernel

@[expose] def word5_8 : List ℕ := eval% encoded dataR05 dataM008
theorem word5_8_ok : gridOK dataR05 dataM008 word5_8 = true := by decide +kernel

@[expose] def word5_9 : List ℕ := eval% encoded dataR05 dataM009
theorem word5_9_ok : gridOK dataR05 dataM009 word5_9 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
