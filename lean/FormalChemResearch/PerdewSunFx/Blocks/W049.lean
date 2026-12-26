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
public import FormalChemResearch.PerdewSunFx.Blocks.R12
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M002
meta import FormalChemResearch.PerdewSunFx.Blocks.M003
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.R12
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word12_2 : List ℕ := eval% encoded dataR12 dataM002
theorem word12_2_ok : gridOK dataR12 dataM002 word12_2 = true := by decide +kernel

@[expose] def word12_3 : List ℕ := eval% encoded dataR12 dataM003
theorem word12_3_ok : gridOK dataR12 dataM003 word12_3 = true := by decide +kernel

@[expose] def word12_4 : List ℕ := eval% encoded dataR12 dataM004
theorem word12_4_ok : gridOK dataR12 dataM004 word12_4 = true := by decide +kernel

@[expose] def word12_5 : List ℕ := eval% encoded dataR12 dataM005
theorem word12_5_ok : gridOK dataR12 dataM005 word12_5 = true := by decide +kernel

@[expose] def word12_6 : List ℕ := eval% encoded dataR12 dataM006
theorem word12_6_ok : gridOK dataR12 dataM006 word12_6 = true := by decide +kernel

@[expose] def word12_7 : List ℕ := eval% encoded dataR12 dataM007
theorem word12_7_ok : gridOK dataR12 dataM007 word12_7 = true := by decide +kernel

@[expose] def word12_8 : List ℕ := eval% encoded dataR12 dataM008
theorem word12_8_ok : gridOK dataR12 dataM008 word12_8 = true := by decide +kernel

@[expose] def word12_9 : List ℕ := eval% encoded dataR12 dataM009
theorem word12_9_ok : gridOK dataR12 dataM009 word12_9 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
