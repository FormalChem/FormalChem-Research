module

public import FormalChemResearch.PerdewSunFx.GridWords
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.M010
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.R04
meta import FormalChemResearch.PerdewSunFx.GridWords
meta import FormalChemResearch.PerdewSunFx.Blocks.M004
meta import FormalChemResearch.PerdewSunFx.Blocks.M005
meta import FormalChemResearch.PerdewSunFx.Blocks.M006
meta import FormalChemResearch.PerdewSunFx.Blocks.M007
meta import FormalChemResearch.PerdewSunFx.Blocks.M008
meta import FormalChemResearch.PerdewSunFx.Blocks.M009
meta import FormalChemResearch.PerdewSunFx.Blocks.M010
meta import FormalChemResearch.PerdewSunFx.Blocks.M011
meta import FormalChemResearch.PerdewSunFx.Blocks.R04
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def word4_4 : List ℕ := eval% encoded dataR04 dataM004
theorem word4_4_ok : gridOK dataR04 dataM004 word4_4 = true := by decide +kernel

@[expose] def word4_5 : List ℕ := eval% encoded dataR04 dataM005
theorem word4_5_ok : gridOK dataR04 dataM005 word4_5 = true := by decide +kernel

@[expose] def word4_6 : List ℕ := eval% encoded dataR04 dataM006
theorem word4_6_ok : gridOK dataR04 dataM006 word4_6 = true := by decide +kernel

@[expose] def word4_7 : List ℕ := eval% encoded dataR04 dataM007
theorem word4_7_ok : gridOK dataR04 dataM007 word4_7 = true := by decide +kernel

@[expose] def word4_8 : List ℕ := eval% encoded dataR04 dataM008
theorem word4_8_ok : gridOK dataR04 dataM008 word4_8 = true := by decide +kernel

@[expose] def word4_9 : List ℕ := eval% encoded dataR04 dataM009
theorem word4_9_ok : gridOK dataR04 dataM009 word4_9 = true := by decide +kernel

@[expose] def word4_10 : List ℕ := eval% encoded dataR04 dataM010
theorem word4_10_ok : gridOK dataR04 dataM010 word4_10 = true := by decide +kernel

@[expose] def word4_11 : List ℕ := eval% encoded dataR04 dataM011
theorem word4_11_ok : gridOK dataR04 dataM011 word4_11 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
