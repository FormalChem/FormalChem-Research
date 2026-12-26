module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W018
public import FormalChemResearch.PerdewSunFx.Blocks.W019
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W018
meta import FormalChemResearch.PerdewSunFx.Blocks.W019
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base4_11 : ℕ := eval% propose (283065188352, 351583338496) (411041792000, 452313743360) false word4_11
theorem good4_11 : approve (283065188352, 351583338496) (411041792000, 452313743360) false word4_11 base4_11 = true := by decide +kernel

@[expose] def base4_12 : ℕ := eval% propose (283065188352, 351583338496) (452313743360, 494726545408) false word4_12
theorem good4_12 : approve (283065188352, 351583338496) (452313743360, 494726545408) false word4_12 base4_12 = true := by decide +kernel

@[expose] def base4_13 : ℕ := eval% propose (283065188352, 351583338496) (494726545408, 538414415872) false word4_13
theorem good4_13 : approve (283065188352, 351583338496) (494726545408, 538414415872) false word4_13 base4_13 = true := by decide +kernel

@[expose] def base4_14 : ℕ := eval% propose (283065188352, 351583338496) (538414415872, 583511572480) false word4_14
theorem good4_14 : approve (283065188352, 351583338496) (538414415872, 583511572480) false word4_14 base4_14 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
