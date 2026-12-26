module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W006
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W006
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base1_11 : ℕ := eval% propose (71538049024, 142740553728) (411041792000, 452313743360) false word1_11
theorem good1_11 : approve (71538049024, 142740553728) (411041792000, 452313743360) false word1_11 base1_11 = true := by decide +kernel

@[expose] def base1_12 : ℕ := eval% propose (71538049024, 142740553728) (452313743360, 494726545408) false word1_12
theorem good1_12 : approve (71538049024, 142740553728) (452313743360, 494726545408) false word1_12 base1_12 = true := by decide +kernel

@[expose] def base1_13 : ℕ := eval% propose (71538049024, 142740553728) (494726545408, 538414415872) false word1_13
theorem good1_13 : approve (71538049024, 142740553728) (494726545408, 538414415872) false word1_13 base1_13 = true := by decide +kernel

@[expose] def base1_14 : ℕ := eval% propose (71538049024, 142740553728) (538414415872, 583511572480) false word1_14
theorem good1_14 : approve (71538049024, 142740553728) (538414415872, 583511572480) false word1_14 base1_14 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
