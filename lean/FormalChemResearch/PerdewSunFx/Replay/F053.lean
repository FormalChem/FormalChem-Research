module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W027
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W027
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base6_12 : ℕ := eval% propose (418625093632, 483854909440) (452313743360, 494726545408) false word6_12
theorem good6_12 : approve (418625093632, 483854909440) (452313743360, 494726545408) false word6_12 base6_12 = true := by decide +kernel

@[expose] def base6_13 : ℕ := eval% propose (418625093632, 483854909440) (494726545408, 538414415872) false word6_13
theorem good6_13 : approve (418625093632, 483854909440) (494726545408, 538414415872) false word6_13 base6_13 = true := by decide +kernel

@[expose] def base6_14 : ℕ := eval% propose (418625093632, 483854909440) (538414415872, 583511572480) false word6_14
theorem good6_14 : approve (418625093632, 483854909440) (538414415872, 583511572480) false word6_14 base6_14 = true := by decide +kernel

@[expose] def base6_15 : ℕ := eval% propose (418625093632, 483854909440) (583511572480, 630152232960) false word6_15
theorem good6_15 : approve (418625093632, 483854909440) (583511572480, 630152232960) false word6_15 base6_15 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
