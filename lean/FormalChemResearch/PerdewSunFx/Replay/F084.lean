module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W043
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W043
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base10_14 : ℕ := eval% propose (666256801792, 721755832320) (538414415872, 583511572480) false word10_14
theorem good10_14 : approve (666256801792, 721755832320) (538414415872, 583511572480) false word10_14 base10_14 = true := by decide +kernel

@[expose] def base10_15 : ℕ := eval% propose (666256801792, 721755832320) (583511572480, 630152232960) false word10_15
theorem good10_15 : approve (666256801792, 721755832320) (583511572480, 630152232960) false word10_15 base10_15 = true := by decide +kernel

@[expose] def base10_16 : ℕ := eval% propose (666256801792, 721755832320) (630152232960, 678604832768) false word10_16
theorem good10_16 : approve (666256801792, 721755832320) (630152232960, 678604832768) false word10_16 base10_16 = true := by decide +kernel

@[expose] def base10_17 : ℕ := eval% propose (666256801792, 721755832320) (678604832768, 729070698496) false word10_17
theorem good10_17 : approve (666256801792, 721755832320) (678604832768, 729070698496) false word10_17 base10_17 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
