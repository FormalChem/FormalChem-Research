module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W023
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W023
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base5_13 : ℕ := eval% propose (351583338496, 418625093632) (494726545408, 538414415872) false word5_13
theorem good5_13 : approve (351583338496, 418625093632) (494726545408, 538414415872) false word5_13 base5_13 = true := by decide +kernel

@[expose] def base5_14 : ℕ := eval% propose (351583338496, 418625093632) (538414415872, 583511572480) false word5_14
theorem good5_14 : approve (351583338496, 418625093632) (538414415872, 583511572480) false word5_14 base5_14 = true := by decide +kernel

@[expose] def base5_15 : ℕ := eval% propose (351583338496, 418625093632) (583511572480, 630152232960) false word5_15
theorem good5_15 : approve (351583338496, 418625093632) (583511572480, 630152232960) false word5_15 base5_15 = true := by decide +kernel

@[expose] def base5_16 : ℕ := eval% propose (351583338496, 418625093632) (630152232960, 678604832768) false word5_16
theorem good5_16 : approve (351583338496, 418625093632) (630152232960, 678604832768) false word5_16 base5_16 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
