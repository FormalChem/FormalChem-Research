module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W056
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W056
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base14_14 : ℕ := eval% propose (869059788800, 911069937664) (538414415872, 583511572480) false word14_14
theorem good14_14 : approve (869059788800, 911069937664) (538414415872, 583511572480) false word14_14 base14_14 = true := by decide +kernel

@[expose] def base14_15 : ℕ := eval% propose (869059788800, 911069937664) (583511572480, 630152232960) false word14_15
theorem good14_15 : approve (869059788800, 911069937664) (583511572480, 630152232960) false word14_15 base14_15 = true := by decide +kernel

@[expose] def base14_16 : ℕ := eval% propose (869059788800, 911069937664) (630152232960, 678604832768) false word14_16
theorem good14_16 : approve (869059788800, 911069937664) (630152232960, 678604832768) false word14_16 base14_16 = true := by decide +kernel

@[expose] def base14_17 : ℕ := eval% propose (869059788800, 911069937664) (678604832768, 729070698496) false word14_17
theorem good14_17 : approve (869059788800, 911069937664) (678604832768, 729070698496) false word14_17 base14_17 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
