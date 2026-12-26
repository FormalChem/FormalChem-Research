module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W050
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W050
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base12_13 : ℕ := eval% propose (774167855104, 823358652416) (494726545408, 538414415872) false word12_13
theorem good12_13 : approve (774167855104, 823358652416) (494726545408, 538414415872) false word12_13 base12_13 = true := by decide +kernel

@[expose] def base12_14 : ℕ := eval% propose (774167855104, 823358652416) (538414415872, 583511572480) false word12_14
theorem good12_14 : approve (774167855104, 823358652416) (538414415872, 583511572480) false word12_14 base12_14 = true := by decide +kernel

@[expose] def base12_15 : ℕ := eval% propose (774167855104, 823358652416) (583511572480, 630152232960) false word12_15
theorem good12_15 : approve (774167855104, 823358652416) (583511572480, 630152232960) false word12_15 base12_15 = true := by decide +kernel

@[expose] def base12_16 : ℕ := eval% propose (774167855104, 823358652416) (630152232960, 678604832768) false word12_16
theorem good12_16 : approve (774167855104, 823358652416) (630152232960, 678604832768) false word12_16 base12_16 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
