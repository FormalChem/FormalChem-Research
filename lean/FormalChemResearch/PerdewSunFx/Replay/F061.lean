module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W031
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W031
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base7_12 : ℕ := eval% propose (483854909440, 547071459328) (452313743360, 494726545408) false word7_12
theorem good7_12 : approve (483854909440, 547071459328) (452313743360, 494726545408) false word7_12 base7_12 = true := by decide +kernel

@[expose] def base7_13 : ℕ := eval% propose (483854909440, 547071459328) (494726545408, 538414415872) false word7_13
theorem good7_13 : approve (483854909440, 547071459328) (494726545408, 538414415872) false word7_13 base7_13 = true := by decide +kernel

@[expose] def base7_14 : ℕ := eval% propose (483854909440, 547071459328) (538414415872, 583511572480) false word7_14
theorem good7_14 : approve (483854909440, 547071459328) (538414415872, 583511572480) false word7_14 base7_14 = true := by decide +kernel

@[expose] def base7_15 : ℕ := eval% propose (483854909440, 547071459328) (583511572480, 630152232960) false word7_15
theorem good7_15 : approve (483854909440, 547071459328) (583511572480, 630152232960) false word7_15 base7_15 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
