module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W059
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W059
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base15_13 : ℕ := eval% propose (911069937664, 949187772416) (494726545408, 538414415872) false word15_13
theorem good15_13 : approve (911069937664, 949187772416) (494726545408, 538414415872) false word15_13 base15_13 = true := by decide +kernel

@[expose] def base15_14 : ℕ := eval% propose (911069937664, 949187772416) (538414415872, 583511572480) false word15_14
theorem good15_14 : approve (911069937664, 949187772416) (538414415872, 583511572480) false word15_14 base15_14 = true := by decide +kernel

@[expose] def base15_15 : ℕ := eval% propose (911069937664, 949187772416) (583511572480, 630152232960) false word15_15
theorem good15_15 : approve (911069937664, 949187772416) (583511572480, 630152232960) false word15_15 base15_15 = true := by decide +kernel

@[expose] def base15_16 : ℕ := eval% propose (911069937664, 949187772416) (630152232960, 678604832768) false word15_16
theorem good15_16 : approve (911069937664, 949187772416) (630152232960, 678604832768) false word15_16 base15_16 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
