module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W051
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W051
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base12_21 : ℕ := eval% propose (774167855104, 823358652416) (894896701440, 956032876544) false word12_21
theorem good12_21 : approve (774167855104, 823358652416) (894896701440, 956032876544) false word12_21 base12_21 = true := by decide +kernel

@[expose] def base12_22 : ℕ := eval% propose (774167855104, 823358652416) (956032876544, 1020725821440) false word12_22
theorem good12_22 : approve (774167855104, 823358652416) (956032876544, 1020725821440) false word12_22 base12_22 = true := by decide +kernel

@[expose] def base12_23 : ℕ := eval% propose (774167855104, 823358652416) (1020725821440, 1089445298176) false word12_23
theorem good12_23 : approve (774167855104, 823358652416) (1020725821440, 1089445298176) false word12_23 base12_23 = true := by decide +kernel

@[expose] def base12_24 : ℕ := eval% propose (774167855104, 823358652416) (1089445298176, 1099511627776) false word12_24
theorem good12_24 : approve (774167855104, 823358652416) (1089445298176, 1099511627776) false word12_24 base12_24 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
