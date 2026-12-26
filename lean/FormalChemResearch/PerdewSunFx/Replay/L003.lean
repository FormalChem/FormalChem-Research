module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public import FormalChemResearch.PerdewSunFx.Replay.Deepaa
public import FormalChemResearch.PerdewSunFx.Replay.Deepaba
public import FormalChemResearch.PerdewSunFx.Replay.Deepabba
public import FormalChemResearch.PerdewSunFx.Replay.Deepabbb
public import FormalChemResearch.PerdewSunFx.Replay.Deepb

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan0_3abb : Plan := .branch false plan0_3abba plan0_3abbb
theorem leaf0_3abb : check false plan0_3abb ⟨0,71538049024,121165053952,125694902272⟩ piece0_3abb = true :=
  fork_pass (by decide +kernel) eq0_3abba eq0_3abbb leaf0_3abba leaf0_3abbb

@[expose] def plan0_3ab : Plan := .branch true plan0_3aba plan0_3abb
theorem leaf0_3ab : check false plan0_3ab ⟨0,71538049024,116635205632,125694902272⟩ piece0_3ab = true :=
  fork_pass (by decide +kernel) eq0_3aba eq0_3abb leaf0_3aba leaf0_3abb

@[expose] def plan0_3a : Plan := .branch true plan0_3aa plan0_3ab
theorem leaf0_3a : check false plan0_3a ⟨0,71538049024,107575508992,125694902272⟩ piece0_3a = true :=
  fork_pass (by decide +kernel) eq0_3aa eq0_3ab leaf0_3aa leaf0_3ab

@[expose] def plan0_3 : Plan := .branch true plan0_3a plan0_3b
theorem leaf0_3 : check false plan0_3 ⟨0,71538049024,107575508992,143814295552⟩ base0_3 = true :=
  fork_pass (by decide +kernel) eq0_3a eq0_3b leaf0_3a leaf0_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
