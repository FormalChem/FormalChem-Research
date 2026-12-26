module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F002
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F002
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece0_9a : ℕ := eval% splitWord true false base0_9
theorem eq0_9a : splitWord true false base0_9 = piece0_9a := by decide +kernel
@[expose] def piece0_9aa : ℕ := eval% splitWord false false piece0_9a
theorem eq0_9aa : splitWord false false piece0_9a = piece0_9aa := by decide +kernel
@[expose] def plan0_9aa : Plan := (.branch true (.branch false (.branch true (.curve 1414) (.curve 1495)) (.curve 889)) (.branch false (.curve 854) (.curve 929)))
theorem leaf0_9aa : check false plan0_9aa ⟨0,35769024512,331383570432,351080022016⟩ piece0_9aa = true :=
  by decide +kernel

@[expose] def piece0_9ab : ℕ := eval% splitWord false true piece0_9a
theorem eq0_9ab : splitWord false true piece0_9a = piece0_9ab := by decide +kernel
@[expose] def plan0_9ab : Plan := (.branch true (.branch false (.curve 830) (.curve 899)) (.curve 782))
theorem leaf0_9ab : check false plan0_9ab ⟨35769024512,71538049024,331383570432,351080022016⟩ piece0_9ab = true :=
  by decide +kernel

@[expose] def plan0_9a : Plan := .branch false plan0_9aa plan0_9ab
theorem leaf0_9a : check false plan0_9a ⟨0,71538049024,331383570432,351080022016⟩ piece0_9a = true :=
  fork_pass (by decide +kernel) eq0_9aa eq0_9ab leaf0_9aa leaf0_9ab

@[expose] def piece0_9b : ℕ := eval% splitWord true true base0_9
theorem eq0_9b : splitWord true true base0_9 = piece0_9b := by decide +kernel
@[expose] def plan0_9b : Plan := (.branch false (.curve 466) (.branch true (.branch false (.curve 833) (.curve 904)) (.curve 786)))
theorem leaf0_9b : check false plan0_9b ⟨0,71538049024,351080022016,370776473600⟩ piece0_9b = true :=
  by decide +kernel

@[expose] def plan0_9 : Plan := .branch true plan0_9a plan0_9b
theorem leaf0_9 : check false plan0_9 ⟨0,71538049024,331383570432,370776473600⟩ base0_9 = true :=
  fork_pass (by decide +kernel) eq0_9a eq0_9b leaf0_9a leaf0_9b

end FormalChemResearch.PerdewSunFx.D128.Replay
