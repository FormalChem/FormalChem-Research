module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F025
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F025
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece3_3a : ℕ := eval% splitWord true false base3_3
theorem eq3_3a : splitWord true false base3_3 = piece3_3a := by decide +kernel
@[expose] def piece3_3aa : ℕ := eval% splitWord true false piece3_3a
theorem eq3_3aa : splitWord true false piece3_3a = piece3_3aa := by decide +kernel
@[expose] def plan3_3aa : Plan := (.branch false (.branch true (.curve 964) (.branch false (.branch true (.curve 1728) (.curve 1823)) (.curve 1352))) (.curve 660))
theorem leaf3_3aa : check false plan3_3aa ⟨213339078656,283065188352,107575508992,116635205632⟩ piece3_3aa = true :=
  by decide +kernel

@[expose] def piece3_3ab : ℕ := eval% splitWord true true piece3_3a
theorem eq3_3ab : splitWord true true piece3_3a = piece3_3ab := by decide +kernel
@[expose] def plan3_3ab : Plan := (.branch false (.branch true (.curve 987) (.curve 1094)) (.branch true (.curve 1032) (.curve 1142)))
theorem leaf3_3ab : check false plan3_3ab ⟨213339078656,283065188352,116635205632,125694902272⟩ piece3_3ab = true :=
  by decide +kernel

@[expose] def plan3_3a : Plan := .branch true plan3_3aa plan3_3ab
theorem leaf3_3a : check false plan3_3a ⟨213339078656,283065188352,107575508992,125694902272⟩ piece3_3a = true :=
  fork_pass (by decide +kernel) eq3_3aa eq3_3ab leaf3_3aa leaf3_3ab

@[expose] def piece3_3b : ℕ := eval% splitWord true true base3_3
theorem eq3_3b : splitWord true true base3_3 = piece3_3b := by decide +kernel
@[expose] def plan3_3b : Plan := (.branch true (.branch false (.curve 626) (.curve 672)) (.curve 596))
theorem leaf3_3b : check false plan3_3b ⟨213339078656,283065188352,125694902272,143814295552⟩ piece3_3b = true :=
  by decide +kernel

@[expose] def plan3_3 : Plan := .branch true plan3_3a plan3_3b
theorem leaf3_3 : check false plan3_3 ⟨213339078656,283065188352,107575508992,143814295552⟩ base3_3 = true :=
  fork_pass (by decide +kernel) eq3_3a eq3_3b leaf3_3a leaf3_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
