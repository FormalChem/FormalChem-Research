module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F026
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F026
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece3_7a : ℕ := eval% splitWord true false base3_7
theorem eq3_7a : splitWord true false base3_7 = piece3_7a := by decide +kernel
@[expose] def piece3_7aa : ℕ := eval% splitWord false false piece3_7a
theorem eq3_7aa : splitWord false false piece3_7a = piece3_7aa := by decide +kernel
@[expose] def plan3_7aa : Plan := (.branch true (.curve 707) (.branch false (.curve 857) (.branch true (.branch false (.curve 1597) (.branch true (.branch false (.curve 2243) (.curve 2317)) (.curve 2187))) (.curve 1545))))
theorem leaf3_7aa : check false plan3_7aa ⟨213339078656,248202133504,254745247744,273737056256⟩ piece3_7aa = true :=
  by decide +kernel

@[expose] def piece3_7ab : ℕ := eval% splitWord false true piece3_7a
theorem eq3_7ab : splitWord false true piece3_7a = piece3_7ab := by decide +kernel
@[expose] def plan3_7ab : Plan := (.branch true (.branch false (.branch true (.curve 1420) (.branch false (.branch true (.curve 2083) (.curve 2161)) (.curve 1673))) (.curve 900)) (.curve 784))
theorem leaf3_7ab : check false plan3_7ab ⟨248202133504,283065188352,254745247744,273737056256⟩ piece3_7ab = true :=
  by decide +kernel

@[expose] def plan3_7a : Plan := .branch false plan3_7aa plan3_7ab
theorem leaf3_7a : check false plan3_7a ⟨213339078656,283065188352,254745247744,273737056256⟩ piece3_7a = true :=
  fork_pass (by decide +kernel) eq3_7aa eq3_7ab leaf3_7aa leaf3_7ab

@[expose] def piece3_7b : ℕ := eval% splitWord true true base3_7
theorem eq3_7b : splitWord true true base3_7 = piece3_7b := by decide +kernel
@[expose] def plan3_7b : Plan := (.curve 421)
theorem leaf3_7b : check false plan3_7b ⟨213339078656,283065188352,273737056256,292728864768⟩ piece3_7b = true :=
  by decide +kernel

@[expose] def plan3_7 : Plan := .branch true plan3_7a plan3_7b
theorem leaf3_7 : check false plan3_7 ⟨213339078656,283065188352,254745247744,292728864768⟩ base3_7 = true :=
  fork_pass (by decide +kernel) eq3_7a eq3_7b leaf3_7a leaf3_7b

end FormalChemResearch.PerdewSunFx.D128.Replay
