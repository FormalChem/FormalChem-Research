module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F058
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F058
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece7_3a : ℕ := eval% splitWord true false base7_3
theorem eq7_3a : splitWord true false base7_3 = piece7_3a := by decide +kernel
@[expose] def plan7_3a : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.curve 1709) (.curve 1803)) (.curve 1305)) (.curve 1079)) (.curve 665)) (.curve 585))
theorem leaf7_3a : check false plan7_3a ⟨483854909440,547071459328,107575508992,125694902272⟩ piece7_3a = true :=
  by decide +kernel

@[expose] def piece7_3b : ℕ := eval% splitWord true true base7_3
theorem eq7_3b : splitWord true true base7_3 = piece7_3b := by decide +kernel
@[expose] def piece7_3ba : ℕ := eval% splitWord true false piece7_3b
theorem eq7_3ba : splitWord true false piece7_3b = piece7_3ba := by decide +kernel
@[expose] def plan7_3ba : Plan := (.branch false (.curve 629) (.branch true (.curve 1021) (.branch false (.curve 1270) (.branch true (.curve 1788) (.curve 1888)))))
theorem leaf7_3ba : check false plan7_3ba ⟨483854909440,547071459328,125694902272,134754598912⟩ piece7_3ba = true :=
  by decide +kernel

@[expose] def piece7_3bb : ℕ := eval% splitWord true true piece7_3b
theorem eq7_3bb : splitWord true true piece7_3b = piece7_3bb := by decide +kernel
@[expose] def plan7_3bb : Plan := (.branch false (.branch true (.curve 999) (.branch false (.curve 1258) (.curve 1371))) (.curve 693))
theorem leaf7_3bb : check false plan7_3bb ⟨483854909440,547071459328,134754598912,143814295552⟩ piece7_3bb = true :=
  by decide +kernel

@[expose] def plan7_3b : Plan := .branch true plan7_3ba plan7_3bb
theorem leaf7_3b : check false plan7_3b ⟨483854909440,547071459328,125694902272,143814295552⟩ piece7_3b = true :=
  fork_pass (by decide +kernel) eq7_3ba eq7_3bb leaf7_3ba leaf7_3bb

@[expose] def plan7_3 : Plan := .branch true plan7_3a plan7_3b
theorem leaf7_3 : check false plan7_3 ⟨483854909440,547071459328,107575508992,143814295552⟩ base7_3 = true :=
  fork_pass (by decide +kernel) eq7_3a eq7_3b leaf7_3a leaf7_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
