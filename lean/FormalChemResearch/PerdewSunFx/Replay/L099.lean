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

@[expose] def piece7_2a : ℕ := eval% splitWord true false base7_2
theorem eq7_2a : splitWord true false base7_2 = piece7_2a := by decide +kernel
@[expose] def plan7_2a : Plan := (.branch true (.curve 521) (.branch false (.branch true (.curve 990) (.curve 1096)) (.branch true (.curve 1038) (.curve 1148))))
theorem leaf7_2a : check false plan7_2a ⟨483854909440,547071459328,71605157888,89590333440⟩ piece7_2a = true :=
  by decide +kernel

@[expose] def piece7_2b : ℕ := eval% splitWord true true base7_2
theorem eq7_2b : splitWord true true base7_2 = piece7_2b := by decide +kernel
@[expose] def piece7_2ba : ℕ := eval% splitWord true false piece7_2b
theorem eq7_2ba : splitWord true false piece7_2b = piece7_2ba := by decide +kernel
@[expose] def plan7_2ba : Plan := (.branch false (.curve 628) (.curve 676))
theorem leaf7_2ba : check false plan7_2ba ⟨483854909440,547071459328,89590333440,98582921216⟩ piece7_2ba = true :=
  by decide +kernel

@[expose] def piece7_2bb : ℕ := eval% splitWord true true piece7_2b
theorem eq7_2bb : splitWord true true piece7_2b = piece7_2bb := by decide +kernel
@[expose] def plan7_2bb : Plan := (.branch false (.branch true (.curve 998) (.branch false (.curve 1257) (.branch true (.curve 1784) (.branch false (.curve 1975) (.curve 2060))))) (.branch true (.curve 1047) (.curve 1156)))
theorem leaf7_2bb : check false plan7_2bb ⟨483854909440,547071459328,98582921216,107575508992⟩ piece7_2bb = true :=
  by decide +kernel

@[expose] def plan7_2b : Plan := .branch true plan7_2ba plan7_2bb
theorem leaf7_2b : check false plan7_2b ⟨483854909440,547071459328,89590333440,107575508992⟩ piece7_2b = true :=
  fork_pass (by decide +kernel) eq7_2ba eq7_2bb leaf7_2ba leaf7_2bb

@[expose] def plan7_2 : Plan := .branch true plan7_2a plan7_2b
theorem leaf7_2 : check false plan7_2 ⟨483854909440,547071459328,71605157888,107575508992⟩ base7_2 = true :=
  fork_pass (by decide +kernel) eq7_2a eq7_2b leaf7_2a leaf7_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
