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

@[expose] def piece7_1a : ℕ := eval% splitWord true false base7_1
theorem eq7_1a : splitWord true false base7_1 = piece7_1a := by decide +kernel
@[expose] def plan7_1a : Plan := (.branch true (.curve 520) (.branch true (.branch false (.branch true (.branch false (.branch true (.curve 2071) (.curve 2146)) (.curve 1645)) (.curve 1514)) (.curve 926)) (.curve 814)))
theorem leaf7_1a : check false plan7_1a ⟨483854909440,547071459328,35769024512,53687091200⟩ piece7_1a = true :=
  by decide +kernel

@[expose] def piece7_1b : ℕ := eval% splitWord true true base7_1
theorem eq7_1b : splitWord true true base7_1 = piece7_1b := by decide +kernel
@[expose] def piece7_1ba : ℕ := eval% splitWord true false piece7_1b
theorem eq7_1ba : splitWord true false piece7_1b = piece7_1ba := by decide +kernel
@[expose] def plan7_1ba : Plan := (.curve 535)
theorem leaf7_1ba : check false plan7_1ba ⟨483854909440,547071459328,53687091200,62646124544⟩ piece7_1ba = true :=
  by decide +kernel

@[expose] def piece7_1bb : ℕ := eval% splitWord true true piece7_1b
theorem eq7_1bb : splitWord true true piece7_1b = piece7_1bb := by decide +kernel
@[expose] def piece7_1bba : ℕ := eval% splitWord true false piece7_1bb
theorem eq7_1bba : splitWord true false piece7_1bb = piece7_1bba := by decide +kernel
@[expose] def plan7_1bba : Plan := (.curve 754)
theorem leaf7_1bba : check false plan7_1bba ⟨483854909440,547071459328,62646124544,67125641216⟩ piece7_1bba = true :=
  by decide +kernel

@[expose] def piece7_1bbb : ℕ := eval% splitWord true true piece7_1bb
theorem eq7_1bbb : splitWord true true piece7_1bb = piece7_1bbb := by decide +kernel
@[expose] def piece7_1bbba : ℕ := eval% splitWord false false piece7_1bbb
theorem eq7_1bbba : splitWord false false piece7_1bbb = piece7_1bbba := by decide +kernel
@[expose] def plan7_1bbba : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.curve 2575) (.branch false (.curve 2741) (.curve 2802))) (.curve 2294)) (.curve 2150)) (.curve 1656)) (.curve 1529))
theorem leaf7_1bbba : check false plan7_1bbba ⟨483854909440,515463184384,67125641216,71605157888⟩ piece7_1bbba = true :=
  by decide +kernel

@[expose] def piece7_1bbbb : ℕ := eval% splitWord false true piece7_1bbb
theorem eq7_1bbbb : splitWord false true piece7_1bbb = piece7_1bbbb := by decide +kernel
@[expose] def plan7_1bbbb : Plan := (.curve 958)
theorem leaf7_1bbbb : check false plan7_1bbbb ⟨515463184384,547071459328,67125641216,71605157888⟩ piece7_1bbbb = true :=
  by decide +kernel

@[expose] def plan7_1bbb : Plan := .branch false plan7_1bbba plan7_1bbbb
theorem leaf7_1bbb : check false plan7_1bbb ⟨483854909440,547071459328,67125641216,71605157888⟩ piece7_1bbb = true :=
  fork_pass (by decide +kernel) eq7_1bbba eq7_1bbbb leaf7_1bbba leaf7_1bbbb

@[expose] def plan7_1bb : Plan := .branch true plan7_1bba plan7_1bbb
theorem leaf7_1bb : check false plan7_1bb ⟨483854909440,547071459328,62646124544,71605157888⟩ piece7_1bb = true :=
  fork_pass (by decide +kernel) eq7_1bba eq7_1bbb leaf7_1bba leaf7_1bbb

@[expose] def plan7_1b : Plan := .branch true plan7_1ba plan7_1bb
theorem leaf7_1b : check false plan7_1b ⟨483854909440,547071459328,53687091200,71605157888⟩ piece7_1b = true :=
  fork_pass (by decide +kernel) eq7_1ba eq7_1bb leaf7_1ba leaf7_1bb

@[expose] def plan7_1 : Plan := .branch true plan7_1a plan7_1b
theorem leaf7_1 : check false plan7_1 ⟨483854909440,547071459328,35769024512,71605157888⟩ base7_1 = true :=
  fork_pass (by decide +kernel) eq7_1a eq7_1b leaf7_1a leaf7_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
