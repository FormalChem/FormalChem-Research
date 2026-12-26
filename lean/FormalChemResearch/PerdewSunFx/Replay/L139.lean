module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F087
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F087
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece11_2a : ℕ := eval% splitWord true false base11_2
theorem eq11_2a : splitWord true false base11_2 = piece11_2a := by decide +kernel
@[expose] def plan11_2a : Plan := (.curve 398)
theorem leaf11_2a : check false plan11_2a ⟨721755832320,774167855104,71605157888,89590333440⟩ piece11_2a = true :=
  by decide +kernel

@[expose] def piece11_2b : ℕ := eval% splitWord true true base11_2
theorem eq11_2b : splitWord true true base11_2 = piece11_2b := by decide +kernel
@[expose] def piece11_2ba : ℕ := eval% splitWord true false piece11_2b
theorem eq11_2ba : splitWord true false piece11_2b = piece11_2ba := by decide +kernel
@[expose] def plan11_2ba : Plan := (.branch false (.branch true (.curve 978) (.curve 1089)) (.branch true (.curve 1024) (.branch false (.curve 1274) (.curve 1384))))
theorem leaf11_2ba : check false plan11_2ba ⟨721755832320,774167855104,89590333440,98582921216⟩ piece11_2ba = true :=
  by decide +kernel

@[expose] def piece11_2bb : ℕ := eval% splitWord true true piece11_2b
theorem eq11_2bb : splitWord true true piece11_2b = piece11_2bb := by decide +kernel
@[expose] def plan11_2bb : Plan := (.branch false (.branch true (.curve 1001) (.branch false (.curve 1260) (.curve 1372))) (.branch true (.branch false (.curve 1224) (.curve 1341)) (.curve 1159)))
theorem leaf11_2bb : check false plan11_2bb ⟨721755832320,774167855104,98582921216,107575508992⟩ piece11_2bb = true :=
  by decide +kernel

@[expose] def plan11_2b : Plan := .branch true plan11_2ba plan11_2bb
theorem leaf11_2b : check false plan11_2b ⟨721755832320,774167855104,89590333440,107575508992⟩ piece11_2b = true :=
  fork_pass (by decide +kernel) eq11_2ba eq11_2bb leaf11_2ba leaf11_2bb

@[expose] def plan11_2 : Plan := .branch true plan11_2a plan11_2b
theorem leaf11_2 : check false plan11_2 ⟨721755832320,774167855104,71605157888,107575508992⟩ base11_2 = true :=
  fork_pass (by decide +kernel) eq11_2a eq11_2b leaf11_2a leaf11_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
