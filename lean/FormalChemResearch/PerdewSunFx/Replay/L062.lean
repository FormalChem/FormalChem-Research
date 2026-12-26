module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F034
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F034
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece4_5a : ℕ := eval% splitWord true false base4_5
theorem eq4_5a : splitWord true false base4_5 = piece4_5a := by decide +kernel
@[expose] def piece4_5aa : ℕ := eval% splitWord true false piece4_5a
theorem eq4_5aa : splitWord true false piece4_5a = piece4_5aa := by decide +kernel
@[expose] def plan4_5aa : Plan := (.branch false (.curve 619) (.branch true (.branch false (.curve 1207) (.curve 1325)) (.curve 1118)))
theorem leaf4_5aa : check false plan4_5aa ⟨283065188352,351583338496,180388626432,189616095232⟩ piece4_5aa = true :=
  by decide +kernel

@[expose] def piece4_5ab : ℕ := eval% splitWord true true piece4_5a
theorem eq4_5ab : splitWord true true piece4_5a = piece4_5ab := by decide +kernel
@[expose] def plan4_5ab : Plan := (.branch false (.branch true (.curve 989) (.branch false (.curve 1250) (.curve 1365))) (.branch true (.curve 1034) (.curve 1144)))
theorem leaf4_5ab : check false plan4_5ab ⟨283065188352,351583338496,189616095232,198843564032⟩ piece4_5ab = true :=
  by decide +kernel

@[expose] def plan4_5a : Plan := .branch true plan4_5aa plan4_5ab
theorem leaf4_5a : check false plan4_5a ⟨283065188352,351583338496,180388626432,198843564032⟩ piece4_5a = true :=
  fork_pass (by decide +kernel) eq4_5aa eq4_5ab leaf4_5aa leaf4_5ab

@[expose] def piece4_5b : ℕ := eval% splitWord true true base4_5
theorem eq4_5b : splitWord true true base4_5 = piece4_5b := by decide +kernel
@[expose] def piece4_5ba : ℕ := eval% splitWord true false piece4_5b
theorem eq4_5ba : splitWord true false piece4_5b = piece4_5ba := by decide +kernel
@[expose] def plan4_5ba : Plan := (.branch false (.branch true (.branch false (.curve 1185) (.branch true (.curve 1754) (.curve 1850))) (.curve 1086)) (.branch true (.curve 1018) (.branch false (.curve 1268) (.curve 1380))))
theorem leaf4_5ba : check false plan4_5ba ⟨283065188352,351583338496,198843564032,208071032832⟩ piece4_5ba = true :=
  by decide +kernel

@[expose] def piece4_5bb : ℕ := eval% splitWord true true piece4_5b
theorem eq4_5bb : splitWord true true piece4_5b = piece4_5bb := by decide +kernel
@[expose] def plan4_5bb : Plan := (.curve 600)
theorem leaf4_5bb : check false plan4_5bb ⟨283065188352,351583338496,208071032832,217298501632⟩ piece4_5bb = true :=
  by decide +kernel

@[expose] def plan4_5b : Plan := .branch true plan4_5ba plan4_5bb
theorem leaf4_5b : check false plan4_5b ⟨283065188352,351583338496,198843564032,217298501632⟩ piece4_5b = true :=
  fork_pass (by decide +kernel) eq4_5ba eq4_5bb leaf4_5ba leaf4_5bb

@[expose] def plan4_5 : Plan := .branch true plan4_5a plan4_5b
theorem leaf4_5 : check false plan4_5 ⟨283065188352,351583338496,180388626432,217298501632⟩ base4_5 = true :=
  fork_pass (by decide +kernel) eq4_5a eq4_5b leaf4_5a leaf4_5b

end FormalChemResearch.PerdewSunFx.D128.Replay
