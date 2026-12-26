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

@[expose] def piece4_3a : ℕ := eval% splitWord true false base4_3
theorem eq4_3a : splitWord true false base4_3 = piece4_3a := by decide +kernel
@[expose] def piece4_3aa : ℕ := eval% splitWord true false piece4_3a
theorem eq4_3aa : splitWord true false piece4_3a = piece4_3aa := by decide +kernel
@[expose] def plan4_3aa : Plan := (.branch false (.branch true (.curve 965) (.curve 1075)) (.branch true (.branch false (.curve 1206) (.curve 1324)) (.branch false (.curve 1264) (.curve 1376))))
theorem leaf4_3aa : check false plan4_3aa ⟨283065188352,351583338496,107575508992,116635205632⟩ piece4_3aa = true :=
  by decide +kernel

@[expose] def piece4_3ab : ℕ := eval% splitWord true true piece4_3a
theorem eq4_3ab : splitWord true true piece4_3a = piece4_3ab := by decide +kernel
@[expose] def plan4_3ab : Plan := (.branch false (.branch true (.curve 988) (.curve 1095)) (.curve 683))
theorem leaf4_3ab : check false plan4_3ab ⟨283065188352,351583338496,116635205632,125694902272⟩ piece4_3ab = true :=
  by decide +kernel

@[expose] def plan4_3a : Plan := .branch true plan4_3aa plan4_3ab
theorem leaf4_3a : check false plan4_3a ⟨283065188352,351583338496,107575508992,125694902272⟩ piece4_3a = true :=
  fork_pass (by decide +kernel) eq4_3aa eq4_3ab leaf4_3aa leaf4_3ab

@[expose] def piece4_3b : ℕ := eval% splitWord true true base4_3
theorem eq4_3b : splitWord true true base4_3 = piece4_3b := by decide +kernel
@[expose] def piece4_3ba : ℕ := eval% splitWord true false piece4_3b
theorem eq4_3ba : splitWord true false piece4_3b = piece4_3ba := by decide +kernel
@[expose] def plan4_3ba : Plan := (.branch false (.curve 627) (.curve 675))
theorem leaf4_3ba : check false plan4_3ba ⟨283065188352,351583338496,125694902272,134754598912⟩ piece4_3ba = true :=
  by decide +kernel

@[expose] def piece4_3bb : ℕ := eval% splitWord true true piece4_3b
theorem eq4_3bb : splitWord true true piece4_3b = piece4_3bb := by decide +kernel
@[expose] def piece4_3bba : ℕ := eval% splitWord false false piece4_3bb
theorem eq4_3bba : splitWord false false piece4_3bb = piece4_3bba := by decide +kernel
@[expose] def plan4_3bba : Plan := (.branch true (.curve 997) (.branch false (.branch true (.curve 1734) (.curve 1833)) (.curve 1370)))
theorem leaf4_3bba : check false plan4_3bba ⟨283065188352,317324263424,134754598912,143814295552⟩ piece4_3bba = true :=
  by decide +kernel

@[expose] def piece4_3bbb : ℕ := eval% splitWord false true piece4_3bb
theorem eq4_3bbb : splitWord false true piece4_3bb = piece4_3bbb := by decide +kernel
@[expose] def plan4_3bbb : Plan := (.branch true (.curve 1044) (.branch false (.branch true (.curve 1745) (.curve 1842)) (.curve 1396)))
theorem leaf4_3bbb : check false plan4_3bbb ⟨317324263424,351583338496,134754598912,143814295552⟩ piece4_3bbb = true :=
  by decide +kernel

@[expose] def plan4_3bb : Plan := .branch false plan4_3bba plan4_3bbb
theorem leaf4_3bb : check false plan4_3bb ⟨283065188352,351583338496,134754598912,143814295552⟩ piece4_3bb = true :=
  fork_pass (by decide +kernel) eq4_3bba eq4_3bbb leaf4_3bba leaf4_3bbb

@[expose] def plan4_3b : Plan := .branch true plan4_3ba plan4_3bb
theorem leaf4_3b : check false plan4_3b ⟨283065188352,351583338496,125694902272,143814295552⟩ piece4_3b = true :=
  fork_pass (by decide +kernel) eq4_3ba eq4_3bb leaf4_3ba leaf4_3bb

@[expose] def plan4_3 : Plan := .branch true plan4_3a plan4_3b
theorem leaf4_3 : check false plan4_3 ⟨283065188352,351583338496,107575508992,143814295552⟩ base4_3 = true :=
  fork_pass (by decide +kernel) eq4_3a eq4_3b leaf4_3a leaf4_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
