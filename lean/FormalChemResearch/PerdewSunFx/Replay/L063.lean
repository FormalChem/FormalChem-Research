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

@[expose] def piece4_6a : ℕ := eval% splitWord true false base4_6
theorem eq4_6a : splitWord true false base4_6 = piece4_6a := by decide +kernel
@[expose] def piece4_6aa : ℕ := eval% splitWord false false piece4_6a
theorem eq4_6aa : splitWord false false piece4_6a = piece4_6aa := by decide +kernel
@[expose] def plan4_6aa : Plan := (.branch true (.curve 708) (.branch false (.curve 858) (.branch true (.curve 1464) (.curve 1546))))
theorem leaf4_6aa : check false plan4_6aa ⟨283065188352,317324263424,217298501632,236021874688⟩ piece4_6aa = true :=
  by decide +kernel

@[expose] def piece4_6ab : ℕ := eval% splitWord false true piece4_6a
theorem eq4_6ab : splitWord false true piece4_6a = piece4_6ab := by decide +kernel
@[expose] def plan4_6ab : Plan := (.branch true (.branch false (.curve 832) (.curve 901)) (.branch false (.curve 865) (.curve 939)))
theorem leaf4_6ab : check false plan4_6ab ⟨317324263424,351583338496,217298501632,236021874688⟩ piece4_6ab = true :=
  by decide +kernel

@[expose] def plan4_6a : Plan := .branch false plan4_6aa plan4_6ab
theorem leaf4_6a : check false plan4_6a ⟨283065188352,351583338496,217298501632,236021874688⟩ piece4_6a = true :=
  fork_pass (by decide +kernel) eq4_6aa eq4_6ab leaf4_6aa leaf4_6ab

@[expose] def piece4_6b : ℕ := eval% splitWord true true base4_6
theorem eq4_6b : splitWord true true base4_6 = piece4_6b := by decide +kernel
@[expose] def piece4_6ba : ℕ := eval% splitWord false false piece4_6b
theorem eq4_6ba : splitWord false false piece4_6b = piece4_6ba := by decide +kernel
@[expose] def plan4_6ba : Plan := (.branch true (.branch false (.curve 827) (.curve 895)) (.branch false (.branch true (.curve 1438) (.branch false (.branch true (.curve 2087) (.curve 2164)) (.curve 1678))) (.curve 934)))
theorem leaf4_6ba : check false plan4_6ba ⟨283065188352,317324263424,236021874688,254745247744⟩ piece4_6ba = true :=
  by decide +kernel

@[expose] def piece4_6bb : ℕ := eval% splitWord false true piece4_6b
theorem eq4_6bb : splitWord false true piece4_6b = piece4_6bb := by decide +kernel
@[expose] def plan4_6bb : Plan := (.curve 489)
theorem leaf4_6bb : check false plan4_6bb ⟨317324263424,351583338496,236021874688,254745247744⟩ piece4_6bb = true :=
  by decide +kernel

@[expose] def plan4_6b : Plan := .branch false plan4_6ba plan4_6bb
theorem leaf4_6b : check false plan4_6b ⟨283065188352,351583338496,236021874688,254745247744⟩ piece4_6b = true :=
  fork_pass (by decide +kernel) eq4_6ba eq4_6bb leaf4_6ba leaf4_6bb

@[expose] def plan4_6 : Plan := .branch true plan4_6a plan4_6b
theorem leaf4_6 : check false plan4_6 ⟨283065188352,351583338496,217298501632,254745247744⟩ base4_6 = true :=
  fork_pass (by decide +kernel) eq4_6a eq4_6b leaf4_6a leaf4_6b

end FormalChemResearch.PerdewSunFx.D128.Replay
