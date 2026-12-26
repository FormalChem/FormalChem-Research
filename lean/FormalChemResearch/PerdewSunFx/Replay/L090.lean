module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F051
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F051
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece6_5a : ℕ := eval% splitWord true false base6_5
theorem eq6_5a : splitWord true false base6_5 = piece6_5a := by decide +kernel
@[expose] def plan6_5a : Plan := (.branch false (.branch true (.curve 709) (.curve 763)) (.branch true (.curve 725) (.branch false (.curve 866) (.curve 940))))
theorem leaf6_5a : check false plan6_5a ⟨418625093632,483854909440,180388626432,198843564032⟩ piece6_5a = true :=
  by decide +kernel

@[expose] def piece6_5b : ℕ := eval% splitWord true true base6_5
theorem eq6_5b : splitWord true true base6_5 = piece6_5b := by decide +kernel
@[expose] def piece6_5ba : ℕ := eval% splitWord false false piece6_5b
theorem eq6_5ba : splitWord false false piece6_5b = piece6_5ba := by decide +kernel
@[expose] def piece6_5baa : ℕ := eval% splitWord true false piece6_5ba
theorem eq6_5baa : splitWord true false piece6_5ba = piece6_5baa := by decide +kernel
@[expose] def piece6_5baaa : ℕ := eval% splitWord false false piece6_5baa
theorem eq6_5baaa : splitWord false false piece6_5baa = piece6_5baaa := by decide +kernel
@[expose] def plan6_5baaa : Plan := (.branch true (.curve 1418) (.curve 1499))
theorem leaf6_5baaa : check false plan6_5baaa ⟨418625093632,434932547584,198843564032,208071032832⟩ piece6_5baaa = true :=
  by decide +kernel

@[expose] def piece6_5baab : ℕ := eval% splitWord false true piece6_5baa
theorem eq6_5baab : splitWord false true piece6_5baa = piece6_5baab := by decide +kernel
@[expose] def plan6_5baab : Plan := (.branch true (.curve 1451) (.branch false (.branch true (.branch false (.curve 2232) (.branch true (.curve 2619) (.curve 2685))) (.curve 2171)) (.curve 1685)))
theorem leaf6_5baab : check false plan6_5baab ⟨434932547584,451240001536,198843564032,208071032832⟩ piece6_5baab = true :=
  by decide +kernel

@[expose] def plan6_5baa : Plan := .branch false plan6_5baaa plan6_5baab
theorem leaf6_5baa : check false plan6_5baa ⟨418625093632,451240001536,198843564032,208071032832⟩ piece6_5baa = true :=
  fork_pass (by decide +kernel) eq6_5baaa eq6_5baab leaf6_5baaa leaf6_5baab

@[expose] def piece6_5bab : ℕ := eval% splitWord true true piece6_5ba
theorem eq6_5bab : splitWord true true piece6_5ba = piece6_5bab := by decide +kernel
@[expose] def plan6_5bab : Plan := (.curve 771)
theorem leaf6_5bab : check false plan6_5bab ⟨418625093632,451240001536,208071032832,217298501632⟩ piece6_5bab = true :=
  by decide +kernel

@[expose] def plan6_5ba : Plan := .branch true plan6_5baa plan6_5bab
theorem leaf6_5ba : check false plan6_5ba ⟨418625093632,451240001536,198843564032,217298501632⟩ piece6_5ba = true :=
  fork_pass (by decide +kernel) eq6_5baa eq6_5bab leaf6_5baa leaf6_5bab

@[expose] def piece6_5bb : ℕ := eval% splitWord false true piece6_5b
theorem eq6_5bb : splitWord false true piece6_5b = piece6_5bb := by decide +kernel
@[expose] def plan6_5bb : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 2223) (.curve 2288)) (.curve 2142)) (.curve 1638)) (.curve 1503)) (.curve 907)) (.curve 790))
theorem leaf6_5bb : check false plan6_5bb ⟨451240001536,483854909440,198843564032,217298501632⟩ piece6_5bb = true :=
  by decide +kernel

@[expose] def plan6_5b : Plan := .branch false plan6_5ba plan6_5bb
theorem leaf6_5b : check false plan6_5b ⟨418625093632,483854909440,198843564032,217298501632⟩ piece6_5b = true :=
  fork_pass (by decide +kernel) eq6_5ba eq6_5bb leaf6_5ba leaf6_5bb

@[expose] def plan6_5 : Plan := .branch true plan6_5a plan6_5b
theorem leaf6_5 : check false plan6_5 ⟨418625093632,483854909440,180388626432,217298501632⟩ base6_5 = true :=
  fork_pass (by decide +kernel) eq6_5a eq6_5b leaf6_5a leaf6_5b

end FormalChemResearch.PerdewSunFx.D128.Replay
