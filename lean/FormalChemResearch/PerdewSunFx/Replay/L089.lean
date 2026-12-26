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

@[expose] def piece6_4a : ℕ := eval% splitWord true false base6_4
theorem eq6_4a : splitWord true false base6_4 = piece6_4a := by decide +kernel
@[expose] def piece6_4aa : ℕ := eval% splitWord true false piece6_4a
theorem eq6_4aa : splitWord true false piece6_4a = piece6_4aa := by decide +kernel
@[expose] def plan6_4aa : Plan := (.branch false (.curve 620) (.branch true (.curve 1008) (.curve 1120)))
theorem leaf6_4aa : check false plan6_4aa ⟨418625093632,483854909440,143814295552,152957878272⟩ piece6_4aa = true :=
  by decide +kernel

@[expose] def piece6_4ab : ℕ := eval% splitWord true true piece6_4a
theorem eq6_4ab : splitWord true true piece6_4a = piece6_4ab := by decide +kernel
@[expose] def plan6_4ab : Plan := (.branch false (.branch true (.branch false (.curve 1194) (.curve 1314)) (.branch false (.branch true (.curve 1733) (.curve 1832)) (.curve 1366))) (.branch true (.curve 1037) (.curve 1147)))
theorem leaf6_4ab : check false plan6_4ab ⟨418625093632,483854909440,152957878272,162101460992⟩ piece6_4ab = true :=
  by decide +kernel

@[expose] def plan6_4a : Plan := .branch true plan6_4aa plan6_4ab
theorem leaf6_4a : check false plan6_4a ⟨418625093632,483854909440,143814295552,162101460992⟩ piece6_4a = true :=
  fork_pass (by decide +kernel) eq6_4aa eq6_4ab leaf6_4aa leaf6_4ab

@[expose] def piece6_4b : ℕ := eval% splitWord true true base6_4
theorem eq6_4b : splitWord true true base6_4 = piece6_4b := by decide +kernel
@[expose] def piece6_4ba : ℕ := eval% splitWord true false piece6_4b
theorem eq6_4ba : splitWord true false piece6_4b = piece6_4ba := by decide +kernel
@[expose] def plan6_4ba : Plan := (.branch false (.branch true (.curve 976) (.branch false (.branch true (.curve 1731) (.curve 1827)) (.curve 1361))) (.branch true (.branch false (.curve 1210) (.curve 1330)) (.curve 1131)))
theorem leaf6_4ba : check false plan6_4ba ⟨418625093632,483854909440,162101460992,171245043712⟩ piece6_4ba = true :=
  by decide +kernel

@[expose] def piece6_4bb : ℕ := eval% splitWord true true piece6_4b
theorem eq6_4bb : splitWord true true piece6_4b = piece6_4bb := by decide +kernel
@[expose] def plan6_4bb : Plan := (.branch false (.curve 652) (.curve 692))
theorem leaf6_4bb : check false plan6_4bb ⟨418625093632,483854909440,171245043712,180388626432⟩ piece6_4bb = true :=
  by decide +kernel

@[expose] def plan6_4b : Plan := .branch true plan6_4ba plan6_4bb
theorem leaf6_4b : check false plan6_4b ⟨418625093632,483854909440,162101460992,180388626432⟩ piece6_4b = true :=
  fork_pass (by decide +kernel) eq6_4ba eq6_4bb leaf6_4ba leaf6_4bb

@[expose] def plan6_4 : Plan := .branch true plan6_4a plan6_4b
theorem leaf6_4 : check false plan6_4 ⟨418625093632,483854909440,143814295552,180388626432⟩ base6_4 = true :=
  fork_pass (by decide +kernel) eq6_4a eq6_4b leaf6_4a leaf6_4b

end FormalChemResearch.PerdewSunFx.D128.Replay
