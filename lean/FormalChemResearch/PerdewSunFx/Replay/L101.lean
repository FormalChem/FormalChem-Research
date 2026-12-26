module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F059
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F059
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece7_4a : ℕ := eval% splitWord true false base7_4
theorem eq7_4a : splitWord true false base7_4 = piece7_4a := by decide +kernel
@[expose] def piece7_4aa : ℕ := eval% splitWord true false piece7_4a
theorem eq7_4aa : splitWord true false piece7_4a = piece7_4aa := by decide +kernel
@[expose] def piece7_4aaa : ℕ := eval% splitWord false false piece7_4aa
theorem eq7_4aaa : splitWord false false piece7_4aa = piece7_4aaa := by decide +kernel
@[expose] def piece7_4aaaa : ℕ := eval% splitWord true false piece7_4aaa
theorem eq7_4aaaa : splitWord true false piece7_4aaa = piece7_4aaaa := by decide +kernel
@[expose] def plan7_4aaaa : Plan := (.branch false (.branch true (.branch false (.curve 1909) (.curve 1979)) (.curve 1804)) (.curve 1306))
theorem leaf7_4aaaa : check false plan7_4aaaa ⟨483854909440,515463184384,143814295552,148386086912⟩ piece7_4aaaa = true :=
  by decide +kernel

@[expose] def piece7_4aaab : ℕ := eval% splitWord true true piece7_4aaa
theorem eq7_4aaab : splitWord true true piece7_4aaa = piece7_4aaab := by decide +kernel
@[expose] def plan7_4aaab : Plan := (.branch false (.curve 1237) (.branch true (.branch false (.curve 1934) (.branch true (.curve 2410) (.branch false (.curve 2519) (.curve 2563)))) (.branch false (.curve 1969) (.curve 2056))))
theorem leaf7_4aaab : check false plan7_4aaab ⟨483854909440,515463184384,148386086912,152957878272⟩ piece7_4aaab = true :=
  by decide +kernel

@[expose] def plan7_4aaa : Plan := .branch true plan7_4aaaa plan7_4aaab
theorem leaf7_4aaa : check false plan7_4aaa ⟨483854909440,515463184384,143814295552,152957878272⟩ piece7_4aaa = true :=
  fork_pass (by decide +kernel) eq7_4aaaa eq7_4aaab leaf7_4aaaa leaf7_4aaab

@[expose] def piece7_4aab : ℕ := eval% splitWord false true piece7_4aa
theorem eq7_4aab : splitWord false true piece7_4aa = piece7_4aab := by decide +kernel
@[expose] def plan7_4aab : Plan := (.branch true (.curve 1009) (.curve 1121))
theorem leaf7_4aab : check false plan7_4aab ⟨515463184384,547071459328,143814295552,152957878272⟩ piece7_4aab = true :=
  by decide +kernel

@[expose] def plan7_4aa : Plan := .branch false plan7_4aaa plan7_4aab
theorem leaf7_4aa : check false plan7_4aa ⟨483854909440,547071459328,143814295552,152957878272⟩ piece7_4aa = true :=
  fork_pass (by decide +kernel) eq7_4aaa eq7_4aab leaf7_4aaa leaf7_4aab

@[expose] def piece7_4ab : ℕ := eval% splitWord true true piece7_4a
theorem eq7_4ab : splitWord true true piece7_4a = piece7_4ab := by decide +kernel
@[expose] def plan7_4ab : Plan := (.curve 586)
theorem leaf7_4ab : check false plan7_4ab ⟨483854909440,547071459328,152957878272,162101460992⟩ piece7_4ab = true :=
  by decide +kernel

@[expose] def plan7_4a : Plan := .branch true plan7_4aa plan7_4ab
theorem leaf7_4a : check false plan7_4a ⟨483854909440,547071459328,143814295552,162101460992⟩ piece7_4a = true :=
  fork_pass (by decide +kernel) eq7_4aa eq7_4ab leaf7_4aa leaf7_4ab

@[expose] def piece7_4b : ℕ := eval% splitWord true true base7_4
theorem eq7_4b : splitWord true true base7_4 = piece7_4b := by decide +kernel
@[expose] def piece7_4ba : ℕ := eval% splitWord false false piece7_4b
theorem eq7_4ba : splitWord false false piece7_4b = piece7_4ba := by decide +kernel
@[expose] def plan7_4ba : Plan := (.branch true (.curve 715) (.branch false (.curve 863) (.curve 936)))
theorem leaf7_4ba : check false plan7_4ba ⟨483854909440,515463184384,162101460992,180388626432⟩ piece7_4ba = true :=
  by decide +kernel

@[expose] def piece7_4bb : ℕ := eval% splitWord false true piece7_4b
theorem eq7_4bb : splitWord false true piece7_4b = piece7_4bb := by decide +kernel
@[expose] def plan7_4bb : Plan := (.branch true (.branch false (.branch true (.curve 1422) (.curve 1504)) (.curve 908)) (.branch false (.curve 868) (.curve 944)))
theorem leaf7_4bb : check false plan7_4bb ⟨515463184384,547071459328,162101460992,180388626432⟩ piece7_4bb = true :=
  by decide +kernel

@[expose] def plan7_4b : Plan := .branch false plan7_4ba plan7_4bb
theorem leaf7_4b : check false plan7_4b ⟨483854909440,547071459328,162101460992,180388626432⟩ piece7_4b = true :=
  fork_pass (by decide +kernel) eq7_4ba eq7_4bb leaf7_4ba leaf7_4bb

@[expose] def plan7_4 : Plan := .branch true plan7_4a plan7_4b
theorem leaf7_4 : check false plan7_4 ⟨483854909440,547071459328,143814295552,180388626432⟩ base7_4 = true :=
  fork_pass (by decide +kernel) eq7_4a eq7_4b leaf7_4a leaf7_4b

end FormalChemResearch.PerdewSunFx.D128.Replay
