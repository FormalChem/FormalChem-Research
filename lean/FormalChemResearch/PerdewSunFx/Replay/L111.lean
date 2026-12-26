module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F066
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F066
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece8_2a : ℕ := eval% splitWord true false base8_2
theorem eq8_2a : splitWord true false base8_2 = piece8_2a := by decide +kernel
@[expose] def plan8_2a : Plan := (.branch true (.branch true (.branch false (.curve 839) (.curve 912)) (.curve 798)) (.branch false (.curve 644) (.branch true (.curve 1039) (.branch false (.curve 1276) (.curve 1390)))))
theorem leaf8_2a : check false plan8_2a ⟨547071459328,607939198976,71605157888,89590333440⟩ piece8_2a = true :=
  by decide +kernel

@[expose] def piece8_2b : ℕ := eval% splitWord true true base8_2
theorem eq8_2b : splitWord true true base8_2 = piece8_2b := by decide +kernel
@[expose] def piece8_2ba : ℕ := eval% splitWord true false piece8_2b
theorem eq8_2ba : splitWord true false piece8_2b = piece8_2ba := by decide +kernel
@[expose] def piece8_2baa : ℕ := eval% splitWord false false piece8_2ba
theorem eq8_2baa : splitWord false false piece8_2ba = piece8_2baa := by decide +kernel
@[expose] def plan8_2baa : Plan := (.branch true (.branch false (.curve 1188) (.branch true (.curve 1755) (.curve 1851))) (.curve 1088))
theorem leaf8_2baa : check false plan8_2baa ⟨547071459328,577505329152,89590333440,98582921216⟩ piece8_2baa = true :=
  by decide +kernel

@[expose] def piece8_2bab : ℕ := eval% splitWord false true piece8_2ba
theorem eq8_2bab : splitWord false true piece8_2ba = piece8_2bab := by decide +kernel
@[expose] def piece8_2baba : ℕ := eval% splitWord true false piece8_2bab
theorem eq8_2baba : splitWord true false piece8_2bab = piece8_2baba := by decide +kernel
@[expose] def piece8_2babaa : ℕ := eval% splitWord false false piece8_2baba
theorem eq8_2babaa : splitWord false false piece8_2baba = piece8_2babaa := by decide +kernel
@[expose] def plan8_2babaa : Plan := (.branch true (.branch false (.curve 1913) (.branch true (.curve 2406) (.branch false (.curve 2516) (.curve 2561)))) (.branch false (.branch true (.curve 2388) (.curve 2449)) (.curve 2031)))
theorem leaf8_2babaa : check false plan8_2babaa ⟨577505329152,592722264064,89590333440,94086627328⟩ piece8_2babaa = true :=
  by decide +kernel

@[expose] def piece8_2babab : ℕ := eval% splitWord false true piece8_2baba
theorem eq8_2babab : splitWord false true piece8_2baba = piece8_2babab := by decide +kernel
@[expose] def plan8_2babab : Plan := (.branch true (.branch false (.curve 1930) (.curve 2004)) (.branch false (.branch true (.curve 2395) (.branch false (.curve 2513) (.curve 2558))) (.curve 2051)))
theorem leaf8_2babab : check false plan8_2babab ⟨592722264064,607939198976,89590333440,94086627328⟩ piece8_2babab = true :=
  by decide +kernel

@[expose] def plan8_2baba : Plan := .branch false plan8_2babaa plan8_2babab
theorem leaf8_2baba : check false plan8_2baba ⟨577505329152,607939198976,89590333440,94086627328⟩ piece8_2baba = true :=
  fork_pass (by decide +kernel) eq8_2babaa eq8_2babab leaf8_2babaa leaf8_2babab

@[expose] def piece8_2babb : ℕ := eval% splitWord true true piece8_2bab
theorem eq8_2babb : splitWord true true piece8_2bab = piece8_2babb := by decide +kernel
@[expose] def plan8_2babb : Plan := (.branch false (.curve 1271) (.curve 1382))
theorem leaf8_2babb : check false plan8_2babb ⟨577505329152,607939198976,94086627328,98582921216⟩ piece8_2babb = true :=
  by decide +kernel

@[expose] def plan8_2bab : Plan := .branch true plan8_2baba plan8_2babb
theorem leaf8_2bab : check false plan8_2bab ⟨577505329152,607939198976,89590333440,98582921216⟩ piece8_2bab = true :=
  fork_pass (by decide +kernel) eq8_2baba eq8_2babb leaf8_2baba leaf8_2babb

@[expose] def plan8_2ba : Plan := .branch false plan8_2baa plan8_2bab
theorem leaf8_2ba : check false plan8_2ba ⟨547071459328,607939198976,89590333440,98582921216⟩ piece8_2ba = true :=
  fork_pass (by decide +kernel) eq8_2baa eq8_2bab leaf8_2baa leaf8_2bab

@[expose] def piece8_2bb : ℕ := eval% splitWord true true piece8_2b
theorem eq8_2bb : splitWord true true piece8_2b = piece8_2bb := by decide +kernel
@[expose] def plan8_2bb : Plan := (.branch false (.branch true (.curve 1000) (.curve 1107)) (.curve 694))
theorem leaf8_2bb : check false plan8_2bb ⟨547071459328,607939198976,98582921216,107575508992⟩ piece8_2bb = true :=
  by decide +kernel

@[expose] def plan8_2b : Plan := .branch true plan8_2ba plan8_2bb
theorem leaf8_2b : check false plan8_2b ⟨547071459328,607939198976,89590333440,107575508992⟩ piece8_2b = true :=
  fork_pass (by decide +kernel) eq8_2ba eq8_2bb leaf8_2ba leaf8_2bb

@[expose] def plan8_2 : Plan := .branch true plan8_2a plan8_2b
theorem leaf8_2 : check false plan8_2 ⟨547071459328,607939198976,71605157888,107575508992⟩ base8_2 = true :=
  fork_pass (by decide +kernel) eq8_2a eq8_2b leaf8_2a leaf8_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
