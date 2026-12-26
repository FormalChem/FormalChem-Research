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

@[expose] def piece8_3a : ℕ := eval% splitWord true false base8_3
theorem eq8_3a : splitWord true false base8_3 = piece8_3a := by decide +kernel
@[expose] def plan8_3a : Plan := (.branch true (.branch false (.curve 621) (.branch true (.curve 1010) (.curve 1122))) (.branch false (.curve 645) (.branch true (.branch false (.curve 1217) (.curve 1336)) (.curve 1149))))
theorem leaf8_3a : check false plan8_3a ⟨547071459328,607939198976,107575508992,125694902272⟩ piece8_3a = true :=
  by decide +kernel

@[expose] def piece8_3b : ℕ := eval% splitWord true true base8_3
theorem eq8_3b : splitWord true true base8_3 = piece8_3b := by decide +kernel
@[expose] def piece8_3ba : ℕ := eval% splitWord true false piece8_3b
theorem eq8_3ba : splitWord true false piece8_3b = piece8_3ba := by decide +kernel
@[expose] def piece8_3baa : ℕ := eval% splitWord false false piece8_3ba
theorem eq8_3baa : splitWord false false piece8_3ba = piece8_3baa := by decide +kernel
@[expose] def piece8_3baaa : ℕ := eval% splitWord true false piece8_3baa
theorem eq8_3baaa : splitWord true false piece8_3baa = piece8_3baaa := by decide +kernel
@[expose] def plan8_3baaa : Plan := (.branch false (.curve 1189) (.curve 1312))
theorem leaf8_3baaa : check false plan8_3baaa ⟨547071459328,577505329152,125694902272,130224750592⟩ piece8_3baaa = true :=
  by decide +kernel

@[expose] def piece8_3baab : ℕ := eval% splitWord true true piece8_3baa
theorem eq8_3baab : splitWord true true piece8_3baa = piece8_3baab := by decide +kernel
@[expose] def piece8_3baaba : ℕ := eval% splitWord false false piece8_3baab
theorem eq8_3baaba : splitWord false false piece8_3baab = piece8_3baaba := by decide +kernel
@[expose] def plan8_3baaba : Plan := (.branch true (.branch false (.curve 1920) (.curve 1987)) (.curve 1828))
theorem leaf8_3baaba : check false plan8_3baaba ⟨547071459328,562288394240,130224750592,134754598912⟩ piece8_3baaba = true :=
  by decide +kernel

@[expose] def piece8_3baabb : ℕ := eval% splitWord false true piece8_3baab
theorem eq8_3baabb : splitWord false true piece8_3baab = piece8_3baabb := by decide +kernel
@[expose] def plan8_3baabb : Plan := (.branch true (.curve 1777) (.branch false (.curve 1972) (.branch true (.curve 2421) (.branch false (.curve 2524) (.curve 2568)))))
theorem leaf8_3baabb : check false plan8_3baabb ⟨562288394240,577505329152,130224750592,134754598912⟩ piece8_3baabb = true :=
  by decide +kernel

@[expose] def plan8_3baab : Plan := .branch false plan8_3baaba plan8_3baabb
theorem leaf8_3baab : check false plan8_3baab ⟨547071459328,577505329152,130224750592,134754598912⟩ piece8_3baab = true :=
  fork_pass (by decide +kernel) eq8_3baaba eq8_3baabb leaf8_3baaba leaf8_3baabb

@[expose] def plan8_3baa : Plan := .branch true plan8_3baaa plan8_3baab
theorem leaf8_3baa : check false plan8_3baa ⟨547071459328,577505329152,125694902272,134754598912⟩ piece8_3baa = true :=
  fork_pass (by decide +kernel) eq8_3baaa eq8_3baab leaf8_3baaa leaf8_3baab

@[expose] def piece8_3bab : ℕ := eval% splitWord false true piece8_3ba
theorem eq8_3bab : splitWord false true piece8_3ba = piece8_3bab := by decide +kernel
@[expose] def plan8_3bab : Plan := (.branch true (.curve 1022) (.branch false (.curve 1272) (.curve 1383)))
theorem leaf8_3bab : check false plan8_3bab ⟨577505329152,607939198976,125694902272,134754598912⟩ piece8_3bab = true :=
  by decide +kernel

@[expose] def plan8_3ba : Plan := .branch false plan8_3baa plan8_3bab
theorem leaf8_3ba : check false plan8_3ba ⟨547071459328,607939198976,125694902272,134754598912⟩ piece8_3ba = true :=
  fork_pass (by decide +kernel) eq8_3baa eq8_3bab leaf8_3baa leaf8_3bab

@[expose] def piece8_3bb : ℕ := eval% splitWord true true piece8_3b
theorem eq8_3bb : splitWord true true piece8_3b = piece8_3bb := by decide +kernel
@[expose] def plan8_3bb : Plan := (.branch false (.branch true (.branch false (.curve 1200) (.branch true (.branch false (.curve 1929) (.curve 2003)) (.curve 1861))) (.curve 1108)) (.curve 695))
theorem leaf8_3bb : check false plan8_3bb ⟨547071459328,607939198976,134754598912,143814295552⟩ piece8_3bb = true :=
  by decide +kernel

@[expose] def plan8_3b : Plan := .branch true plan8_3ba plan8_3bb
theorem leaf8_3b : check false plan8_3b ⟨547071459328,607939198976,125694902272,143814295552⟩ piece8_3b = true :=
  fork_pass (by decide +kernel) eq8_3ba eq8_3bb leaf8_3ba leaf8_3bb

@[expose] def plan8_3 : Plan := .branch true plan8_3a plan8_3b
theorem leaf8_3 : check false plan8_3 ⟨547071459328,607939198976,107575508992,143814295552⟩ base8_3 = true :=
  fork_pass (by decide +kernel) eq8_3a eq8_3b leaf8_3a leaf8_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
