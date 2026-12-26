module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F067
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F067
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece8_4a : ℕ := eval% splitWord true false base8_4
theorem eq8_4a : splitWord true false base8_4 = piece8_4a := by decide +kernel
@[expose] def plan8_4a : Plan := (.branch true (.branch false (.curve 622) (.curve 666)) (.branch false (.branch true (.branch false (.curve 1195) (.curve 1315)) (.curve 1097)) (.curve 685)))
theorem leaf8_4a : check false plan8_4a ⟨547071459328,607939198976,143814295552,162101460992⟩ piece8_4a = true :=
  by decide +kernel

@[expose] def piece8_4b : ℕ := eval% splitWord true true base8_4
theorem eq8_4b : splitWord true true base8_4 = piece8_4b := by decide +kernel
@[expose] def plan8_4b : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 1419) (.curve 1500)) (.curve 896)) (.curve 772)) (.curve 492))
theorem leaf8_4b : check false plan8_4b ⟨547071459328,607939198976,162101460992,180388626432⟩ piece8_4b = true :=
  by decide +kernel

@[expose] def plan8_4 : Plan := .branch true plan8_4a plan8_4b
theorem leaf8_4 : check false plan8_4 ⟨547071459328,607939198976,143814295552,180388626432⟩ base8_4 = true :=
  fork_pass (by decide +kernel) eq8_4a eq8_4b leaf8_4a leaf8_4b

end FormalChemResearch.PerdewSunFx.D128.Replay
