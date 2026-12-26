module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F074
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F074
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece9_3a : ℕ := eval% splitWord true false base9_3
theorem eq9_3a : splitWord true false base9_3 = piece9_3a := by decide +kernel
@[expose] def piece9_3aa : ℕ := eval% splitWord true false piece9_3a
theorem eq9_3aa : splitWord true false piece9_3a = piece9_3aa := by decide +kernel
@[expose] def piece9_3aaa : ℕ := eval% splitWord false false piece9_3aa
theorem eq9_3aaa : splitWord false false piece9_3aa = piece9_3aaa := by decide +kernel
@[expose] def plan9_3aaa : Plan := (.branch true (.curve 968) (.branch false (.branch true (.curve 1729) (.curve 1824)) (.branch true (.curve 1775) (.curve 1876))))
theorem leaf9_3aaa : check false plan9_3aaa ⟨607939198976,637098000384,107575508992,116635205632⟩ piece9_3aaa = true :=
  by decide +kernel

@[expose] def piece9_3aab : ℕ := eval% splitWord false true piece9_3aa
theorem eq9_3aab : splitWord false true piece9_3aa = piece9_3aab := by decide +kernel
@[expose] def plan9_3aab : Plan := (.branch true (.curve 1012) (.branch false (.branch true (.curve 1737) (.branch false (.branch true (.curve 2390) (.curve 2453)) (.curve 2041))) (.curve 1377)))
theorem leaf9_3aab : check false plan9_3aab ⟨637098000384,666256801792,107575508992,116635205632⟩ piece9_3aab = true :=
  by decide +kernel

@[expose] def plan9_3aa : Plan := .branch false plan9_3aaa plan9_3aab
theorem leaf9_3aa : check false plan9_3aa ⟨607939198976,666256801792,107575508992,116635205632⟩ piece9_3aa = true :=
  fork_pass (by decide +kernel) eq9_3aaa eq9_3aab leaf9_3aaa leaf9_3aab

@[expose] def piece9_3ab : ℕ := eval% splitWord true true piece9_3a
theorem eq9_3ab : splitWord true true piece9_3a = piece9_3ab := by decide +kernel
@[expose] def piece9_3aba : ℕ := eval% splitWord false false piece9_3ab
theorem eq9_3aba : splitWord false false piece9_3ab = piece9_3aba := by decide +kernel
@[expose] def plan9_3aba : Plan := (.branch true (.branch false (.branch true (.curve 1713) (.curve 1808)) (.branch true (.branch false (.curve 1926) (.curve 2000)) (.curve 1856))) (.curve 1098))
theorem leaf9_3aba : check false plan9_3aba ⟨607939198976,637098000384,116635205632,125694902272⟩ piece9_3aba = true :=
  by decide +kernel

@[expose] def piece9_3abb : ℕ := eval% splitWord false true piece9_3ab
theorem eq9_3abb : splitWord false true piece9_3ab = piece9_3abb := by decide +kernel
@[expose] def plan9_3abb : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 2489) (.curve 2527)) (.curve 2430)) (.curve 1983)) (.curve 1816)) (.curve 1337)) (.curve 1150))
theorem leaf9_3abb : check false plan9_3abb ⟨637098000384,666256801792,116635205632,125694902272⟩ piece9_3abb = true :=
  by decide +kernel

@[expose] def plan9_3ab : Plan := .branch false plan9_3aba plan9_3abb
theorem leaf9_3ab : check false plan9_3ab ⟨607939198976,666256801792,116635205632,125694902272⟩ piece9_3ab = true :=
  fork_pass (by decide +kernel) eq9_3aba eq9_3abb leaf9_3aba leaf9_3abb

@[expose] def plan9_3a : Plan := .branch true plan9_3aa plan9_3ab
theorem leaf9_3a : check false plan9_3a ⟨607939198976,666256801792,107575508992,125694902272⟩ piece9_3a = true :=
  fork_pass (by decide +kernel) eq9_3aa eq9_3ab leaf9_3aa leaf9_3ab

@[expose] def piece9_3b : ℕ := eval% splitWord true true base9_3
theorem eq9_3b : splitWord true true base9_3 = piece9_3b := by decide +kernel
@[expose] def plan9_3b : Plan := (.branch true (.branch false (.curve 631) (.curve 678)) (.branch false (.curve 654) (.curve 696)))
theorem leaf9_3b : check false plan9_3b ⟨607939198976,666256801792,125694902272,143814295552⟩ piece9_3b = true :=
  by decide +kernel

@[expose] def plan9_3 : Plan := .branch true plan9_3a plan9_3b
theorem leaf9_3 : check false plan9_3 ⟨607939198976,666256801792,107575508992,143814295552⟩ base9_3 = true :=
  fork_pass (by decide +kernel) eq9_3a eq9_3b leaf9_3a leaf9_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
