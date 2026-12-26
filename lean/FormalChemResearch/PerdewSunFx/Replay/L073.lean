module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F042
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F042
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece5_2a : ℕ := eval% splitWord true false base5_2
theorem eq5_2a : splitWord true false base5_2 = piece5_2a := by decide +kernel
@[expose] def piece5_2aa : ℕ := eval% splitWord true false piece5_2a
theorem eq5_2aa : splitWord true false piece5_2a = piece5_2aa := by decide +kernel
@[expose] def piece5_2aaa : ℕ := eval% splitWord true false piece5_2aa
theorem eq5_2aaa : splitWord true false piece5_2aa = piece5_2aaa := by decide +kernel
@[expose] def plan5_2aaa : Plan := (.curve 735)
theorem leaf5_2aaa : check false plan5_2aaa ⟨351583338496,418625093632,71605157888,76101451776⟩ piece5_2aaa = true :=
  by decide +kernel

@[expose] def piece5_2aab : ℕ := eval% splitWord true true piece5_2aa
theorem eq5_2aab : splitWord true true piece5_2aa = piece5_2aab := by decide +kernel
@[expose] def piece5_2aaba : ℕ := eval% splitWord false false piece5_2aab
theorem eq5_2aaba : splitWord false false piece5_2aab = piece5_2aaba := by decide +kernel
@[expose] def piece5_2aabaa : ℕ := eval% splitWord true false piece5_2aaba
theorem eq5_2aabaa : splitWord true false piece5_2aaba = piece5_2aabaa := by decide +kernel
@[expose] def plan5_2aabaa : Plan := (.curve 1444)
theorem leaf5_2aabaa : check false plan5_2aabaa ⟨351583338496,385104216064,76101451776,78349598720⟩ piece5_2aabaa = true :=
  by decide +kernel

@[expose] def piece5_2aabab : ℕ := eval% splitWord true true piece5_2aaba
theorem eq5_2aabab : splitWord true true piece5_2aaba = piece5_2aabab := by decide +kernel
@[expose] def piece5_2aababa : ℕ := eval% splitWord false false piece5_2aabab
theorem eq5_2aababa : splitWord false false piece5_2aabab = piece5_2aababa := by decide +kernel
@[expose] def plan5_2aababa : Plan := (.curve 1618)
theorem leaf5_2aababa : check false plan5_2aababa ⟨351583338496,368343777280,78349598720,80597745664⟩ piece5_2aababa = true :=
  by decide +kernel

@[expose] def piece5_2aababb : ℕ := eval% splitWord false true piece5_2aabab
theorem eq5_2aababb : splitWord false true piece5_2aabab = piece5_2aababb := by decide +kernel
@[expose] def piece5_2aababba : ℕ := eval% splitWord true false piece5_2aababb
theorem eq5_2aababba : splitWord true false piece5_2aababb = piece5_2aababba := by decide +kernel
@[expose] def plan5_2aababba : Plan := (.branch false (.curve 2248) (.curve 2326))
theorem leaf5_2aababba : check false plan5_2aababba ⟨368343777280,385104216064,78349598720,79473672192⟩ piece5_2aababba = true :=
  by decide +kernel

@[expose] def piece5_2aababbb : ℕ := eval% splitWord true true piece5_2aababb
theorem eq5_2aababbb : splitWord true true piece5_2aababb = piece5_2aababbb := by decide +kernel
@[expose] def piece5_2aababbba : ℕ := eval% splitWord false false piece5_2aababbb
theorem eq5_2aababbba : splitWord false false piece5_2aababbb = piece5_2aababbba := by decide +kernel
@[expose] def plan5_2aababbba : Plan := (.branch true (.branch false (.curve 2726) (.curve 2783)) (.branch false (.branch true (.curve 2948) (.curve 3023)) (.branch true (.branch false (.curve 3108) (.curve 3164)) (.curve 3059))))
theorem leaf5_2aababbba : check false plan5_2aababbba ⟨368343777280,376723996672,79473672192,80597745664⟩ piece5_2aababbba = true :=
  by decide +kernel

@[expose] def piece5_2aababbbb : ℕ := eval% splitWord false true piece5_2aababbb
theorem eq5_2aababbbb : splitWord false true piece5_2aababbb = piece5_2aababbbb := by decide +kernel
@[expose] def plan5_2aababbbb : Plan := (.branch true (.branch false (.curve 2736) (.curve 2796)) (.curve 2704))
theorem leaf5_2aababbbb : check false plan5_2aababbbb ⟨376723996672,385104216064,79473672192,80597745664⟩ piece5_2aababbbb = true :=
  by decide +kernel

@[expose] def plan5_2aababbb : Plan := .branch false plan5_2aababbba plan5_2aababbbb
theorem leaf5_2aababbb : check false plan5_2aababbb ⟨368343777280,385104216064,79473672192,80597745664⟩ piece5_2aababbb = true :=
  fork_pass (by decide +kernel) eq5_2aababbba eq5_2aababbbb leaf5_2aababbba leaf5_2aababbbb

@[expose] def plan5_2aababb : Plan := .branch true plan5_2aababba plan5_2aababbb
theorem leaf5_2aababb : check false plan5_2aababb ⟨368343777280,385104216064,78349598720,80597745664⟩ piece5_2aababb = true :=
  fork_pass (by decide +kernel) eq5_2aababba eq5_2aababbb leaf5_2aababba leaf5_2aababbb

@[expose] def plan5_2aabab : Plan := .branch false plan5_2aababa plan5_2aababb
theorem leaf5_2aabab : check false plan5_2aabab ⟨351583338496,385104216064,78349598720,80597745664⟩ piece5_2aabab = true :=
  fork_pass (by decide +kernel) eq5_2aababa eq5_2aababb leaf5_2aababa leaf5_2aababb

@[expose] def plan5_2aaba : Plan := .branch true plan5_2aabaa plan5_2aabab
theorem leaf5_2aaba : check false plan5_2aaba ⟨351583338496,385104216064,76101451776,80597745664⟩ piece5_2aaba = true :=
  fork_pass (by decide +kernel) eq5_2aabaa eq5_2aabab leaf5_2aabaa leaf5_2aabab

@[expose] def piece5_2aabb : ℕ := eval% splitWord false true piece5_2aab
theorem eq5_2aabb : splitWord false true piece5_2aab = piece5_2aabb := by decide +kernel
@[expose] def plan5_2aabb : Plan := (.branch true (.branch false (.curve 1600) (.curve 1669)) (.branch false (.branch true (.branch false (.branch true (.curve 2581) (.curve 2650)) (.curve 2309)) (.curve 2176)) (.curve 1695)))
theorem leaf5_2aabb : check false plan5_2aabb ⟨385104216064,418625093632,76101451776,80597745664⟩ piece5_2aabb = true :=
  by decide +kernel

@[expose] def plan5_2aab : Plan := .branch false plan5_2aaba plan5_2aabb
theorem leaf5_2aab : check false plan5_2aab ⟨351583338496,418625093632,76101451776,80597745664⟩ piece5_2aab = true :=
  fork_pass (by decide +kernel) eq5_2aaba eq5_2aabb leaf5_2aaba leaf5_2aabb

@[expose] def plan5_2aa : Plan := .branch true plan5_2aaa plan5_2aab
theorem leaf5_2aa : check false plan5_2aa ⟨351583338496,418625093632,71605157888,80597745664⟩ piece5_2aa = true :=
  fork_pass (by decide +kernel) eq5_2aaa eq5_2aab leaf5_2aaa leaf5_2aab

@[expose] def piece5_2ab : ℕ := eval% splitWord true true piece5_2a
theorem eq5_2ab : splitWord true true piece5_2a = piece5_2ab := by decide +kernel
@[expose] def piece5_2aba : ℕ := eval% splitWord true false piece5_2ab
theorem eq5_2aba : splitWord true false piece5_2ab = piece5_2aba := by decide +kernel
@[expose] def piece5_2abaa : ℕ := eval% splitWord false false piece5_2aba
theorem eq5_2abaa : splitWord false false piece5_2aba = piece5_2abaa := by decide +kernel
@[expose] def piece5_2abaaa : ℕ := eval% splitWord true false piece5_2abaa
theorem eq5_2abaaa : splitWord true false piece5_2abaa = piece5_2abaaa := by decide +kernel
@[expose] def piece5_2abaaaa : ℕ := eval% splitWord false false piece5_2abaaa
theorem eq5_2abaaaa : splitWord false false piece5_2abaaa = piece5_2abaaaa := by decide +kernel
@[expose] def piece5_2abaaaaa : ℕ := eval% splitWord true false piece5_2abaaaa
theorem eq5_2abaaaaa : splitWord true false piece5_2abaaaa = piece5_2abaaaaa := by decide +kernel
@[expose] def piece5_2abaaaaaa : ℕ := eval% splitWord false false piece5_2abaaaaa
theorem eq5_2abaaaaaa : splitWord false false piece5_2abaaaaa = piece5_2abaaaaaa := by decide +kernel
@[expose] def plan5_2abaaaaaa : Plan := (.branch true (.curve 2572) (.curve 2645))
theorem leaf5_2abaaaaaa : check false plan5_2abaaaaaa ⟨351583338496,359963557888,80597745664,81721819136⟩ piece5_2abaaaaaa = true :=
  by decide +kernel

@[expose] def piece5_2abaaaaab : ℕ := eval% splitWord false true piece5_2abaaaaa
theorem eq5_2abaaaaab : splitWord false true piece5_2abaaaaa = piece5_2abaaaaab := by decide +kernel
@[expose] def piece5_2abaaaaaba : ℕ := eval% splitWord true false piece5_2abaaaaab
theorem eq5_2abaaaaaba : splitWord true false piece5_2abaaaaab = piece5_2abaaaaaba := by decide +kernel
@[expose] def plan5_2abaaaaaba : Plan := (.branch false (.curve 2727) (.branch true (.branch false (.curve 3099) (.curve 3155)) (.branch false (.curve 3124) (.curve 3186))))
theorem leaf5_2abaaaaaba : check false plan5_2abaaaaaba ⟨359963557888,368343777280,80597745664,81159782400⟩ piece5_2abaaaaaba = true :=
  by decide +kernel

@[expose] def piece5_2abaaaaabb : ℕ := eval% splitWord true true piece5_2abaaaaab
theorem eq5_2abaaaaabb : splitWord true true piece5_2abaaaaab = piece5_2abaaaaabb := by decide +kernel
@[expose] def plan5_2abaaaaabb : Plan := (.branch false (.branch true (.curve 2950) (.branch false (.curve 3118) (.curve 3177))) (.curve 2820))
theorem leaf5_2abaaaaabb : check false plan5_2abaaaaabb ⟨359963557888,368343777280,81159782400,81721819136⟩ piece5_2abaaaaabb = true :=
  by decide +kernel

@[expose] def plan5_2abaaaaab : Plan := .branch true plan5_2abaaaaaba plan5_2abaaaaabb
theorem leaf5_2abaaaaab : check false plan5_2abaaaaab ⟨359963557888,368343777280,80597745664,81721819136⟩ piece5_2abaaaaab = true :=
  fork_pass (by decide +kernel) eq5_2abaaaaaba eq5_2abaaaaabb leaf5_2abaaaaaba leaf5_2abaaaaabb

@[expose] def plan5_2abaaaaa : Plan := .branch false plan5_2abaaaaaa plan5_2abaaaaab
theorem leaf5_2abaaaaa : check false plan5_2abaaaaa ⟨351583338496,368343777280,80597745664,81721819136⟩ piece5_2abaaaaa = true :=
  fork_pass (by decide +kernel) eq5_2abaaaaaa eq5_2abaaaaab leaf5_2abaaaaaa leaf5_2abaaaaab

@[expose] def piece5_2abaaaab : ℕ := eval% splitWord true true piece5_2abaaaa
theorem eq5_2abaaaab : splitWord true true piece5_2abaaaa = piece5_2abaaaab := by decide +kernel
@[expose] def plan5_2abaaaab : Plan := (.branch false (.branch true (.curve 2591) (.curve 2667)) (.curve 2338))
theorem leaf5_2abaaaab : check false plan5_2abaaaab ⟨351583338496,368343777280,81721819136,82845892608⟩ piece5_2abaaaab = true :=
  by decide +kernel

@[expose] def plan5_2abaaaa : Plan := .branch true plan5_2abaaaaa plan5_2abaaaab
theorem leaf5_2abaaaa : check false plan5_2abaaaa ⟨351583338496,368343777280,80597745664,82845892608⟩ piece5_2abaaaa = true :=
  fork_pass (by decide +kernel) eq5_2abaaaaa eq5_2abaaaab leaf5_2abaaaaa leaf5_2abaaaab

@[expose] def piece5_2abaaab : ℕ := eval% splitWord false true piece5_2abaaa
theorem eq5_2abaaab : splitWord false true piece5_2abaaa = piece5_2abaaab := by decide +kernel
@[expose] def plan5_2abaaab : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 3077) (.curve 3132)) (.curve 2993)) (.curve 2771)) (.curve 2652)) (.curve 2313)) (.curve 2180))
theorem leaf5_2abaaab : check false plan5_2abaaab ⟨368343777280,385104216064,80597745664,82845892608⟩ piece5_2abaaab = true :=
  by decide +kernel

@[expose] def plan5_2abaaa : Plan := .branch false plan5_2abaaaa plan5_2abaaab
theorem leaf5_2abaaa : check false plan5_2abaaa ⟨351583338496,385104216064,80597745664,82845892608⟩ piece5_2abaaa = true :=
  fork_pass (by decide +kernel) eq5_2abaaaa eq5_2abaaab leaf5_2abaaaa leaf5_2abaaab

@[expose] def piece5_2abaab : ℕ := eval% splitWord true true piece5_2abaa
theorem eq5_2abaab : splitWord true true piece5_2abaa = piece5_2abaab := by decide +kernel
@[expose] def plan5_2abaab : Plan := (.curve 1513)
theorem leaf5_2abaab : check false plan5_2abaab ⟨351583338496,385104216064,82845892608,85094039552⟩ piece5_2abaab = true :=
  by decide +kernel

@[expose] def plan5_2abaa : Plan := .branch true plan5_2abaaa plan5_2abaab
theorem leaf5_2abaa : check false plan5_2abaa ⟨351583338496,385104216064,80597745664,85094039552⟩ piece5_2abaa = true :=
  fork_pass (by decide +kernel) eq5_2abaaa eq5_2abaab leaf5_2abaaa leaf5_2abaab

@[expose] def piece5_2abab : ℕ := eval% splitWord false true piece5_2aba
theorem eq5_2abab : splitWord false true piece5_2aba = piece5_2abab := by decide +kernel
@[expose] def plan5_2abab : Plan := (.curve 924)
theorem leaf5_2abab : check false plan5_2abab ⟨385104216064,418625093632,80597745664,85094039552⟩ piece5_2abab = true :=
  by decide +kernel

@[expose] def plan5_2aba : Plan := .branch false plan5_2abaa plan5_2abab
theorem leaf5_2aba : check false plan5_2aba ⟨351583338496,418625093632,80597745664,85094039552⟩ piece5_2aba = true :=
  fork_pass (by decide +kernel) eq5_2abaa eq5_2abab leaf5_2abaa leaf5_2abab

@[expose] def piece5_2abb : ℕ := eval% splitWord true true piece5_2ab
theorem eq5_2abb : splitWord true true piece5_2ab = piece5_2abb := by decide +kernel
@[expose] def plan5_2abb : Plan := (.curve 811)
theorem leaf5_2abb : check false plan5_2abb ⟨351583338496,418625093632,85094039552,89590333440⟩ piece5_2abb = true :=
  by decide +kernel

@[expose] def plan5_2ab : Plan := .branch true plan5_2aba plan5_2abb
theorem leaf5_2ab : check false plan5_2ab ⟨351583338496,418625093632,80597745664,89590333440⟩ piece5_2ab = true :=
  fork_pass (by decide +kernel) eq5_2aba eq5_2abb leaf5_2aba leaf5_2abb

@[expose] def plan5_2a : Plan := .branch true plan5_2aa plan5_2ab
theorem leaf5_2a : check false plan5_2a ⟨351583338496,418625093632,71605157888,89590333440⟩ piece5_2a = true :=
  fork_pass (by decide +kernel) eq5_2aa eq5_2ab leaf5_2aa leaf5_2ab

@[expose] def piece5_2b : ℕ := eval% splitWord true true base5_2
theorem eq5_2b : splitWord true true base5_2 = piece5_2b := by decide +kernel
@[expose] def plan5_2b : Plan := (.branch true (.branch true (.branch false (.curve 844) (.curve 916)) (.curve 803)) (.branch false (.curve 649) (.branch true (.curve 1045) (.curve 1154))))
theorem leaf5_2b : check false plan5_2b ⟨351583338496,418625093632,89590333440,107575508992⟩ piece5_2b = true :=
  by decide +kernel

@[expose] def plan5_2 : Plan := .branch true plan5_2a plan5_2b
theorem leaf5_2 : check false plan5_2 ⟨351583338496,418625093632,71605157888,107575508992⟩ base5_2 = true :=
  fork_pass (by decide +kernel) eq5_2a eq5_2b leaf5_2a leaf5_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
