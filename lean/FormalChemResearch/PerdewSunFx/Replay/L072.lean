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

@[expose] def piece5_1a : ℕ := eval% splitWord true false base5_1
theorem eq5_1a : splitWord true false base5_1 = piece5_1a := by decide +kernel
@[expose] def piece5_1aa : ℕ := eval% splitWord true false piece5_1a
theorem eq5_1aa : splitWord true false piece5_1a = piece5_1aa := by decide +kernel
@[expose] def piece5_1aaa : ℕ := eval% splitWord true false piece5_1aa
theorem eq5_1aaa : splitWord true false piece5_1aa = piece5_1aaa := by decide +kernel
@[expose] def plan5_1aaa : Plan := (.curve 734)
theorem leaf5_1aaa : check false plan5_1aaa ⟨351583338496,418625093632,35769024512,40248541184⟩ piece5_1aaa = true :=
  by decide +kernel

@[expose] def piece5_1aab : ℕ := eval% splitWord true true piece5_1aa
theorem eq5_1aab : splitWord true true piece5_1aa = piece5_1aab := by decide +kernel
@[expose] def piece5_1aaba : ℕ := eval% splitWord true false piece5_1aab
theorem eq5_1aaba : splitWord true false piece5_1aab = piece5_1aaba := by decide +kernel
@[expose] def piece5_1aabaa : ℕ := eval% splitWord false false piece5_1aaba
theorem eq5_1aabaa : splitWord false false piece5_1aaba = piece5_1aabaa := by decide +kernel
@[expose] def piece5_1aabaaa : ℕ := eval% splitWord true false piece5_1aabaa
theorem eq5_1aabaaa : splitWord true false piece5_1aabaa = piece5_1aabaaa := by decide +kernel
@[expose] def plan5_1aabaaa : Plan := (.branch false (.curve 1918) (.branch true (.curve 2408) (.curve 2469)))
theorem leaf5_1aabaaa : check false plan5_1aabaaa ⟨351583338496,385104216064,40248541184,41368420352⟩ piece5_1aabaaa = true :=
  by decide +kernel

@[expose] def piece5_1aabaab : ℕ := eval% splitWord true true piece5_1aabaa
theorem eq5_1aabaab : splitWord true true piece5_1aabaa = piece5_1aabaab := by decide +kernel
@[expose] def plan5_1aabaab : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2840) (.curve 2864)) (.curve 2539)) (.curve 2451)) (.curve 2036))
theorem leaf5_1aabaab : check false plan5_1aabaab ⟨351583338496,385104216064,41368420352,42488299520⟩ piece5_1aabaab = true :=
  by decide +kernel

@[expose] def plan5_1aabaa : Plan := .branch true plan5_1aabaaa plan5_1aabaab
theorem leaf5_1aabaa : check false plan5_1aabaa ⟨351583338496,385104216064,40248541184,42488299520⟩ piece5_1aabaa = true :=
  fork_pass (by decide +kernel) eq5_1aabaaa eq5_1aabaab leaf5_1aabaaa leaf5_1aabaab

@[expose] def piece5_1aabab : ℕ := eval% splitWord false true piece5_1aaba
theorem eq5_1aabab : splitWord false true piece5_1aaba = piece5_1aabab := by decide +kernel
@[expose] def plan5_1aabab : Plan := (.curve 1348)
theorem leaf5_1aabab : check false plan5_1aabab ⟨385104216064,418625093632,40248541184,42488299520⟩ piece5_1aabab = true :=
  by decide +kernel

@[expose] def plan5_1aaba : Plan := .branch false plan5_1aabaa plan5_1aabab
theorem leaf5_1aaba : check false plan5_1aaba ⟨351583338496,418625093632,40248541184,42488299520⟩ piece5_1aaba = true :=
  fork_pass (by decide +kernel) eq5_1aabaa eq5_1aabab leaf5_1aabaa leaf5_1aabab

@[expose] def piece5_1aabb : ℕ := eval% splitWord true true piece5_1aab
theorem eq5_1aabb : splitWord true true piece5_1aab = piece5_1aabb := by decide +kernel
@[expose] def plan5_1aabb : Plan := (.curve 1174)
theorem leaf5_1aabb : check false plan5_1aabb ⟨351583338496,418625093632,42488299520,44728057856⟩ piece5_1aabb = true :=
  by decide +kernel

@[expose] def plan5_1aab : Plan := .branch true plan5_1aaba plan5_1aabb
theorem leaf5_1aab : check false plan5_1aab ⟨351583338496,418625093632,40248541184,44728057856⟩ piece5_1aab = true :=
  fork_pass (by decide +kernel) eq5_1aaba eq5_1aabb leaf5_1aaba leaf5_1aabb

@[expose] def plan5_1aa : Plan := .branch true plan5_1aaa plan5_1aab
theorem leaf5_1aa : check false plan5_1aa ⟨351583338496,418625093632,35769024512,44728057856⟩ piece5_1aa = true :=
  fork_pass (by decide +kernel) eq5_1aaa eq5_1aab leaf5_1aaa leaf5_1aab

@[expose] def piece5_1ab : ℕ := eval% splitWord true true piece5_1a
theorem eq5_1ab : splitWord true true piece5_1a = piece5_1ab := by decide +kernel
@[expose] def plan5_1ab : Plan := (.curve 583)
theorem leaf5_1ab : check false plan5_1ab ⟨351583338496,418625093632,44728057856,53687091200⟩ piece5_1ab = true :=
  by decide +kernel

@[expose] def plan5_1a : Plan := .branch true plan5_1aa plan5_1ab
theorem leaf5_1a : check false plan5_1a ⟨351583338496,418625093632,35769024512,53687091200⟩ piece5_1a = true :=
  fork_pass (by decide +kernel) eq5_1aa eq5_1ab leaf5_1aa leaf5_1ab

@[expose] def piece5_1b : ℕ := eval% splitWord true true base5_1
theorem eq5_1b : splitWord true true base5_1 = piece5_1b := by decide +kernel
@[expose] def piece5_1ba : ℕ := eval% splitWord true false piece5_1b
theorem eq5_1ba : splitWord true false piece5_1b = piece5_1ba := by decide +kernel
@[expose] def plan5_1ba : Plan := (.branch true (.branch false (.curve 843) (.curve 915)) (.branch false (.branch true (.curve 1446) (.curve 1525)) (.branch true (.curve 1475) (.branch false (.curve 1629) (.curve 1697)))))
theorem leaf5_1ba : check false plan5_1ba ⟨351583338496,418625093632,53687091200,62646124544⟩ piece5_1ba = true :=
  by decide +kernel

@[expose] def piece5_1bb : ℕ := eval% splitWord true true piece5_1b
theorem eq5_1bb : splitWord true true piece5_1b = piece5_1bb := by decide +kernel
@[expose] def plan5_1bb : Plan := (.curve 602)
theorem leaf5_1bb : check false plan5_1bb ⟨351583338496,418625093632,62646124544,71605157888⟩ piece5_1bb = true :=
  by decide +kernel

@[expose] def plan5_1b : Plan := .branch true plan5_1ba plan5_1bb
theorem leaf5_1b : check false plan5_1b ⟨351583338496,418625093632,53687091200,71605157888⟩ piece5_1b = true :=
  fork_pass (by decide +kernel) eq5_1ba eq5_1bb leaf5_1ba leaf5_1bb

@[expose] def plan5_1 : Plan := .branch true plan5_1a plan5_1b
theorem leaf5_1 : check false plan5_1 ⟨351583338496,418625093632,35769024512,71605157888⟩ base5_1 = true :=
  fork_pass (by decide +kernel) eq5_1a eq5_1b leaf5_1a leaf5_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
