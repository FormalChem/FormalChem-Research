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

@[expose] def piece5_4a : ℕ := eval% splitWord true false base5_4
theorem eq5_4a : splitWord true false base5_4 = piece5_4a := by decide +kernel
@[expose] def plan5_4a : Plan := (.branch true (.curve 518) (.branch false (.curve 642) (.branch true (.branch false (.curve 1216) (.curve 1335)) (.curve 1145))))
theorem leaf5_4a : check false plan5_4a ⟨351583338496,418625093632,143814295552,162101460992⟩ piece5_4a = true :=
  by decide +kernel

@[expose] def piece5_4b : ℕ := eval% splitWord true true base5_4
theorem eq5_4b : splitWord true true base5_4 = piece5_4b := by decide +kernel
@[expose] def piece5_4ba : ℕ := eval% splitWord true false piece5_4b
theorem eq5_4ba : splitWord true false piece5_4b = piece5_4ba := by decide +kernel
@[expose] def plan5_4ba : Plan := (.branch false (.branch true (.branch false (.curve 1187) (.curve 1311)) (.curve 1087)) (.branch true (.curve 1020) (.branch false (.curve 1269) (.curve 1381))))
theorem leaf5_4ba : check false plan5_4ba ⟨351583338496,418625093632,162101460992,171245043712⟩ piece5_4ba = true :=
  by decide +kernel

@[expose] def piece5_4bb : ℕ := eval% splitWord true true piece5_4b
theorem eq5_4bb : splitWord true true piece5_4b = piece5_4bb := by decide +kernel
@[expose] def piece5_4bba : ℕ := eval% splitWord false false piece5_4bb
theorem eq5_4bba : splitWord false false piece5_4bb = piece5_4bba := by decide +kernel
@[expose] def plan5_4bba : Plan := (.branch true (.branch false (.curve 1199) (.branch true (.branch false (.curve 1928) (.curve 2002)) (.curve 1860))) (.curve 1106))
theorem leaf5_4bba : check false plan5_4bba ⟨351583338496,385104216064,171245043712,180388626432⟩ piece5_4bba = true :=
  by decide +kernel

@[expose] def piece5_4bbb : ℕ := eval% splitWord false true piece5_4bb
theorem eq5_4bbb : splitWord false true piece5_4bb = piece5_4bbb := by decide +kernel
@[expose] def piece5_4bbba : ℕ := eval% splitWord true false piece5_4bbb
theorem eq5_4bbba : splitWord true false piece5_4bbb = piece5_4bbba := by decide +kernel
@[expose] def plan5_4bbba : Plan := (.branch false (.curve 1223) (.branch true (.curve 1767) (.branch false (.curve 1966) (.curve 2052))))
theorem leaf5_4bbba : check false plan5_4bbba ⟨385104216064,418625093632,171245043712,175816835072⟩ piece5_4bbba = true :=
  by decide +kernel

@[expose] def piece5_4bbbb : ℕ := eval% splitWord true true piece5_4bbb
theorem eq5_4bbbb : splitWord true true piece5_4bbb = piece5_4bbbb := by decide +kernel
@[expose] def plan5_4bbbb : Plan := (.branch false (.curve 1283) (.branch true (.branch false (.branch true (.curve 2386) (.curve 2445)) (.curve 2018)) (.curve 1893)))
theorem leaf5_4bbbb : check false plan5_4bbbb ⟨385104216064,418625093632,175816835072,180388626432⟩ piece5_4bbbb = true :=
  by decide +kernel

@[expose] def plan5_4bbb : Plan := .branch true plan5_4bbba plan5_4bbbb
theorem leaf5_4bbb : check false plan5_4bbb ⟨385104216064,418625093632,171245043712,180388626432⟩ piece5_4bbb = true :=
  fork_pass (by decide +kernel) eq5_4bbba eq5_4bbbb leaf5_4bbba leaf5_4bbbb

@[expose] def plan5_4bb : Plan := .branch false plan5_4bba plan5_4bbb
theorem leaf5_4bb : check false plan5_4bb ⟨351583338496,418625093632,171245043712,180388626432⟩ piece5_4bb = true :=
  fork_pass (by decide +kernel) eq5_4bba eq5_4bbb leaf5_4bba leaf5_4bbb

@[expose] def plan5_4b : Plan := .branch true plan5_4ba plan5_4bb
theorem leaf5_4b : check false plan5_4b ⟨351583338496,418625093632,162101460992,180388626432⟩ piece5_4b = true :=
  fork_pass (by decide +kernel) eq5_4ba eq5_4bb leaf5_4ba leaf5_4bb

@[expose] def plan5_4 : Plan := .branch true plan5_4a plan5_4b
theorem leaf5_4 : check false plan5_4 ⟨351583338496,418625093632,143814295552,180388626432⟩ base5_4 = true :=
  fork_pass (by decide +kernel) eq5_4a eq5_4b leaf5_4a leaf5_4b

end FormalChemResearch.PerdewSunFx.D128.Replay
