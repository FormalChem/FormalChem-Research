module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F043
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F043
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece5_5a : ℕ := eval% splitWord true false base5_5
theorem eq5_5a : splitWord true false base5_5 = piece5_5a := by decide +kernel
@[expose] def piece5_5aa : ℕ := eval% splitWord true false piece5_5a
theorem eq5_5aa : splitWord true false piece5_5a = piece5_5aa := by decide +kernel
@[expose] def piece5_5aaa : ℕ := eval% splitWord false false piece5_5aa
theorem eq5_5aaa : splitWord false false piece5_5aa = piece5_5aaa := by decide +kernel
@[expose] def piece5_5aaaa : ℕ := eval% splitWord true false piece5_5aaa
theorem eq5_5aaaa : splitWord true false piece5_5aaa = piece5_5aaaa := by decide +kernel
@[expose] def plan5_5aaaa : Plan := (.branch false (.curve 1182) (.curve 1304))
theorem leaf5_5aaaa : check false plan5_5aaaa ⟨351583338496,385104216064,180388626432,185002360832⟩ piece5_5aaaa = true :=
  by decide +kernel

@[expose] def piece5_5aaab : ℕ := eval% splitWord true true piece5_5aaa
theorem eq5_5aaab : splitWord true true piece5_5aaa = piece5_5aaab := by decide +kernel
@[expose] def plan5_5aaab : Plan := (.branch false (.branch true (.branch false (.curve 1919) (.curve 1986)) (.branch false (.branch true (.branch false (.curve 2497) (.curve 2540)) (.curve 2452)) (.curve 2038))) (.curve 1354))
theorem leaf5_5aaab : check false plan5_5aaab ⟨351583338496,385104216064,185002360832,189616095232⟩ piece5_5aaab = true :=
  by decide +kernel

@[expose] def plan5_5aaa : Plan := .branch true plan5_5aaaa plan5_5aaab
theorem leaf5_5aaa : check false plan5_5aaa ⟨351583338496,385104216064,180388626432,189616095232⟩ piece5_5aaa = true :=
  fork_pass (by decide +kernel) eq5_5aaaa eq5_5aaab leaf5_5aaaa leaf5_5aaab

@[expose] def piece5_5aab : ℕ := eval% splitWord false true piece5_5aa
theorem eq5_5aab : splitWord false true piece5_5aa = piece5_5aab := by decide +kernel
@[expose] def plan5_5aab : Plan := (.curve 664)
theorem leaf5_5aab : check false plan5_5aab ⟨385104216064,418625093632,180388626432,189616095232⟩ piece5_5aab = true :=
  by decide +kernel

@[expose] def plan5_5aa : Plan := .branch false plan5_5aaa plan5_5aab
theorem leaf5_5aa : check false plan5_5aa ⟨351583338496,418625093632,180388626432,189616095232⟩ piece5_5aa = true :=
  fork_pass (by decide +kernel) eq5_5aaa eq5_5aab leaf5_5aaa leaf5_5aab

@[expose] def piece5_5ab : ℕ := eval% splitWord true true piece5_5a
theorem eq5_5ab : splitWord true true piece5_5a = piece5_5ab := by decide +kernel
@[expose] def plan5_5ab : Plan := (.branch false (.curve 643) (.curve 684))
theorem leaf5_5ab : check false plan5_5ab ⟨351583338496,418625093632,189616095232,198843564032⟩ piece5_5ab = true :=
  by decide +kernel

@[expose] def plan5_5a : Plan := .branch true plan5_5aa plan5_5ab
theorem leaf5_5a : check false plan5_5a ⟨351583338496,418625093632,180388626432,198843564032⟩ piece5_5a = true :=
  fork_pass (by decide +kernel) eq5_5aa eq5_5ab leaf5_5aa leaf5_5ab

@[expose] def piece5_5b : ℕ := eval% splitWord true true base5_5
theorem eq5_5b : splitWord true true base5_5 = piece5_5b := by decide +kernel
@[expose] def piece5_5ba : ℕ := eval% splitWord false false piece5_5b
theorem eq5_5ba : splitWord false false piece5_5b = piece5_5ba := by decide +kernel
@[expose] def plan5_5ba : Plan := (.branch true (.curve 714) (.branch false (.curve 862) (.curve 935)))
theorem leaf5_5ba : check false plan5_5ba ⟨351583338496,385104216064,198843564032,217298501632⟩ piece5_5ba = true :=
  by decide +kernel

@[expose] def piece5_5bb : ℕ := eval% splitWord false true piece5_5b
theorem eq5_5bb : splitWord false true piece5_5b = piece5_5bb := by decide +kernel
@[expose] def piece5_5bba : ℕ := eval% splitWord true false piece5_5bb
theorem eq5_5bba : splitWord true false piece5_5bb = piece5_5bba := by decide +kernel
@[expose] def plan5_5bba : Plan := (.branch false (.curve 836) (.curve 906))
theorem leaf5_5bba : check false plan5_5bba ⟨385104216064,418625093632,198843564032,208071032832⟩ piece5_5bba = true :=
  by decide +kernel

@[expose] def piece5_5bbb : ℕ := eval% splitWord true true piece5_5bb
theorem eq5_5bbb : splitWord true true piece5_5bb = piece5_5bbb := by decide +kernel
@[expose] def piece5_5bbba : ℕ := eval% splitWord false false piece5_5bbb
theorem eq5_5bbba : splitWord false false piece5_5bbb = piece5_5bbba := by decide +kernel
@[expose] def plan5_5bbba : Plan := (.branch true (.curve 1442) (.curve 1521))
theorem leaf5_5bbba : check false plan5_5bbba ⟨385104216064,401864654848,208071032832,217298501632⟩ piece5_5bbba = true :=
  by decide +kernel

@[expose] def piece5_5bbbb : ℕ := eval% splitWord false true piece5_5bbb
theorem eq5_5bbbb : splitWord false true piece5_5bbb = piece5_5bbbb := by decide +kernel
@[expose] def piece5_5bbbba : ℕ := eval% splitWord true false piece5_5bbbb
theorem eq5_5bbbba : splitWord true false piece5_5bbbb = piece5_5bbbba := by decide +kernel
@[expose] def plan5_5bbbba : Plan := (.curve 1467)
theorem leaf5_5bbbba : check false plan5_5bbbba ⟨401864654848,418625093632,208071032832,212684767232⟩ piece5_5bbbba = true :=
  by decide +kernel

@[expose] def piece5_5bbbbb : ℕ := eval% splitWord true true piece5_5bbbb
theorem eq5_5bbbbb : splitWord true true piece5_5bbbb = piece5_5bbbbb := by decide +kernel
@[expose] def piece5_5bbbbba : ℕ := eval% splitWord false false piece5_5bbbbb
theorem eq5_5bbbbba : splitWord false false piece5_5bbbbb = piece5_5bbbbba := by decide +kernel
@[expose] def plan5_5bbbbba : Plan := (.branch true (.curve 2099) (.branch false (.branch true (.curve 2600) (.curve 2676)) (.curve 2353)))
theorem leaf5_5bbbbba : check false plan5_5bbbbba ⟨401864654848,410244874240,212684767232,217298501632⟩ piece5_5bbbbba = true :=
  by decide +kernel

@[expose] def piece5_5bbbbbb : ℕ := eval% splitWord false true piece5_5bbbbb
theorem eq5_5bbbbbb : splitWord false true piece5_5bbbbb = piece5_5bbbbbb := by decide +kernel
@[expose] def plan5_5bbbbbb : Plan := (.branch true (.branch false (.branch true (.curve 2589) (.curve 2663)) (.curve 2333)) (.curve 2204))
theorem leaf5_5bbbbbb : check false plan5_5bbbbbb ⟨410244874240,418625093632,212684767232,217298501632⟩ piece5_5bbbbbb = true :=
  by decide +kernel

@[expose] def plan5_5bbbbb : Plan := .branch false plan5_5bbbbba plan5_5bbbbbb
theorem leaf5_5bbbbb : check false plan5_5bbbbb ⟨401864654848,418625093632,212684767232,217298501632⟩ piece5_5bbbbb = true :=
  fork_pass (by decide +kernel) eq5_5bbbbba eq5_5bbbbbb leaf5_5bbbbba leaf5_5bbbbbb

@[expose] def plan5_5bbbb : Plan := .branch true plan5_5bbbba plan5_5bbbbb
theorem leaf5_5bbbb : check false plan5_5bbbb ⟨401864654848,418625093632,208071032832,217298501632⟩ piece5_5bbbb = true :=
  fork_pass (by decide +kernel) eq5_5bbbba eq5_5bbbbb leaf5_5bbbba leaf5_5bbbbb

@[expose] def plan5_5bbb : Plan := .branch false plan5_5bbba plan5_5bbbb
theorem leaf5_5bbb : check false plan5_5bbb ⟨385104216064,418625093632,208071032832,217298501632⟩ piece5_5bbb = true :=
  fork_pass (by decide +kernel) eq5_5bbba eq5_5bbbb leaf5_5bbba leaf5_5bbbb

@[expose] def plan5_5bb : Plan := .branch true plan5_5bba plan5_5bbb
theorem leaf5_5bb : check false plan5_5bb ⟨385104216064,418625093632,198843564032,217298501632⟩ piece5_5bb = true :=
  fork_pass (by decide +kernel) eq5_5bba eq5_5bbb leaf5_5bba leaf5_5bbb

@[expose] def plan5_5b : Plan := .branch false plan5_5ba plan5_5bb
theorem leaf5_5b : check false plan5_5b ⟨351583338496,418625093632,198843564032,217298501632⟩ piece5_5b = true :=
  fork_pass (by decide +kernel) eq5_5ba eq5_5bb leaf5_5ba leaf5_5bb

@[expose] def plan5_5 : Plan := .branch true plan5_5a plan5_5b
theorem leaf5_5 : check false plan5_5 ⟨351583338496,418625093632,180388626432,217298501632⟩ base5_5 = true :=
  fork_pass (by decide +kernel) eq5_5a eq5_5b leaf5_5a leaf5_5b

end FormalChemResearch.PerdewSunFx.D128.Replay
