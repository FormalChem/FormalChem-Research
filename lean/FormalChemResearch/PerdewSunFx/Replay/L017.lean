module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F008
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F008
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece1_2a : ℕ := eval% splitWord true false base1_2
theorem eq1_2a : splitWord true false base1_2 = piece1_2a := by decide +kernel
@[expose] def piece1_2aa : ℕ := eval% splitWord true false piece1_2a
theorem eq1_2aa : splitWord true false piece1_2a = piece1_2aa := by decide +kernel
@[expose] def piece1_2aaa : ℕ := eval% splitWord true false piece1_2aa
theorem eq1_2aaa : splitWord true false piece1_2aa = piece1_2aaa := by decide +kernel
@[expose] def plan1_2aaa : Plan := (.branch false (.branch true (.curve 1423) (.curve 1505)) (.branch true (.branch false (.curve 1590) (.curve 1658)) (.curve 1534)))
theorem leaf1_2aaa : check false plan1_2aaa ⟨71538049024,142740553728,71605157888,76101451776⟩ piece1_2aaa = true :=
  by decide +kernel

@[expose] def piece1_2aab : ℕ := eval% splitWord true true piece1_2aa
theorem eq1_2aab : splitWord true true piece1_2aa = piece1_2aab := by decide +kernel
@[expose] def plan1_2aab : Plan := (.branch false (.branch true (.branch false (.curve 1583) (.curve 1649)) (.curve 1522)) (.curve 945))
theorem leaf1_2aab : check false plan1_2aab ⟨71538049024,142740553728,76101451776,80597745664⟩ piece1_2aab = true :=
  by decide +kernel

@[expose] def plan1_2aa : Plan := .branch true plan1_2aaa plan1_2aab
theorem leaf1_2aa : check false plan1_2aa ⟨71538049024,142740553728,71605157888,80597745664⟩ piece1_2aa = true :=
  fork_pass (by decide +kernel) eq1_2aaa eq1_2aab leaf1_2aaa leaf1_2aab

@[expose] def piece1_2ab : ℕ := eval% splitWord true true piece1_2a
theorem eq1_2ab : splitWord true true piece1_2a = piece1_2ab := by decide +kernel
@[expose] def piece1_2aba : ℕ := eval% splitWord true false piece1_2ab
theorem eq1_2aba : splitWord true false piece1_2ab = piece1_2aba := by decide +kernel
@[expose] def piece1_2abaa : ℕ := eval% splitWord false false piece1_2aba
theorem eq1_2abaa : splitWord false false piece1_2aba = piece1_2abaa := by decide +kernel
@[expose] def plan1_2abaa : Plan := (.curve 848)
theorem leaf1_2abaa : check false plan1_2abaa ⟨71538049024,107139301376,80597745664,85094039552⟩ piece1_2abaa = true :=
  by decide +kernel

@[expose] def piece1_2abab : ℕ := eval% splitWord false true piece1_2aba
theorem eq1_2abab : splitWord false true piece1_2aba = piece1_2abab := by decide +kernel
@[expose] def piece1_2ababa : ℕ := eval% splitWord true false piece1_2abab
theorem eq1_2ababa : splitWord true false piece1_2abab = piece1_2ababa := by decide +kernel
@[expose] def plan1_2ababa : Plan := (.branch false (.curve 1593) (.branch true (.curve 2115) (.branch false (.curve 2272) (.curve 2364))))
theorem leaf1_2ababa : check false plan1_2ababa ⟨107139301376,142740553728,80597745664,82845892608⟩ piece1_2ababa = true :=
  by decide +kernel

@[expose] def piece1_2ababb : ℕ := eval% splitWord true true piece1_2abab
theorem eq1_2ababb : splitWord true true piece1_2abab = piece1_2ababb := by decide +kernel
@[expose] def piece1_2ababba : ℕ := eval% splitWord false false piece1_2ababb
theorem eq1_2ababba : splitWord false false piece1_2ababb = piece1_2ababba := by decide +kernel
@[expose] def plan1_2ababba : Plan := (.branch true (.curve 2094) (.branch false (.curve 2261) (.curve 2349)))
theorem leaf1_2ababba : check false plan1_2ababba ⟨107139301376,124939927552,82845892608,85094039552⟩ piece1_2ababba = true :=
  by decide +kernel

@[expose] def piece1_2ababbb : ℕ := eval% splitWord false true piece1_2ababb
theorem eq1_2ababbb : splitWord false true piece1_2ababb = piece1_2ababbb := by decide +kernel
@[expose] def plan1_2ababbb : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 2720) (.curve 2774)) (.curve 2661)) (.curve 2331)) (.curve 2201))
theorem leaf1_2ababbb : check false plan1_2ababbb ⟨124939927552,142740553728,82845892608,85094039552⟩ piece1_2ababbb = true :=
  by decide +kernel

@[expose] def plan1_2ababb : Plan := .branch false plan1_2ababba plan1_2ababbb
theorem leaf1_2ababb : check false plan1_2ababb ⟨107139301376,142740553728,82845892608,85094039552⟩ piece1_2ababb = true :=
  fork_pass (by decide +kernel) eq1_2ababba eq1_2ababbb leaf1_2ababba leaf1_2ababbb

@[expose] def plan1_2abab : Plan := .branch true plan1_2ababa plan1_2ababb
theorem leaf1_2abab : check false plan1_2abab ⟨107139301376,142740553728,80597745664,85094039552⟩ piece1_2abab = true :=
  fork_pass (by decide +kernel) eq1_2ababa eq1_2ababb leaf1_2ababa leaf1_2ababb

@[expose] def plan1_2aba : Plan := .branch false plan1_2abaa plan1_2abab
theorem leaf1_2aba : check false plan1_2aba ⟨71538049024,142740553728,80597745664,85094039552⟩ piece1_2aba = true :=
  fork_pass (by decide +kernel) eq1_2abaa eq1_2abab leaf1_2abaa leaf1_2abab

@[expose] def piece1_2abb : ℕ := eval% splitWord true true piece1_2ab
theorem eq1_2abb : splitWord true true piece1_2ab = piece1_2abb := by decide +kernel
@[expose] def piece1_2abba : ℕ := eval% splitWord false false piece1_2abb
theorem eq1_2abba : splitWord false false piece1_2abb = piece1_2abba := by decide +kernel
@[expose] def plan1_2abba : Plan := (.branch true (.branch false (.curve 1584) (.curve 1652)) (.branch false (.branch true (.curve 2089) (.curve 2168)) (.curve 1683)))
theorem leaf1_2abba : check false plan1_2abba ⟨71538049024,107139301376,85094039552,89590333440⟩ piece1_2abba = true :=
  by decide +kernel

@[expose] def piece1_2abbb : ℕ := eval% splitWord false true piece1_2abb
theorem eq1_2abbb : splitWord false true piece1_2abb = piece1_2abbb := by decide +kernel
@[expose] def plan1_2abbb : Plan := (.branch true (.branch false (.curve 1601) (.branch true (.curve 2118) (.curve 2189))) (.branch false (.curve 1632) (.curve 1700)))
theorem leaf1_2abbb : check false plan1_2abbb ⟨107139301376,142740553728,85094039552,89590333440⟩ piece1_2abbb = true :=
  by decide +kernel

@[expose] def plan1_2abb : Plan := .branch false plan1_2abba plan1_2abbb
theorem leaf1_2abb : check false plan1_2abb ⟨71538049024,142740553728,85094039552,89590333440⟩ piece1_2abb = true :=
  fork_pass (by decide +kernel) eq1_2abba eq1_2abbb leaf1_2abba leaf1_2abbb

@[expose] def plan1_2ab : Plan := .branch true plan1_2aba plan1_2abb
theorem leaf1_2ab : check false plan1_2ab ⟨71538049024,142740553728,80597745664,89590333440⟩ piece1_2ab = true :=
  fork_pass (by decide +kernel) eq1_2aba eq1_2abb leaf1_2aba leaf1_2abb

@[expose] def plan1_2a : Plan := .branch true plan1_2aa plan1_2ab
theorem leaf1_2a : check false plan1_2a ⟨71538049024,142740553728,71605157888,89590333440⟩ piece1_2a = true :=
  fork_pass (by decide +kernel) eq1_2aa eq1_2ab leaf1_2aa leaf1_2ab

@[expose] def piece1_2b : ℕ := eval% splitWord true true base1_2
theorem eq1_2b : splitWord true true base1_2 = piece1_2b := by decide +kernel
@[expose] def piece1_2ba : ℕ := eval% splitWord true false piece1_2b
theorem eq1_2ba : splitWord true false piece1_2b = piece1_2ba := by decide +kernel
@[expose] def plan1_2ba : Plan := (.branch true (.branch false (.curve 841) (.branch true (.curve 1455) (.curve 1537))) (.curve 802))
theorem leaf1_2ba : check false plan1_2ba ⟨71538049024,142740553728,89590333440,98582921216⟩ piece1_2ba = true :=
  by decide +kernel

@[expose] def piece1_2bb : ℕ := eval% splitWord true true piece1_2b
theorem eq1_2bb : splitWord true true piece1_2b = piece1_2bb := by decide +kernel
@[expose] def piece1_2bba : ℕ := eval% splitWord true false piece1_2bb
theorem eq1_2bba : splitWord true false piece1_2bb = piece1_2bba := by decide +kernel
@[expose] def plan1_2bba : Plan := (.branch false (.branch true (.curve 1430) (.branch false (.branch true (.curve 2086) (.curve 2163)) (.curve 1677))) (.curve 927))
theorem leaf1_2bba : check false plan1_2bba ⟨71538049024,142740553728,98582921216,103079215104⟩ piece1_2bba = true :=
  by decide +kernel

@[expose] def piece1_2bbb : ℕ := eval% splitWord true true piece1_2bb
theorem eq1_2bbb : splitWord true true piece1_2bb = piece1_2bbb := by decide +kernel
@[expose] def plan1_2bbb : Plan := (.branch false (.branch true (.curve 1447) (.curve 1527)) (.branch true (.curve 1483) (.branch false (.curve 1633) (.curve 1702))))
theorem leaf1_2bbb : check false plan1_2bbb ⟨71538049024,142740553728,103079215104,107575508992⟩ piece1_2bbb = true :=
  by decide +kernel

@[expose] def plan1_2bb : Plan := .branch true plan1_2bba plan1_2bbb
theorem leaf1_2bb : check false plan1_2bb ⟨71538049024,142740553728,98582921216,107575508992⟩ piece1_2bb = true :=
  fork_pass (by decide +kernel) eq1_2bba eq1_2bbb leaf1_2bba leaf1_2bbb

@[expose] def plan1_2b : Plan := .branch true plan1_2ba plan1_2bb
theorem leaf1_2b : check false plan1_2b ⟨71538049024,142740553728,89590333440,107575508992⟩ piece1_2b = true :=
  fork_pass (by decide +kernel) eq1_2ba eq1_2bb leaf1_2ba leaf1_2bb

@[expose] def plan1_2 : Plan := .branch true plan1_2a plan1_2b
theorem leaf1_2 : check false plan1_2 ⟨71538049024,142740553728,71605157888,107575508992⟩ base1_2 = true :=
  fork_pass (by decide +kernel) eq1_2a eq1_2b leaf1_2a leaf1_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
