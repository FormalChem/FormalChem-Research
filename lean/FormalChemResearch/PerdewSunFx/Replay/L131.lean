module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F081
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F081
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece10_2a : ℕ := eval% splitWord true false base10_2
theorem eq10_2a : splitWord true false base10_2 = piece10_2a := by decide +kernel
@[expose] def piece10_2aa : ℕ := eval% splitWord true false piece10_2a
theorem eq10_2aa : splitWord true false piece10_2a = piece10_2aa := by decide +kernel
@[expose] def piece10_2aaa : ℕ := eval% splitWord false false piece10_2aa
theorem eq10_2aaa : splitWord false false piece10_2aa = piece10_2aaa := by decide +kernel
@[expose] def piece10_2aaaa : ℕ := eval% splitWord true false piece10_2aaa
theorem eq10_2aaaa : splitWord true false piece10_2aaa = piece10_2aaaa := by decide +kernel
@[expose] def plan10_2aaaa : Plan := (.branch false (.branch true (.curve 1710) (.curve 1805)) (.branch true (.curve 1753) (.curve 1849)))
theorem leaf10_2aaaa : check false plan10_2aaaa ⟨666256801792,694006317056,71605157888,76101451776⟩ piece10_2aaaa = true :=
  by decide +kernel

@[expose] def piece10_2aaab : ℕ := eval% splitWord true true piece10_2aaa
theorem eq10_2aaab : splitWord true true piece10_2aaa = piece10_2aaab := by decide +kernel
@[expose] def plan10_2aaab : Plan := (.branch false (.curve 1238) (.branch true (.branch false (.curve 1935) (.curve 2013)) (.curve 1877)))
theorem leaf10_2aaab : check false plan10_2aaab ⟨666256801792,694006317056,76101451776,80597745664⟩ piece10_2aaab = true :=
  by decide +kernel

@[expose] def plan10_2aaa : Plan := .branch true plan10_2aaaa plan10_2aaab
theorem leaf10_2aaa : check false plan10_2aaa ⟨666256801792,694006317056,71605157888,80597745664⟩ piece10_2aaa = true :=
  fork_pass (by decide +kernel) eq10_2aaaa eq10_2aaab leaf10_2aaaa leaf10_2aaab

@[expose] def piece10_2aab : ℕ := eval% splitWord false true piece10_2aa
theorem eq10_2aab : splitWord false true piece10_2aa = piece10_2aab := by decide +kernel
@[expose] def plan10_2aab : Plan := (.branch true (.curve 1013) (.curve 1124))
theorem leaf10_2aab : check false plan10_2aab ⟨694006317056,721755832320,71605157888,80597745664⟩ piece10_2aab = true :=
  by decide +kernel

@[expose] def plan10_2aa : Plan := .branch false plan10_2aaa plan10_2aab
theorem leaf10_2aa : check false plan10_2aa ⟨666256801792,721755832320,71605157888,80597745664⟩ piece10_2aa = true :=
  fork_pass (by decide +kernel) eq10_2aaa eq10_2aab leaf10_2aaa leaf10_2aab

@[expose] def piece10_2ab : ℕ := eval% splitWord true true piece10_2a
theorem eq10_2ab : splitWord true true piece10_2a = piece10_2ab := by decide +kernel
@[expose] def plan10_2ab : Plan := (.curve 588)
theorem leaf10_2ab : check false plan10_2ab ⟨666256801792,721755832320,80597745664,89590333440⟩ piece10_2ab = true :=
  by decide +kernel

@[expose] def plan10_2a : Plan := .branch true plan10_2aa plan10_2ab
theorem leaf10_2a : check false plan10_2a ⟨666256801792,721755832320,71605157888,89590333440⟩ piece10_2a = true :=
  fork_pass (by decide +kernel) eq10_2aa eq10_2ab leaf10_2aa leaf10_2ab

@[expose] def piece10_2b : ℕ := eval% splitWord true true base10_2
theorem eq10_2b : splitWord true true base10_2 = piece10_2b := by decide +kernel
@[expose] def piece10_2ba : ℕ := eval% splitWord true false piece10_2b
theorem eq10_2ba : splitWord true false piece10_2b = piece10_2ba := by decide +kernel
@[expose] def piece10_2baa : ℕ := eval% splitWord false false piece10_2ba
theorem eq10_2baa : splitWord false false piece10_2ba = piece10_2baa := by decide +kernel
@[expose] def plan10_2baa : Plan := (.branch true (.curve 977) (.branch false (.branch true (.curve 1732) (.curve 1829)) (.branch true (.curve 1778) (.curve 1878))))
theorem leaf10_2baa : check false plan10_2baa ⟨666256801792,694006317056,89590333440,98582921216⟩ piece10_2baa = true :=
  by decide +kernel

@[expose] def piece10_2bab : ℕ := eval% splitWord false true piece10_2ba
theorem eq10_2bab : splitWord false true piece10_2ba = piece10_2bab := by decide +kernel
@[expose] def plan10_2bab : Plan := (.branch true (.curve 1023) (.branch false (.curve 1273) (.branch true (.curve 1789) (.curve 1889))))
theorem leaf10_2bab : check false plan10_2bab ⟨694006317056,721755832320,89590333440,98582921216⟩ piece10_2bab = true :=
  by decide +kernel

@[expose] def plan10_2ba : Plan := .branch false plan10_2baa plan10_2bab
theorem leaf10_2ba : check false plan10_2ba ⟨666256801792,721755832320,89590333440,98582921216⟩ piece10_2ba = true :=
  fork_pass (by decide +kernel) eq10_2baa eq10_2bab leaf10_2baa leaf10_2bab

@[expose] def piece10_2bb : ℕ := eval% splitWord true true piece10_2b
theorem eq10_2bb : splitWord true true piece10_2b = piece10_2bb := by decide +kernel
@[expose] def piece10_2bba : ℕ := eval% splitWord false false piece10_2bb
theorem eq10_2bba : splitWord false false piece10_2bb = piece10_2bba := by decide +kernel
@[expose] def plan10_2bba : Plan := (.branch true (.branch false (.branch true (.curve 1716) (.curve 1810)) (.branch true (.curve 1761) (.curve 1862))) (.branch false (.curve 1259) (.branch true (.curve 1785) (.curve 1884))))
theorem leaf10_2bba : check false plan10_2bba ⟨666256801792,694006317056,98582921216,107575508992⟩ piece10_2bba = true :=
  by decide +kernel

@[expose] def piece10_2bbb : ℕ := eval% splitWord false true piece10_2bb
theorem eq10_2bbb : splitWord false true piece10_2bb = piece10_2bbb := by decide +kernel
@[expose] def piece10_2bbba : ℕ := eval% splitWord true false piece10_2bbb
theorem eq10_2bbba : splitWord true false piece10_2bbb = piece10_2bbba := by decide +kernel
@[expose] def piece10_2bbbaa : ℕ := eval% splitWord false false piece10_2bbba
theorem eq10_2bbbaa : splitWord false false piece10_2bbba = piece10_2bbbaa := by decide +kernel
@[expose] def piece10_2bbbaaa : ℕ := eval% splitWord true false piece10_2bbbaa
theorem eq10_2bbbaaa : splitWord true false piece10_2bbbaa = piece10_2bbbaaa := by decide +kernel
@[expose] def plan10_2bbbaaa : Plan := (.branch false (.curve 1915) (.branch true (.curve 2407) (.branch false (.curve 2517) (.branch true (.curve 2856) (.curve 2880)))))
theorem leaf10_2bbbaaa : check false plan10_2bbbaaa ⟨694006317056,707881074688,98582921216,100831068160⟩ piece10_2bbbaaa = true :=
  by decide +kernel

@[expose] def piece10_2bbbaab : ℕ := eval% splitWord true true piece10_2bbbaa
theorem eq10_2bbbaab : splitWord true true piece10_2bbbaa = piece10_2bbbaab := by decide +kernel
@[expose] def plan10_2bbbaab : Plan := (.branch false (.branch true (.branch false (.curve 2496) (.curve 2538)) (.curve 2450)) (.curve 2033))
theorem leaf10_2bbbaab : check false plan10_2bbbaab ⟨694006317056,707881074688,100831068160,103079215104⟩ piece10_2bbbaab = true :=
  by decide +kernel

@[expose] def plan10_2bbbaa : Plan := .branch true plan10_2bbbaaa plan10_2bbbaab
theorem leaf10_2bbbaa : check false plan10_2bbbaa ⟨694006317056,707881074688,98582921216,103079215104⟩ piece10_2bbbaa = true :=
  fork_pass (by decide +kernel) eq10_2bbbaaa eq10_2bbbaab leaf10_2bbbaaa leaf10_2bbbaab

@[expose] def piece10_2bbbab : ℕ := eval% splitWord false true piece10_2bbba
theorem eq10_2bbbab : splitWord false true piece10_2bbba = piece10_2bbbab := by decide +kernel
@[expose] def plan10_2bbbab : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 2493) (.curve 2532)) (.curve 2442)) (.curve 2008)) (.curve 1869))
theorem leaf10_2bbbab : check false plan10_2bbbab ⟨707881074688,721755832320,98582921216,103079215104⟩ piece10_2bbbab = true :=
  by decide +kernel

@[expose] def plan10_2bbba : Plan := .branch false plan10_2bbbaa plan10_2bbbab
theorem leaf10_2bbba : check false plan10_2bbba ⟨694006317056,721755832320,98582921216,103079215104⟩ piece10_2bbba = true :=
  fork_pass (by decide +kernel) eq10_2bbbaa eq10_2bbbab leaf10_2bbbaa leaf10_2bbbab

@[expose] def piece10_2bbbb : ℕ := eval% splitWord true true piece10_2bbb
theorem eq10_2bbbb : splitWord true true piece10_2bbb = piece10_2bbbb := by decide +kernel
@[expose] def plan10_2bbbb : Plan := (.curve 1158)
theorem leaf10_2bbbb : check false plan10_2bbbb ⟨694006317056,721755832320,103079215104,107575508992⟩ piece10_2bbbb = true :=
  by decide +kernel

@[expose] def plan10_2bbb : Plan := .branch true plan10_2bbba plan10_2bbbb
theorem leaf10_2bbb : check false plan10_2bbb ⟨694006317056,721755832320,98582921216,107575508992⟩ piece10_2bbb = true :=
  fork_pass (by decide +kernel) eq10_2bbba eq10_2bbbb leaf10_2bbba leaf10_2bbbb

@[expose] def plan10_2bb : Plan := .branch false plan10_2bba plan10_2bbb
theorem leaf10_2bb : check false plan10_2bb ⟨666256801792,721755832320,98582921216,107575508992⟩ piece10_2bb = true :=
  fork_pass (by decide +kernel) eq10_2bba eq10_2bbb leaf10_2bba leaf10_2bbb

@[expose] def plan10_2b : Plan := .branch true plan10_2ba plan10_2bb
theorem leaf10_2b : check false plan10_2b ⟨666256801792,721755832320,89590333440,107575508992⟩ piece10_2b = true :=
  fork_pass (by decide +kernel) eq10_2ba eq10_2bb leaf10_2ba leaf10_2bb

@[expose] def plan10_2 : Plan := .branch true plan10_2a plan10_2b
theorem leaf10_2 : check false plan10_2 ⟨666256801792,721755832320,71605157888,107575508992⟩ base10_2 = true :=
  fork_pass (by decide +kernel) eq10_2a eq10_2b leaf10_2a leaf10_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
