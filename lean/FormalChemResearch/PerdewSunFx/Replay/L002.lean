module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece0_2a : ℕ := eval% splitWord true false base0_2
theorem eq0_2a : splitWord true false base0_2 = piece0_2a := by decide +kernel
@[expose] def piece0_2aa : ℕ := eval% splitWord true false piece0_2a
theorem eq0_2aa : splitWord true false piece0_2a = piece0_2aa := by decide +kernel
@[expose] def piece0_2aaa : ℕ := eval% splitWord true false piece0_2aa
theorem eq0_2aaa : splitWord true false piece0_2aa = piece0_2aaa := by decide +kernel
@[expose] def plan0_2aaa : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2070) (.curve 2143)) (.curve 1639)) (.branch false (.curve 1607) (.curve 1674))) (.curve 909))
theorem leaf0_2aaa : check false plan0_2aaa ⟨0,71538049024,71605157888,76101451776⟩ piece0_2aaa = true :=
  by decide +kernel

@[expose] def piece0_2aab : ℕ := eval% splitWord true true piece0_2aa
theorem eq0_2aab : splitWord true true piece0_2aa = piece0_2aab := by decide +kernel
@[expose] def piece0_2aaba : ℕ := eval% splitWord false false piece0_2aab
theorem eq0_2aaba : splitWord false false piece0_2aab = piece0_2aaba := by decide +kernel
@[expose] def plan0_2aaba : Plan := (.branch true (.curve 1443) (.branch false (.curve 1617) (.branch true (.curve 2125) (.branch false (.curve 2280) (.curve 2369)))))
theorem leaf0_2aaba : check false plan0_2aaba ⟨0,35769024512,76101451776,80597745664⟩ piece0_2aaba = true :=
  by decide +kernel

@[expose] def piece0_2aabb : ℕ := eval% splitWord false true piece0_2aab
theorem eq0_2aabb : splitWord false true piece0_2aab = piece0_2aabb := by decide +kernel
@[expose] def plan0_2aabb : Plan := (.branch true (.branch false (.curve 1598) (.curve 1668)) (.branch false (.branch true (.curve 2100) (.curve 2175)) (.curve 1694)))
theorem leaf0_2aabb : check false plan0_2aabb ⟨35769024512,71538049024,76101451776,80597745664⟩ piece0_2aabb = true :=
  by decide +kernel

@[expose] def plan0_2aab : Plan := .branch false plan0_2aaba plan0_2aabb
theorem leaf0_2aab : check false plan0_2aab ⟨0,71538049024,76101451776,80597745664⟩ piece0_2aab = true :=
  fork_pass (by decide +kernel) eq0_2aaba eq0_2aabb leaf0_2aaba leaf0_2aabb

@[expose] def plan0_2aa : Plan := .branch true plan0_2aaa plan0_2aab
theorem leaf0_2aa : check false plan0_2aa ⟨0,71538049024,71605157888,80597745664⟩ piece0_2aa = true :=
  fork_pass (by decide +kernel) eq0_2aaa eq0_2aab leaf0_2aaa leaf0_2aab

@[expose] def piece0_2ab : ℕ := eval% splitWord true true piece0_2a
theorem eq0_2ab : splitWord true true piece0_2a = piece0_2ab := by decide +kernel
@[expose] def piece0_2aba : ℕ := eval% splitWord true false piece0_2ab
theorem eq0_2aba : splitWord true false piece0_2ab = piece0_2aba := by decide +kernel
@[expose] def piece0_2abaa : ℕ := eval% splitWord false false piece0_2aba
theorem eq0_2abaa : splitWord false false piece0_2aba = piece0_2abaa := by decide +kernel
@[expose] def piece0_2abaaa : ℕ := eval% splitWord true false piece0_2abaa
theorem eq0_2abaaa : splitWord true false piece0_2abaa = piece0_2abaaa := by decide +kernel
@[expose] def piece0_2abaaaa : ℕ := eval% splitWord false false piece0_2abaaa
theorem eq0_2abaaaa : splitWord false false piece0_2abaaa = piece0_2abaaaa := by decide +kernel
@[expose] def plan0_2abaaaa : Plan := (.branch true (.branch false (.branch true (.curve 2571) (.curve 2644)) (.branch true (.curve 2616) (.curve 2683))) (.branch false (.branch true (.curve 2590) (.curve 2666)) (.curve 2337)))
theorem leaf0_2abaaaa : check false plan0_2abaaaa ⟨0,17884512256,80597745664,82845892608⟩ piece0_2abaaaa = true :=
  by decide +kernel

@[expose] def piece0_2abaaab : ℕ := eval% splitWord false true piece0_2abaaa
theorem eq0_2abaaab : splitWord false true piece0_2abaaa = piece0_2abaaab := by decide +kernel
@[expose] def plan0_2abaaab : Plan := (.curve 1643)
theorem leaf0_2abaaab : check false plan0_2abaaab ⟨17884512256,35769024512,80597745664,82845892608⟩ piece0_2abaaab = true :=
  by decide +kernel

@[expose] def plan0_2abaaa : Plan := .branch false plan0_2abaaaa plan0_2abaaab
theorem leaf0_2abaaa : check false plan0_2abaaa ⟨0,35769024512,80597745664,82845892608⟩ piece0_2abaaa = true :=
  fork_pass (by decide +kernel) eq0_2abaaaa eq0_2abaaab leaf0_2abaaaa leaf0_2abaaab

@[expose] def piece0_2abaab : ℕ := eval% splitWord true true piece0_2abaa
theorem eq0_2abaab : splitWord true true piece0_2abaa = piece0_2abaab := by decide +kernel
@[expose] def plan0_2abaab : Plan := (.branch false (.curve 1609) (.branch true (.branch false (.branch true (.curve 2585) (.curve 2656)) (.curve 2323)) (.branch false (.curve 2276) (.branch true (.curve 2635) (.curve 2702)))))
theorem leaf0_2abaab : check false plan0_2abaab ⟨0,35769024512,82845892608,85094039552⟩ piece0_2abaab = true :=
  by decide +kernel

@[expose] def plan0_2abaa : Plan := .branch true plan0_2abaaa plan0_2abaab
theorem leaf0_2abaa : check false plan0_2abaa ⟨0,35769024512,80597745664,85094039552⟩ piece0_2abaa = true :=
  fork_pass (by decide +kernel) eq0_2abaaa eq0_2abaab leaf0_2abaaa leaf0_2abaab

@[expose] def piece0_2abab : ℕ := eval% splitWord false true piece0_2aba
theorem eq0_2abab : splitWord false true piece0_2aba = piece0_2abab := by decide +kernel
@[expose] def plan0_2abab : Plan := (.curve 921)
theorem leaf0_2abab : check false plan0_2abab ⟨35769024512,71538049024,80597745664,85094039552⟩ piece0_2abab = true :=
  by decide +kernel

@[expose] def plan0_2aba : Plan := .branch false plan0_2abaa plan0_2abab
theorem leaf0_2aba : check false plan0_2aba ⟨0,71538049024,80597745664,85094039552⟩ piece0_2aba = true :=
  fork_pass (by decide +kernel) eq0_2abaa eq0_2abab leaf0_2abaa leaf0_2abab

@[expose] def piece0_2abb : ℕ := eval% splitWord true true piece0_2ab
theorem eq0_2abb : splitWord true true piece0_2ab = piece0_2abb := by decide +kernel
@[expose] def piece0_2abba : ℕ := eval% splitWord false false piece0_2abb
theorem eq0_2abba : splitWord false false piece0_2abb = piece0_2abba := by decide +kernel
@[expose] def plan0_2abba : Plan := (.curve 877)
theorem leaf0_2abba : check false plan0_2abba ⟨0,35769024512,85094039552,89590333440⟩ piece0_2abba = true :=
  by decide +kernel

@[expose] def piece0_2abbb : ℕ := eval% splitWord false true piece0_2abb
theorem eq0_2abbb : splitWord false true piece0_2abb = piece0_2abbb := by decide +kernel
@[expose] def piece0_2abbba : ℕ := eval% splitWord true false piece0_2abbb
theorem eq0_2abbba : splitWord true false piece0_2abbb = piece0_2abbba := by decide +kernel
@[expose] def plan0_2abbba : Plan := (.branch false (.branch true (.branch false (.curve 2227) (.curve 2300)) (.curve 2158)) (.branch true (.curve 2117) (.curve 2188)))
theorem leaf0_2abbba : check false plan0_2abbba ⟨35769024512,71538049024,85094039552,87342186496⟩ piece0_2abbba = true :=
  by decide +kernel

@[expose] def piece0_2abbbb : ℕ := eval% splitWord true true piece0_2abbb
theorem eq0_2abbbb : splitWord true true piece0_2abbb = piece0_2abbbb := by decide +kernel
@[expose] def plan0_2abbbb : Plan := (.branch false (.curve 1631) (.branch true (.curve 2131) (.branch false (.curve 2286) (.curve 2373))))
theorem leaf0_2abbbb : check false plan0_2abbbb ⟨35769024512,71538049024,87342186496,89590333440⟩ piece0_2abbbb = true :=
  by decide +kernel

@[expose] def plan0_2abbb : Plan := .branch true plan0_2abbba plan0_2abbbb
theorem leaf0_2abbb : check false plan0_2abbb ⟨35769024512,71538049024,85094039552,89590333440⟩ piece0_2abbb = true :=
  fork_pass (by decide +kernel) eq0_2abbba eq0_2abbbb leaf0_2abbba leaf0_2abbbb

@[expose] def plan0_2abb : Plan := .branch false plan0_2abba plan0_2abbb
theorem leaf0_2abb : check false plan0_2abb ⟨0,71538049024,85094039552,89590333440⟩ piece0_2abb = true :=
  fork_pass (by decide +kernel) eq0_2abba eq0_2abbb leaf0_2abba leaf0_2abbb

@[expose] def plan0_2ab : Plan := .branch true plan0_2aba plan0_2abb
theorem leaf0_2ab : check false plan0_2ab ⟨0,71538049024,80597745664,89590333440⟩ piece0_2ab = true :=
  fork_pass (by decide +kernel) eq0_2aba eq0_2abb leaf0_2aba leaf0_2abb

@[expose] def plan0_2a : Plan := .branch true plan0_2aa plan0_2ab
theorem leaf0_2a : check false plan0_2a ⟨0,71538049024,71605157888,89590333440⟩ piece0_2a = true :=
  fork_pass (by decide +kernel) eq0_2aa eq0_2ab leaf0_2aa leaf0_2ab

@[expose] def piece0_2b : ℕ := eval% splitWord true true base0_2
theorem eq0_2b : splitWord true true base0_2 = piece0_2b := by decide +kernel
@[expose] def piece0_2ba : ℕ := eval% splitWord true false piece0_2b
theorem eq0_2ba : splitWord true false piece0_2b = piece0_2ba := by decide +kernel
@[expose] def piece0_2baa : ℕ := eval% splitWord true false piece0_2ba
theorem eq0_2baa : splitWord true false piece0_2ba = piece0_2baa := by decide +kernel
@[expose] def piece0_2baaa : ℕ := eval% splitWord false false piece0_2baa
theorem eq0_2baaa : splitWord false false piece0_2baa = piece0_2baaa := by decide +kernel
@[expose] def piece0_2baaaa : ℕ := eval% splitWord true false piece0_2baaa
theorem eq0_2baaaa : splitWord true false piece0_2baaa = piece0_2baaaa := by decide +kernel
@[expose] def plan0_2baaaa : Plan := (.curve 1425)
theorem leaf0_2baaaa : check false plan0_2baaaa ⟨0,35769024512,89590333440,91838480384⟩ piece0_2baaaa = true :=
  by decide +kernel

@[expose] def piece0_2baaab : ℕ := eval% splitWord true true piece0_2baaa
theorem eq0_2baaab : splitWord true true piece0_2baaa = piece0_2baaab := by decide +kernel
@[expose] def plan0_2baaab : Plan := (.branch false (.branch true (.curve 2085) (.branch false (.branch true (.curve 2595) (.curve 2672)) (.curve 2345))) (.branch true (.branch false (.curve 2247) (.curve 2322)) (.curve 2194)))
theorem leaf0_2baaab : check false plan0_2baaab ⟨0,35769024512,91838480384,94086627328⟩ piece0_2baaab = true :=
  by decide +kernel

@[expose] def plan0_2baaa : Plan := .branch true plan0_2baaaa plan0_2baaab
theorem leaf0_2baaa : check false plan0_2baaa ⟨0,35769024512,89590333440,94086627328⟩ piece0_2baaa = true :=
  fork_pass (by decide +kernel) eq0_2baaaa eq0_2baaab leaf0_2baaaa leaf0_2baaab

@[expose] def piece0_2baab : ℕ := eval% splitWord false true piece0_2baa
theorem eq0_2baab : splitWord false true piece0_2baa = piece0_2baab := by decide +kernel
@[expose] def plan0_2baab : Plan := (.branch true (.branch false (.branch true (.curve 2077) (.curve 2153)) (.curve 1661)) (.branch false (.curve 1622) (.curve 1688)))
theorem leaf0_2baab : check false plan0_2baab ⟨35769024512,71538049024,89590333440,94086627328⟩ piece0_2baab = true :=
  by decide +kernel

@[expose] def plan0_2baa : Plan := .branch false plan0_2baaa plan0_2baab
theorem leaf0_2baa : check false plan0_2baa ⟨0,71538049024,89590333440,94086627328⟩ piece0_2baa = true :=
  fork_pass (by decide +kernel) eq0_2baaa eq0_2baab leaf0_2baaa leaf0_2baab

@[expose] def piece0_2bab : ℕ := eval% splitWord true true piece0_2ba
theorem eq0_2bab : splitWord true true piece0_2ba = piece0_2bab := by decide +kernel
@[expose] def piece0_2baba : ℕ := eval% splitWord false false piece0_2bab
theorem eq0_2baba : splitWord false false piece0_2bab = piece0_2baba := by decide +kernel
@[expose] def piece0_2babaa : ℕ := eval% splitWord true false piece0_2baba
theorem eq0_2babaa : splitWord true false piece0_2baba = piece0_2babaa := by decide +kernel
@[expose] def plan0_2babaa : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2574) (.curve 2647)) (.curve 2292)) (.curve 2148)) (.curve 1651))
theorem leaf0_2babaa : check false plan0_2babaa ⟨0,35769024512,94086627328,96334774272⟩ piece0_2babaa = true :=
  by decide +kernel

@[expose] def piece0_2babab : ℕ := eval% splitWord true true piece0_2baba
theorem eq0_2babab : splitWord true true piece0_2baba = piece0_2babab := by decide +kernel
@[expose] def plan0_2babab : Plan := (.branch false (.branch true (.curve 2088) (.curve 2165)) (.branch true (.branch false (.curve 2249) (.branch true (.curve 2626) (.curve 2691))) (.curve 2197)))
theorem leaf0_2babab : check false plan0_2babab ⟨0,35769024512,96334774272,98582921216⟩ piece0_2babab = true :=
  by decide +kernel

@[expose] def plan0_2baba : Plan := .branch true plan0_2babaa plan0_2babab
theorem leaf0_2baba : check false plan0_2baba ⟨0,35769024512,94086627328,98582921216⟩ piece0_2baba = true :=
  fork_pass (by decide +kernel) eq0_2babaa eq0_2babab leaf0_2babaa leaf0_2babab

@[expose] def piece0_2babb : ℕ := eval% splitWord false true piece0_2bab
theorem eq0_2babb : splitWord false true piece0_2bab = piece0_2babb := by decide +kernel
@[expose] def plan0_2babb : Plan := (.branch true (.curve 1471) (.branch false (.branch true (.curve 2101) (.branch false (.curve 2264) (.curve 2354))) (.curve 1696)))
theorem leaf0_2babb : check false plan0_2babb ⟨35769024512,71538049024,94086627328,98582921216⟩ piece0_2babb = true :=
  by decide +kernel

@[expose] def plan0_2bab : Plan := .branch false plan0_2baba plan0_2babb
theorem leaf0_2bab : check false plan0_2bab ⟨0,71538049024,94086627328,98582921216⟩ piece0_2bab = true :=
  fork_pass (by decide +kernel) eq0_2baba eq0_2babb leaf0_2baba leaf0_2babb

@[expose] def plan0_2ba : Plan := .branch true plan0_2baa plan0_2bab
theorem leaf0_2ba : check false plan0_2ba ⟨0,71538049024,89590333440,98582921216⟩ piece0_2ba = true :=
  fork_pass (by decide +kernel) eq0_2baa eq0_2bab leaf0_2baa leaf0_2bab

@[expose] def piece0_2bb : ℕ := eval% splitWord true true piece0_2b
theorem eq0_2bb : splitWord true true piece0_2b = piece0_2bb := by decide +kernel
@[expose] def piece0_2bba : ℕ := eval% splitWord true false piece0_2bb
theorem eq0_2bba : splitWord true false piece0_2bb = piece0_2bba := by decide +kernel
@[expose] def plan0_2bba : Plan := (.branch false (.branch true (.branch false (.curve 1579) (.curve 1646)) (.curve 1515)) (.branch true (.branch false (.curve 1594) (.curve 1663)) (.curve 1542)))
theorem leaf0_2bba : check false plan0_2bba ⟨0,71538049024,98582921216,103079215104⟩ piece0_2bba = true :=
  by decide +kernel

@[expose] def piece0_2bbb : ℕ := eval% splitWord true true piece0_2bb
theorem eq0_2bbb : splitWord true true piece0_2bb = piece0_2bbb := by decide +kernel
@[expose] def plan0_2bbb : Plan := (.branch false (.curve 885) (.curve 956))
theorem leaf0_2bbb : check false plan0_2bbb ⟨0,71538049024,103079215104,107575508992⟩ piece0_2bbb = true :=
  by decide +kernel

@[expose] def plan0_2bb : Plan := .branch true plan0_2bba plan0_2bbb
theorem leaf0_2bb : check false plan0_2bb ⟨0,71538049024,98582921216,107575508992⟩ piece0_2bb = true :=
  fork_pass (by decide +kernel) eq0_2bba eq0_2bbb leaf0_2bba leaf0_2bbb

@[expose] def plan0_2b : Plan := .branch true plan0_2ba plan0_2bb
theorem leaf0_2b : check false plan0_2b ⟨0,71538049024,89590333440,107575508992⟩ piece0_2b = true :=
  fork_pass (by decide +kernel) eq0_2ba eq0_2bb leaf0_2ba leaf0_2bb

@[expose] def plan0_2 : Plan := .branch true plan0_2a plan0_2b
theorem leaf0_2 : check false plan0_2 ⟨0,71538049024,71605157888,107575508992⟩ base0_2 = true :=
  fork_pass (by decide +kernel) eq0_2a eq0_2b leaf0_2a leaf0_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
