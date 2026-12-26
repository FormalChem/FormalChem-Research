module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F025
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F025
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece3_2a : ℕ := eval% splitWord true false base3_2
theorem eq3_2a : splitWord true false base3_2 = piece3_2a := by decide +kernel
@[expose] def piece3_2aa : ℕ := eval% splitWord true false piece3_2a
theorem eq3_2aa : splitWord true false piece3_2a = piece3_2aa := by decide +kernel
@[expose] def piece3_2aaa : ℕ := eval% splitWord true false piece3_2aa
theorem eq3_2aaa : splitWord true false piece3_2aa = piece3_2aaa := by decide +kernel
@[expose] def piece3_2aaaa : ℕ := eval% splitWord false false piece3_2aaa
theorem eq3_2aaaa : splitWord false false piece3_2aaa = piece3_2aaaa := by decide +kernel
@[expose] def piece3_2aaaaa : ℕ := eval% splitWord true false piece3_2aaaa
theorem eq3_2aaaaa : splitWord true false piece3_2aaaa = piece3_2aaaaa := by decide +kernel
@[expose] def plan3_2aaaaa : Plan := (.branch false (.curve 1575) (.branch true (.curve 2107) (.branch false (.curve 2268) (.branch true (.branch false (.curve 2734) (.curve 2791)) (.curve 2700)))))
theorem leaf3_2aaaaa : check false plan3_2aaaaa ⟨213339078656,248202133504,71605157888,73853304832⟩ piece3_2aaaaa = true :=
  by decide +kernel

@[expose] def piece3_2aaaab : ℕ := eval% splitWord true true piece3_2aaaa
theorem eq3_2aaaab : splitWord true true piece3_2aaaa = piece3_2aaaab := by decide +kernel
@[expose] def plan3_2aaaab : Plan := (.branch false (.branch true (.branch false (.curve 2228) (.curve 2302)) (.curve 2162)) (.branch true (.branch false (.branch true (.curve 2584) (.curve 2655)) (.curve 2321)) (.curve 2193)))
theorem leaf3_2aaaab : check false plan3_2aaaab ⟨213339078656,248202133504,73853304832,76101451776⟩ piece3_2aaaab = true :=
  by decide +kernel

@[expose] def plan3_2aaaa : Plan := .branch true plan3_2aaaaa plan3_2aaaab
theorem leaf3_2aaaa : check false plan3_2aaaa ⟨213339078656,248202133504,71605157888,76101451776⟩ piece3_2aaaa = true :=
  fork_pass (by decide +kernel) eq3_2aaaaa eq3_2aaaab leaf3_2aaaaa leaf3_2aaaab

@[expose] def piece3_2aaab : ℕ := eval% splitWord false true piece3_2aaa
theorem eq3_2aaab : splitWord false true piece3_2aaa = piece3_2aaab := by decide +kernel
@[expose] def piece3_2aaaba : ℕ := eval% splitWord true false piece3_2aaab
theorem eq3_2aaaba : splitWord true false piece3_2aaab = piece3_2aaaba := by decide +kernel
@[expose] def plan3_2aaaba : Plan := (.branch false (.branch true (.branch false (.curve 2225) (.curve 2297)) (.curve 2152)) (.branch true (.curve 2113) (.curve 2185)))
theorem leaf3_2aaaba : check false plan3_2aaaba ⟨248202133504,283065188352,71605157888,73853304832⟩ piece3_2aaaba = true :=
  by decide +kernel

@[expose] def piece3_2aaabb : ℕ := eval% splitWord true true piece3_2aaab
theorem eq3_2aaabb : splitWord true true piece3_2aaab = piece3_2aaabb := by decide +kernel
@[expose] def plan3_2aaabb : Plan := (.branch false (.branch true (.curve 2093) (.curve 2172)) (.curve 1687))
theorem leaf3_2aaabb : check false plan3_2aaabb ⟨248202133504,283065188352,73853304832,76101451776⟩ piece3_2aaabb = true :=
  by decide +kernel

@[expose] def plan3_2aaab : Plan := .branch true plan3_2aaaba plan3_2aaabb
theorem leaf3_2aaab : check false plan3_2aaab ⟨248202133504,283065188352,71605157888,76101451776⟩ piece3_2aaab = true :=
  fork_pass (by decide +kernel) eq3_2aaaba eq3_2aaabb leaf3_2aaaba leaf3_2aaabb

@[expose] def plan3_2aaa : Plan := .branch false plan3_2aaaa plan3_2aaab
theorem leaf3_2aaa : check false plan3_2aaa ⟨213339078656,283065188352,71605157888,76101451776⟩ piece3_2aaa = true :=
  fork_pass (by decide +kernel) eq3_2aaaa eq3_2aaab leaf3_2aaaa leaf3_2aaab

@[expose] def piece3_2aab : ℕ := eval% splitWord true true piece3_2aa
theorem eq3_2aab : splitWord true true piece3_2aa = piece3_2aab := by decide +kernel
@[expose] def plan3_2aab : Plan := (.branch false (.curve 872) (.branch true (.curve 1470) (.curve 1550)))
theorem leaf3_2aab : check false plan3_2aab ⟨213339078656,283065188352,76101451776,80597745664⟩ piece3_2aab = true :=
  by decide +kernel

@[expose] def plan3_2aa : Plan := .branch true plan3_2aaa plan3_2aab
theorem leaf3_2aa : check false plan3_2aa ⟨213339078656,283065188352,71605157888,80597745664⟩ piece3_2aa = true :=
  fork_pass (by decide +kernel) eq3_2aaa eq3_2aab leaf3_2aaa leaf3_2aab

@[expose] def piece3_2ab : ℕ := eval% splitWord true true piece3_2a
theorem eq3_2ab : splitWord true true piece3_2a = piece3_2ab := by decide +kernel
@[expose] def plan3_2ab : Plan := (.curve 578)
theorem leaf3_2ab : check false plan3_2ab ⟨213339078656,283065188352,80597745664,89590333440⟩ piece3_2ab = true :=
  by decide +kernel

@[expose] def plan3_2a : Plan := .branch true plan3_2aa plan3_2ab
theorem leaf3_2a : check false plan3_2a ⟨213339078656,283065188352,71605157888,89590333440⟩ piece3_2a = true :=
  fork_pass (by decide +kernel) eq3_2aa eq3_2ab leaf3_2aa leaf3_2ab

@[expose] def piece3_2b : ℕ := eval% splitWord true true base3_2
theorem eq3_2b : splitWord true true base3_2 = piece3_2b := by decide +kernel
@[expose] def piece3_2ba : ℕ := eval% splitWord true false piece3_2b
theorem eq3_2ba : splitWord true false piece3_2b = piece3_2ba := by decide +kernel
@[expose] def piece3_2baa : ℕ := eval% splitWord true false piece3_2ba
theorem eq3_2baa : splitWord true false piece3_2ba = piece3_2baa := by decide +kernel
@[expose] def piece3_2baaa : ℕ := eval% splitWord false false piece3_2baa
theorem eq3_2baaa : splitWord false false piece3_2baa = piece3_2baaa := by decide +kernel
@[expose] def plan3_2baaa : Plan := (.branch true (.curve 1426) (.branch false (.curve 1608) (.curve 1675)))
theorem leaf3_2baaa : check false plan3_2baaa ⟨213339078656,248202133504,89590333440,94086627328⟩ piece3_2baaa = true :=
  by decide +kernel

@[expose] def piece3_2baab : ℕ := eval% splitWord false true piece3_2baa
theorem eq3_2baab : splitWord false true piece3_2baa = piece3_2baab := by decide +kernel
@[expose] def piece3_2baaba : ℕ := eval% splitWord true false piece3_2baab
theorem eq3_2baaba : splitWord true false piece3_2baab = piece3_2baaba := by decide +kernel
@[expose] def piece3_2baabaa : ℕ := eval% splitWord false false piece3_2baaba
theorem eq3_2baabaa : splitWord false false piece3_2baaba = piece3_2baabaa := by decide +kernel
@[expose] def plan3_2baabaa : Plan := (.curve 1592)
theorem leaf3_2baabaa : check false plan3_2baabaa ⟨248202133504,265633660928,89590333440,91838480384⟩ piece3_2baabaa = true :=
  by decide +kernel

@[expose] def piece3_2baabab : ℕ := eval% splitWord false true piece3_2baaba
theorem eq3_2baabab : splitWord false true piece3_2baaba = piece3_2baabab := by decide +kernel
@[expose] def piece3_2baababa : ℕ := eval% splitWord true false piece3_2baabab
theorem eq3_2baababa : splitWord true false piece3_2baabab = piece3_2baababa := by decide +kernel
@[expose] def plan3_2baababa : Plan := (.branch false (.curve 2241) (.branch true (.curve 2625) (.branch false (.curve 2760) (.branch true (.curve 2984) (.branch false (.curve 3130) (.curve 3193))))))
theorem leaf3_2baababa : check false plan3_2baababa ⟨265633660928,283065188352,89590333440,90714406912⟩ piece3_2baababa = true :=
  by decide +kernel

@[expose] def piece3_2baababb : ℕ := eval% splitWord true true piece3_2baabab
theorem eq3_2baababb : splitWord true true piece3_2baabab = piece3_2baababb := by decide +kernel
@[expose] def piece3_2baababba : ℕ := eval% splitWord false false piece3_2baababb
theorem eq3_2baababba : splitWord false false piece3_2baababb = piece3_2baababba := by decide +kernel
@[expose] def plan3_2baababba : Plan := (.branch true (.curve 2608) (.branch false (.curve 2755) (.curve 2817)))
theorem leaf3_2baababba : check false plan3_2baababba ⟨265633660928,274349424640,90714406912,91838480384⟩ piece3_2baababba = true :=
  by decide +kernel

@[expose] def piece3_2baababbb : ℕ := eval% splitWord false true piece3_2baababb
theorem eq3_2baababbb : splitWord false true piece3_2baababb = piece3_2baababbb := by decide +kernel
@[expose] def plan3_2baababbb : Plan := (.branch true (.branch false (.branch true (.curve 2933) (.branch false (.curve 3113) (.curve 3172))) (.curve 2792)) (.curve 2701))
theorem leaf3_2baababbb : check false plan3_2baababbb ⟨274349424640,283065188352,90714406912,91838480384⟩ piece3_2baababbb = true :=
  by decide +kernel

@[expose] def plan3_2baababb : Plan := .branch false plan3_2baababba plan3_2baababbb
theorem leaf3_2baababb : check false plan3_2baababb ⟨265633660928,283065188352,90714406912,91838480384⟩ piece3_2baababb = true :=
  fork_pass (by decide +kernel) eq3_2baababba eq3_2baababbb leaf3_2baababba leaf3_2baababbb

@[expose] def plan3_2baabab : Plan := .branch true plan3_2baababa plan3_2baababb
theorem leaf3_2baabab : check false plan3_2baabab ⟨265633660928,283065188352,89590333440,91838480384⟩ piece3_2baabab = true :=
  fork_pass (by decide +kernel) eq3_2baababa eq3_2baababb leaf3_2baababa leaf3_2baababb

@[expose] def plan3_2baaba : Plan := .branch false plan3_2baabaa plan3_2baabab
theorem leaf3_2baaba : check false plan3_2baaba ⟨248202133504,283065188352,89590333440,91838480384⟩ piece3_2baaba = true :=
  fork_pass (by decide +kernel) eq3_2baabaa eq3_2baabab leaf3_2baabaa leaf3_2baabab

@[expose] def piece3_2baabb : ℕ := eval% splitWord true true piece3_2baab
theorem eq3_2baabb : splitWord true true piece3_2baab = piece3_2baabb := by decide +kernel
@[expose] def piece3_2baabba : ℕ := eval% splitWord false false piece3_2baabb
theorem eq3_2baabba : splitWord false false piece3_2baabb = piece3_2baabba := by decide +kernel
@[expose] def plan3_2baabba : Plan := (.branch true (.branch false (.curve 2233) (.curve 2306)) (.branch false (.curve 2260) (.curve 2348)))
theorem leaf3_2baabba : check false plan3_2baabba ⟨248202133504,265633660928,91838480384,94086627328⟩ piece3_2baabba = true :=
  by decide +kernel

@[expose] def piece3_2baabbb : ℕ := eval% splitWord false true piece3_2baabb
theorem eq3_2baabbb : splitWord false true piece3_2baabb = piece3_2baabbb := by decide +kernel
@[expose] def plan3_2baabbb : Plan := (.branch true (.branch false (.branch true (.curve 2588) (.curve 2660)) (.curve 2330)) (.curve 2200))
theorem leaf3_2baabbb : check false plan3_2baabbb ⟨265633660928,283065188352,91838480384,94086627328⟩ piece3_2baabbb = true :=
  by decide +kernel

@[expose] def plan3_2baabb : Plan := .branch false plan3_2baabba plan3_2baabbb
theorem leaf3_2baabb : check false plan3_2baabb ⟨248202133504,283065188352,91838480384,94086627328⟩ piece3_2baabb = true :=
  fork_pass (by decide +kernel) eq3_2baabba eq3_2baabbb leaf3_2baabba leaf3_2baabbb

@[expose] def plan3_2baab : Plan := .branch true plan3_2baaba plan3_2baabb
theorem leaf3_2baab : check false plan3_2baab ⟨248202133504,283065188352,89590333440,94086627328⟩ piece3_2baab = true :=
  fork_pass (by decide +kernel) eq3_2baaba eq3_2baabb leaf3_2baaba leaf3_2baabb

@[expose] def plan3_2baa : Plan := .branch false plan3_2baaa plan3_2baab
theorem leaf3_2baa : check false plan3_2baa ⟨213339078656,283065188352,89590333440,94086627328⟩ piece3_2baa = true :=
  fork_pass (by decide +kernel) eq3_2baaa eq3_2baab leaf3_2baaa leaf3_2baab

@[expose] def piece3_2bab : ℕ := eval% splitWord true true piece3_2ba
theorem eq3_2bab : splitWord true true piece3_2ba = piece3_2bab := by decide +kernel
@[expose] def piece3_2baba : ℕ := eval% splitWord false false piece3_2bab
theorem eq3_2baba : splitWord false false piece3_2bab = piece3_2baba := by decide +kernel
@[expose] def piece3_2babaa : ℕ := eval% splitWord true false piece3_2baba
theorem eq3_2babaa : splitWord true false piece3_2baba = piece3_2babaa := by decide +kernel
@[expose] def plan3_2babaa : Plan := (.branch false (.branch true (.curve 2073) (.branch false (.curve 2255) (.curve 2340))) (.branch true (.curve 2109) (.branch false (.curve 2269) (.curve 2359))))
theorem leaf3_2babaa : check false plan3_2babaa ⟨213339078656,248202133504,94086627328,96334774272⟩ piece3_2babaa = true :=
  by decide +kernel

@[expose] def piece3_2babab : ℕ := eval% splitWord true true piece3_2baba
theorem eq3_2babab : splitWord true true piece3_2baba = piece3_2babab := by decide +kernel
@[expose] def piece3_2bababa : ℕ := eval% splitWord false false piece3_2babab
theorem eq3_2bababa : splitWord false false piece3_2babab = piece3_2bababa := by decide +kernel
@[expose] def piece3_2bababaa : ℕ := eval% splitWord true false piece3_2bababa
theorem eq3_2bababaa : splitWord true false piece3_2bababa = piece3_2bababaa := by decide +kernel
@[expose] def plan3_2bababaa : Plan := (.branch false (.branch true (.curve 2578) (.branch false (.curve 2745) (.curve 2805))) (.curve 2303))
theorem leaf3_2bababaa : check false plan3_2bababaa ⟨213339078656,230770606080,96334774272,97458847744⟩ piece3_2bababaa = true :=
  by decide +kernel

@[expose] def piece3_2bababab : ℕ := eval% splitWord true true piece3_2bababa
theorem eq3_2bababab : splitWord true true piece3_2bababa = piece3_2bababab := by decide +kernel
@[expose] def plan3_2bababab : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2926) (.branch false (.curve 3111) (.curve 3171))) (.curve 2780)) (.curve 2674)) (.curve 2347))
theorem leaf3_2bababab : check false plan3_2bababab ⟨213339078656,230770606080,97458847744,98582921216⟩ piece3_2bababab = true :=
  by decide +kernel

@[expose] def plan3_2bababa : Plan := .branch true plan3_2bababaa plan3_2bababab
theorem leaf3_2bababa : check false plan3_2bababa ⟨213339078656,230770606080,96334774272,98582921216⟩ piece3_2bababa = true :=
  fork_pass (by decide +kernel) eq3_2bababaa eq3_2bababab leaf3_2bababaa leaf3_2bababab

@[expose] def piece3_2bababb : ℕ := eval% splitWord false true piece3_2babab
theorem eq3_2bababb : splitWord false true piece3_2babab = piece3_2bababb := by decide +kernel
@[expose] def plan3_2bababb : Plan := (.curve 1681)
theorem leaf3_2bababb : check false plan3_2bababb ⟨230770606080,248202133504,96334774272,98582921216⟩ piece3_2bababb = true :=
  by decide +kernel

@[expose] def plan3_2babab : Plan := .branch false plan3_2bababa plan3_2bababb
theorem leaf3_2babab : check false plan3_2babab ⟨213339078656,248202133504,96334774272,98582921216⟩ piece3_2babab = true :=
  fork_pass (by decide +kernel) eq3_2bababa eq3_2bababb leaf3_2bababa leaf3_2bababb

@[expose] def plan3_2baba : Plan := .branch true plan3_2babaa plan3_2babab
theorem leaf3_2baba : check false plan3_2baba ⟨213339078656,248202133504,94086627328,98582921216⟩ piece3_2baba = true :=
  fork_pass (by decide +kernel) eq3_2babaa eq3_2babab leaf3_2babaa leaf3_2babab

@[expose] def piece3_2babb : ℕ := eval% splitWord false true piece3_2bab
theorem eq3_2babb : splitWord false true piece3_2bab = piece3_2babb := by decide +kernel
@[expose] def plan3_2babb : Plan := (.curve 947)
theorem leaf3_2babb : check false plan3_2babb ⟨248202133504,283065188352,94086627328,98582921216⟩ piece3_2babb = true :=
  by decide +kernel

@[expose] def plan3_2bab : Plan := .branch false plan3_2baba plan3_2babb
theorem leaf3_2bab : check false plan3_2bab ⟨213339078656,283065188352,94086627328,98582921216⟩ piece3_2bab = true :=
  fork_pass (by decide +kernel) eq3_2baba eq3_2babb leaf3_2baba leaf3_2babb

@[expose] def plan3_2ba : Plan := .branch true plan3_2baa plan3_2bab
theorem leaf3_2ba : check false plan3_2ba ⟨213339078656,283065188352,89590333440,98582921216⟩ piece3_2ba = true :=
  fork_pass (by decide +kernel) eq3_2baa eq3_2bab leaf3_2baa leaf3_2bab

@[expose] def piece3_2bb : ℕ := eval% splitWord true true piece3_2b
theorem eq3_2bb : splitWord true true piece3_2b = piece3_2bb := by decide +kernel
@[expose] def plan3_2bb : Plan := (.branch true (.curve 752) (.curve 817))
theorem leaf3_2bb : check false plan3_2bb ⟨213339078656,283065188352,98582921216,107575508992⟩ piece3_2bb = true :=
  by decide +kernel

@[expose] def plan3_2b : Plan := .branch true plan3_2ba plan3_2bb
theorem leaf3_2b : check false plan3_2b ⟨213339078656,283065188352,89590333440,107575508992⟩ piece3_2b = true :=
  fork_pass (by decide +kernel) eq3_2ba eq3_2bb leaf3_2ba leaf3_2bb

@[expose] def plan3_2 : Plan := .branch true plan3_2a plan3_2b
theorem leaf3_2 : check false plan3_2 ⟨213339078656,283065188352,71605157888,107575508992⟩ base3_2 = true :=
  fork_pass (by decide +kernel) eq3_2a eq3_2b leaf3_2a leaf3_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
