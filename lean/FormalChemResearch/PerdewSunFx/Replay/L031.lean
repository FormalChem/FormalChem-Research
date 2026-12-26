module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F017
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F017
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece2_2a : ℕ := eval% splitWord true false base2_2
theorem eq2_2a : splitWord true false base2_2 = piece2_2a := by decide +kernel
@[expose] def piece2_2aa : ℕ := eval% splitWord true false piece2_2a
theorem eq2_2aa : splitWord true false piece2_2a = piece2_2aa := by decide +kernel
@[expose] def plan2_2aa : Plan := (.branch true (.branch false (.curve 838) (.branch true (.branch false (.curve 1591) (.curve 1660)) (.curve 1536))) (.branch false (.curve 870) (.branch true (.curve 1468) (.curve 1548))))
theorem leaf2_2aa : check false plan2_2aa ⟨142740553728,213339078656,71605157888,80597745664⟩ piece2_2aa = true :=
  by decide +kernel

@[expose] def piece2_2ab : ℕ := eval% splitWord true true piece2_2a
theorem eq2_2ab : splitWord true true piece2_2a = piece2_2ab := by decide +kernel
@[expose] def piece2_2aba : ℕ := eval% splitWord true false piece2_2ab
theorem eq2_2aba : splitWord true false piece2_2ab = piece2_2aba := by decide +kernel
@[expose] def plan2_2aba : Plan := (.branch false (.branch true (.branch false (.curve 1578) (.curve 1644)) (.curve 1512)) (.branch true (.curve 1458) (.curve 1541)))
theorem leaf2_2aba : check false plan2_2aba ⟨142740553728,213339078656,80597745664,85094039552⟩ piece2_2aba = true :=
  by decide +kernel

@[expose] def piece2_2abb : ℕ := eval% splitWord true true piece2_2ab
theorem eq2_2abb : splitWord true true piece2_2ab = piece2_2abb := by decide +kernel
@[expose] def plan2_2abb : Plan := (.branch false (.curve 879) (.branch true (.curve 1478) (.curve 1552)))
theorem leaf2_2abb : check false plan2_2abb ⟨142740553728,213339078656,85094039552,89590333440⟩ piece2_2abb = true :=
  by decide +kernel

@[expose] def plan2_2ab : Plan := .branch true plan2_2aba plan2_2abb
theorem leaf2_2ab : check false plan2_2ab ⟨142740553728,213339078656,80597745664,89590333440⟩ piece2_2ab = true :=
  fork_pass (by decide +kernel) eq2_2aba eq2_2abb leaf2_2aba leaf2_2abb

@[expose] def plan2_2a : Plan := .branch true plan2_2aa plan2_2ab
theorem leaf2_2a : check false plan2_2a ⟨142740553728,213339078656,71605157888,89590333440⟩ piece2_2a = true :=
  fork_pass (by decide +kernel) eq2_2aa eq2_2ab leaf2_2aa leaf2_2ab

@[expose] def piece2_2b : ℕ := eval% splitWord true true base2_2
theorem eq2_2b : splitWord true true base2_2 = piece2_2b := by decide +kernel
@[expose] def piece2_2ba : ℕ := eval% splitWord true false piece2_2b
theorem eq2_2ba : splitWord true false piece2_2b = piece2_2ba := by decide +kernel
@[expose] def piece2_2baa : ℕ := eval% splitWord true false piece2_2ba
theorem eq2_2baa : splitWord true false piece2_2ba = piece2_2baa := by decide +kernel
@[expose] def plan2_2baa : Plan := (.curve 738)
theorem leaf2_2baa : check false plan2_2baa ⟨142740553728,213339078656,89590333440,94086627328⟩ piece2_2baa = true :=
  by decide +kernel

@[expose] def piece2_2bab : ℕ := eval% splitWord true true piece2_2ba
theorem eq2_2bab : splitWord true true piece2_2ba = piece2_2bab := by decide +kernel
@[expose] def piece2_2baba : ℕ := eval% splitWord false false piece2_2bab
theorem eq2_2baba : splitWord false false piece2_2bab = piece2_2baba := by decide +kernel
@[expose] def plan2_2baba : Plan := (.branch true (.curve 1445) (.curve 1524))
theorem leaf2_2baba : check false plan2_2baba ⟨142740553728,178039816192,94086627328,98582921216⟩ piece2_2baba = true :=
  by decide +kernel

@[expose] def piece2_2babb : ℕ := eval% splitWord false true piece2_2bab
theorem eq2_2babb : splitWord false true piece2_2bab = piece2_2babb := by decide +kernel
@[expose] def piece2_2babba : ℕ := eval% splitWord true false piece2_2babb
theorem eq2_2babba : splitWord true false piece2_2babb = piece2_2babba := by decide +kernel
@[expose] def plan2_2babba : Plan := (.curve 1473)
theorem leaf2_2babba : check false plan2_2babba ⟨178039816192,213339078656,94086627328,96334774272⟩ piece2_2babba = true :=
  by decide +kernel

@[expose] def piece2_2babbb : ℕ := eval% splitWord true true piece2_2babb
theorem eq2_2babbb : splitWord true true piece2_2babb = piece2_2babbb := by decide +kernel
@[expose] def piece2_2babbba : ℕ := eval% splitWord false false piece2_2babbb
theorem eq2_2babbba : splitWord false false piece2_2babbb = piece2_2babbba := by decide +kernel
@[expose] def plan2_2babbba : Plan := (.curve 1627)
theorem leaf2_2babbba : check false plan2_2babbba ⟨178039816192,195689447424,96334774272,98582921216⟩ piece2_2babbba = true :=
  by decide +kernel

@[expose] def piece2_2babbbb : ℕ := eval% splitWord false true piece2_2babbb
theorem eq2_2babbbb : splitWord false true piece2_2babbb = piece2_2babbbb := by decide +kernel
@[expose] def plan2_2babbbb : Plan := (.branch true (.curve 2129) (.branch false (.curve 2285) (.branch true (.branch false (.curve 2739) (.curve 2798)) (.branch false (.curve 2767) (.branch true (.curve 2988) (.curve 3067))))))
theorem leaf2_2babbbb : check false plan2_2babbbb ⟨195689447424,213339078656,96334774272,98582921216⟩ piece2_2babbbb = true :=
  by decide +kernel

@[expose] def plan2_2babbb : Plan := .branch false plan2_2babbba plan2_2babbbb
theorem leaf2_2babbb : check false plan2_2babbb ⟨178039816192,213339078656,96334774272,98582921216⟩ piece2_2babbb = true :=
  fork_pass (by decide +kernel) eq2_2babbba eq2_2babbbb leaf2_2babbba leaf2_2babbbb

@[expose] def plan2_2babb : Plan := .branch true plan2_2babba plan2_2babbb
theorem leaf2_2babb : check false plan2_2babb ⟨178039816192,213339078656,94086627328,98582921216⟩ piece2_2babb = true :=
  fork_pass (by decide +kernel) eq2_2babba eq2_2babbb leaf2_2babba leaf2_2babbb

@[expose] def plan2_2bab : Plan := .branch false plan2_2baba plan2_2babb
theorem leaf2_2bab : check false plan2_2bab ⟨142740553728,213339078656,94086627328,98582921216⟩ piece2_2bab = true :=
  fork_pass (by decide +kernel) eq2_2baba eq2_2babb leaf2_2baba leaf2_2babb

@[expose] def plan2_2ba : Plan := .branch true plan2_2baa plan2_2bab
theorem leaf2_2ba : check false plan2_2ba ⟨142740553728,213339078656,89590333440,98582921216⟩ piece2_2ba = true :=
  fork_pass (by decide +kernel) eq2_2baa eq2_2bab leaf2_2baa leaf2_2bab

@[expose] def piece2_2bb : ℕ := eval% splitWord true true piece2_2b
theorem eq2_2bb : splitWord true true piece2_2b = piece2_2bb := by decide +kernel
@[expose] def piece2_2bba : ℕ := eval% splitWord true false piece2_2bb
theorem eq2_2bba : splitWord true false piece2_2bb = piece2_2bba := by decide +kernel
@[expose] def piece2_2bbaa : ℕ := eval% splitWord false false piece2_2bba
theorem eq2_2bbaa : splitWord false false piece2_2bba = piece2_2bbaa := by decide +kernel
@[expose] def plan2_2bbaa : Plan := (.branch true (.curve 1432) (.branch false (.curve 1611) (.branch true (.curve 2121) (.branch false (.curve 2277) (.branch true (.curve 2636) (.curve 2703))))))
theorem leaf2_2bbaa : check false plan2_2bbaa ⟨142740553728,178039816192,98582921216,103079215104⟩ piece2_2bbaa = true :=
  by decide +kernel

@[expose] def piece2_2bbab : ℕ := eval% splitWord false true piece2_2bba
theorem eq2_2bbab : splitWord false true piece2_2bba = piece2_2bbab := by decide +kernel
@[expose] def piece2_2bbaba : ℕ := eval% splitWord true false piece2_2bbab
theorem eq2_2bbaba : splitWord true false piece2_2bbab = piece2_2bbaba := by decide +kernel
@[expose] def piece2_2bbabaa : ℕ := eval% splitWord false false piece2_2bbaba
theorem eq2_2bbabaa : splitWord false false piece2_2bbaba = piece2_2bbabaa := by decide +kernel
@[expose] def piece2_2bbabaaa : ℕ := eval% splitWord true false piece2_2bbabaa
theorem eq2_2bbabaaa : splitWord true false piece2_2bbabaa = piece2_2bbabaaa := by decide +kernel
@[expose] def plan2_2bbabaaa : Plan := (.curve 2078)
theorem leaf2_2bbabaaa : check false plan2_2bbabaaa ⟨178039816192,195689447424,98582921216,99706994688⟩ piece2_2bbabaaa = true :=
  by decide +kernel

@[expose] def piece2_2bbabaab : ℕ := eval% splitWord true true piece2_2bbabaa
theorem eq2_2bbabaab : splitWord true true piece2_2bbabaa = piece2_2bbabaab := by decide +kernel
@[expose] def piece2_2bbabaaba : ℕ := eval% splitWord false false piece2_2bbabaab
theorem eq2_2bbabaaba : splitWord false false piece2_2bbabaab = piece2_2bbabaaba := by decide +kernel
@[expose] def plan2_2bbabaaba : Plan := (.branch true (.curve 2593) (.curve 2670))
theorem leaf2_2bbabaaba : check false plan2_2bbabaaba ⟨178039816192,186864631808,99706994688,100831068160⟩ piece2_2bbabaaba = true :=
  by decide +kernel

@[expose] def piece2_2bbabaabb : ℕ := eval% splitWord false true piece2_2bbabaab
theorem eq2_2bbabaabb : splitWord false true piece2_2bbabaab = piece2_2bbabaabb := by decide +kernel
@[expose] def piece2_2bbabaabba : ℕ := eval% splitWord true false piece2_2bbabaabb
theorem eq2_2bbabaabba : splitWord true false piece2_2bbabaabb = piece2_2bbabaabba := by decide +kernel
@[expose] def plan2_2bbabaabba : Plan := (.branch false (.curve 2731) (.branch true (.curve 2970) (.branch false (.curve 3125) (.curve 3187))))
theorem leaf2_2bbabaabba : check false plan2_2bbabaabba ⟨186864631808,195689447424,99706994688,100269031424⟩ piece2_2bbabaabba = true :=
  by decide +kernel

@[expose] def piece2_2bbabaabbb : ℕ := eval% splitWord true true piece2_2bbabaabb
theorem eq2_2bbabaabbb : splitWord true true piece2_2bbabaabb = piece2_2bbabaabbb := by decide +kernel
@[expose] def plan2_2bbabaabbb : Plan := (.branch false (.branch true (.branch false (.curve 3091) (.curve 3147)) (.curve 3030)) (.curve 2827))
theorem leaf2_2bbabaabbb : check false plan2_2bbabaabbb ⟨186864631808,195689447424,100269031424,100831068160⟩ piece2_2bbabaabbb = true :=
  by decide +kernel

@[expose] def plan2_2bbabaabb : Plan := .branch true plan2_2bbabaabba plan2_2bbabaabbb
theorem leaf2_2bbabaabb : check false plan2_2bbabaabb ⟨186864631808,195689447424,99706994688,100831068160⟩ piece2_2bbabaabb = true :=
  fork_pass (by decide +kernel) eq2_2bbabaabba eq2_2bbabaabbb leaf2_2bbabaabba leaf2_2bbabaabbb

@[expose] def plan2_2bbabaab : Plan := .branch false plan2_2bbabaaba plan2_2bbabaabb
theorem leaf2_2bbabaab : check false plan2_2bbabaab ⟨178039816192,195689447424,99706994688,100831068160⟩ piece2_2bbabaab = true :=
  fork_pass (by decide +kernel) eq2_2bbabaaba eq2_2bbabaabb leaf2_2bbabaaba leaf2_2bbabaabb

@[expose] def plan2_2bbabaa : Plan := .branch true plan2_2bbabaaa plan2_2bbabaab
theorem leaf2_2bbabaa : check false plan2_2bbabaa ⟨178039816192,195689447424,98582921216,100831068160⟩ piece2_2bbabaa = true :=
  fork_pass (by decide +kernel) eq2_2bbabaaa eq2_2bbabaab leaf2_2bbabaaa leaf2_2bbabaab

@[expose] def piece2_2bbabab : ℕ := eval% splitWord false true piece2_2bbaba
theorem eq2_2bbabab : splitWord false true piece2_2bbaba = piece2_2bbabab := by decide +kernel
@[expose] def piece2_2bbababa : ℕ := eval% splitWord true false piece2_2bbabab
theorem eq2_2bbababa : splitWord true false piece2_2bbabab = piece2_2bbababa := by decide +kernel
@[expose] def piece2_2bbababaa : ℕ := eval% splitWord false false piece2_2bbababa
theorem eq2_2bbababaa : splitWord false false piece2_2bbababa = piece2_2bbababaa := by decide +kernel
@[expose] def plan2_2bbababaa : Plan := (.branch true (.branch false (.curve 2718) (.curve 2772)) (.branch false (.branch true (.curve 2941) (.curve 3017)) (.branch true (.branch false (.curve 3104) (.curve 3160)) (.curve 3052))))
theorem leaf2_2bbababaa : check false plan2_2bbababaa ⟨195689447424,204514263040,98582921216,99706994688⟩ piece2_2bbababaa = true :=
  by decide +kernel

@[expose] def piece2_2bbababab : ℕ := eval% splitWord false true piece2_2bbababa
theorem eq2_2bbababab : splitWord false true piece2_2bbababa = piece2_2bbababab := by decide +kernel
@[expose] def plan2_2bbababab : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 3082) (.curve 3139)) (.curve 3003)) (.curve 2785)) (.curve 2690))
theorem leaf2_2bbababab : check false plan2_2bbababab ⟨204514263040,213339078656,98582921216,99706994688⟩ piece2_2bbababab = true :=
  by decide +kernel

@[expose] def plan2_2bbababa : Plan := .branch false plan2_2bbababaa plan2_2bbababab
theorem leaf2_2bbababa : check false plan2_2bbababa ⟨195689447424,213339078656,98582921216,99706994688⟩ piece2_2bbababa = true :=
  fork_pass (by decide +kernel) eq2_2bbababaa eq2_2bbababab leaf2_2bbababaa leaf2_2bbababab

@[expose] def piece2_2bbababb : ℕ := eval% splitWord true true piece2_2bbabab
theorem eq2_2bbababb : splitWord true true piece2_2bbabab = piece2_2bbababb := by decide +kernel
@[expose] def plan2_2bbababb : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2927) (.curve 3001)) (.curve 2782)) (.curve 2678)) (.curve 2365))
theorem leaf2_2bbababb : check false plan2_2bbababb ⟨195689447424,213339078656,99706994688,100831068160⟩ piece2_2bbababb = true :=
  by decide +kernel

@[expose] def plan2_2bbabab : Plan := .branch true plan2_2bbababa plan2_2bbababb
theorem leaf2_2bbabab : check false plan2_2bbabab ⟨195689447424,213339078656,98582921216,100831068160⟩ piece2_2bbabab = true :=
  fork_pass (by decide +kernel) eq2_2bbababa eq2_2bbababb leaf2_2bbababa leaf2_2bbababb

@[expose] def plan2_2bbaba : Plan := .branch false plan2_2bbabaa plan2_2bbabab
theorem leaf2_2bbaba : check false plan2_2bbaba ⟨178039816192,213339078656,98582921216,100831068160⟩ piece2_2bbaba = true :=
  fork_pass (by decide +kernel) eq2_2bbabaa eq2_2bbabab leaf2_2bbabaa leaf2_2bbabab

@[expose] def piece2_2bbabb : ℕ := eval% splitWord true true piece2_2bbab
theorem eq2_2bbabb : splitWord true true piece2_2bbab = piece2_2bbabb := by decide +kernel
@[expose] def piece2_2bbabba : ℕ := eval% splitWord false false piece2_2bbabb
theorem eq2_2bbabba : splitWord false false piece2_2bbabb = piece2_2bbabba := by decide +kernel
@[expose] def piece2_2bbabbaa : ℕ := eval% splitWord true false piece2_2bbabba
theorem eq2_2bbabbaa : splitWord true false piece2_2bbabba = piece2_2bbabbaa := by decide +kernel
@[expose] def piece2_2bbabbaaa : ℕ := eval% splitWord false false piece2_2bbabbaa
theorem eq2_2bbabbaaa : splitWord false false piece2_2bbabbaa = piece2_2bbabbaaa := by decide +kernel
@[expose] def plan2_2bbabbaaa : Plan := (.branch true (.branch false (.curve 2717) (.branch true (.curve 2959) (.branch false (.curve 3121) (.curve 3183)))) (.branch false (.branch true (.curve 2939) (.curve 3016)) (.curve 2806)))
theorem leaf2_2bbabbaaa : check false plan2_2bbabbaaa ⟨178039816192,186864631808,100831068160,101955141632⟩ piece2_2bbabbaaa = true :=
  by decide +kernel

@[expose] def piece2_2bbabbaab : ℕ := eval% splitWord false true piece2_2bbabbaa
theorem eq2_2bbabbaab : splitWord false true piece2_2bbabbaa = piece2_2bbabbaab := by decide +kernel
@[expose] def plan2_2bbabbaab : Plan := (.curve 2307)
theorem leaf2_2bbabbaab : check false plan2_2bbabbaab ⟨186864631808,195689447424,100831068160,101955141632⟩ piece2_2bbabbaab = true :=
  by decide +kernel

@[expose] def plan2_2bbabbaa : Plan := .branch false plan2_2bbabbaaa plan2_2bbabbaab
theorem leaf2_2bbabbaa : check false plan2_2bbabbaa ⟨178039816192,195689447424,100831068160,101955141632⟩ piece2_2bbabbaa = true :=
  fork_pass (by decide +kernel) eq2_2bbabbaaa eq2_2bbabbaab leaf2_2bbabbaaa leaf2_2bbabbaab

@[expose] def piece2_2bbabbab : ℕ := eval% splitWord true true piece2_2bbabba
theorem eq2_2bbabbab : splitWord true true piece2_2bbabba = piece2_2bbabbab := by decide +kernel
@[expose] def plan2_2bbabbab : Plan := (.curve 2174)
theorem leaf2_2bbabbab : check false plan2_2bbabbab ⟨178039816192,195689447424,101955141632,103079215104⟩ piece2_2bbabbab = true :=
  by decide +kernel

@[expose] def plan2_2bbabba : Plan := .branch true plan2_2bbabbaa plan2_2bbabbab
theorem leaf2_2bbabba : check false plan2_2bbabba ⟨178039816192,195689447424,100831068160,103079215104⟩ piece2_2bbabba = true :=
  fork_pass (by decide +kernel) eq2_2bbabbaa eq2_2bbabbab leaf2_2bbabbaa leaf2_2bbabbab

@[expose] def piece2_2bbabbb : ℕ := eval% splitWord false true piece2_2bbabb
theorem eq2_2bbabbb : splitWord false true piece2_2bbabb = piece2_2bbabbb := by decide +kernel
@[expose] def plan2_2bbabbb : Plan := (.curve 1691)
theorem leaf2_2bbabbb : check false plan2_2bbabbb ⟨195689447424,213339078656,100831068160,103079215104⟩ piece2_2bbabbb = true :=
  by decide +kernel

@[expose] def plan2_2bbabb : Plan := .branch false plan2_2bbabba plan2_2bbabbb
theorem leaf2_2bbabb : check false plan2_2bbabb ⟨178039816192,213339078656,100831068160,103079215104⟩ piece2_2bbabb = true :=
  fork_pass (by decide +kernel) eq2_2bbabba eq2_2bbabbb leaf2_2bbabba leaf2_2bbabbb

@[expose] def plan2_2bbab : Plan := .branch true plan2_2bbaba plan2_2bbabb
theorem leaf2_2bbab : check false plan2_2bbab ⟨178039816192,213339078656,98582921216,103079215104⟩ piece2_2bbab = true :=
  fork_pass (by decide +kernel) eq2_2bbaba eq2_2bbabb leaf2_2bbaba leaf2_2bbabb

@[expose] def plan2_2bba : Plan := .branch false plan2_2bbaa plan2_2bbab
theorem leaf2_2bba : check false plan2_2bba ⟨142740553728,213339078656,98582921216,103079215104⟩ piece2_2bba = true :=
  fork_pass (by decide +kernel) eq2_2bbaa eq2_2bbab leaf2_2bbaa leaf2_2bbab

@[expose] def piece2_2bbb : ℕ := eval% splitWord true true piece2_2bb
theorem eq2_2bbb : splitWord true true piece2_2bb = piece2_2bbb := by decide +kernel
@[expose] def plan2_2bbb : Plan := (.branch false (.curve 886) (.curve 957))
theorem leaf2_2bbb : check false plan2_2bbb ⟨142740553728,213339078656,103079215104,107575508992⟩ piece2_2bbb = true :=
  by decide +kernel

@[expose] def plan2_2bb : Plan := .branch true plan2_2bba plan2_2bbb
theorem leaf2_2bb : check false plan2_2bb ⟨142740553728,213339078656,98582921216,107575508992⟩ piece2_2bb = true :=
  fork_pass (by decide +kernel) eq2_2bba eq2_2bbb leaf2_2bba leaf2_2bbb

@[expose] def plan2_2b : Plan := .branch true plan2_2ba plan2_2bb
theorem leaf2_2b : check false plan2_2b ⟨142740553728,213339078656,89590333440,107575508992⟩ piece2_2b = true :=
  fork_pass (by decide +kernel) eq2_2ba eq2_2bb leaf2_2ba leaf2_2bb

@[expose] def plan2_2 : Plan := .branch true plan2_2a plan2_2b
theorem leaf2_2 : check false plan2_2 ⟨142740553728,213339078656,71605157888,107575508992⟩ base2_2 = true :=
  fork_pass (by decide +kernel) eq2_2a eq2_2b leaf2_2a leaf2_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
