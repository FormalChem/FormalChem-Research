module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F110
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F110
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece15_0a : ℕ := eval% splitWord true false base15_0
theorem eq15_0a : splitWord true false base15_0 = piece15_0a := by decide +kernel
@[expose] def piece15_0aa : ℕ := eval% splitWord true false piece15_0a
theorem eq15_0aa : splitWord true false piece15_0a = piece15_0aa := by decide +kernel
@[expose] def piece15_0aaa : ℕ := eval% splitWord true false piece15_0aa
theorem eq15_0aaa : splitWord true false piece15_0aa = piece15_0aaa := by decide +kernel
@[expose] def piece15_0aaaa : ℕ := eval% splitWord true false piece15_0aaa
theorem eq15_0aaaa : splitWord true false piece15_0aaa = piece15_0aaaa := by decide +kernel
@[expose] def piece15_0aaaaa : ℕ := eval% splitWord true false piece15_0aaaa
theorem eq15_0aaaaa : splitWord true false piece15_0aaaa = piece15_0aaaaa := by decide +kernel
@[expose] def piece15_0aaaaaa : ℕ := eval% splitWord true false piece15_0aaaaa
theorem eq15_0aaaaaa : splitWord true false piece15_0aaaaa = piece15_0aaaaaa := by decide +kernel
@[expose] def piece15_0aaaaaaa : ℕ := eval% splitWord true false piece15_0aaaaaa
theorem eq15_0aaaaaaa : splitWord true false piece15_0aaaaaa = piece15_0aaaaaaa := by decide +kernel
@[expose] def plan15_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 1997619100188185)) (.pay 3643072669207731)) (.pay 4908768922354397)) (.pay 20640834142846646)) (.pay 31520034057874118)) (.pay 28044011050933722))
theorem leaf15_0aaaaaaa : check false plan15_0aaaaaaa ⟨911069937664,949187772416,0,279445504⟩ piece15_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece15_0aaaaaab : ℕ := eval% splitWord true true piece15_0aaaaaa
theorem eq15_0aaaaaab : splitWord true true piece15_0aaaaaa = piece15_0aaaaaab := by decide +kernel
@[expose] def plan15_0aaaaaab : Plan := (.pay 76483883809397406)
theorem leaf15_0aaaaaab : check false plan15_0aaaaaab ⟨911069937664,949187772416,279445504,558891008⟩ piece15_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan15_0aaaaaa : Plan := .branch true plan15_0aaaaaaa plan15_0aaaaaab
theorem leaf15_0aaaaaa : check false plan15_0aaaaaa ⟨911069937664,949187772416,0,558891008⟩ piece15_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq15_0aaaaaaa eq15_0aaaaaab leaf15_0aaaaaaa leaf15_0aaaaaab

@[expose] def piece15_0aaaaab : ℕ := eval% splitWord true true piece15_0aaaaa
theorem eq15_0aaaaab : splitWord true true piece15_0aaaaa = piece15_0aaaaab := by decide +kernel
@[expose] def plan15_0aaaaab : Plan := (.pay 208184507933970524)
theorem leaf15_0aaaaab : check false plan15_0aaaaab ⟨911069937664,949187772416,558891008,1117782016⟩ piece15_0aaaaab = true :=
  by decide +kernel

@[expose] def plan15_0aaaaa : Plan := .branch true plan15_0aaaaaa plan15_0aaaaab
theorem leaf15_0aaaaa : check false plan15_0aaaaa ⟨911069937664,949187772416,0,1117782016⟩ piece15_0aaaaa = true :=
  fork_pass (by decide +kernel) eq15_0aaaaaa eq15_0aaaaab leaf15_0aaaaaa leaf15_0aaaaab

@[expose] def piece15_0aaaab : ℕ := eval% splitWord true true piece15_0aaaa
theorem eq15_0aaaab : splitWord true true piece15_0aaaa = piece15_0aaaab := by decide +kernel
@[expose] def plan15_0aaaab : Plan := (.pay 313755878822402628)
theorem leaf15_0aaaab : check false plan15_0aaaab ⟨911069937664,949187772416,1117782016,2235564032⟩ piece15_0aaaab = true :=
  by decide +kernel

@[expose] def plan15_0aaaa : Plan := .branch true plan15_0aaaaa plan15_0aaaab
theorem leaf15_0aaaa : check false plan15_0aaaa ⟨911069937664,949187772416,0,2235564032⟩ piece15_0aaaa = true :=
  fork_pass (by decide +kernel) eq15_0aaaaa eq15_0aaaab leaf15_0aaaaa leaf15_0aaaab

@[expose] def piece15_0aaab : ℕ := eval% splitWord true true piece15_0aaa
theorem eq15_0aaab : splitWord true true piece15_0aaa = piece15_0aaab := by decide +kernel
@[expose] def plan15_0aaab : Plan := (.pay 363060695778437546)
theorem leaf15_0aaab : check false plan15_0aaab ⟨911069937664,949187772416,2235564032,4471128064⟩ piece15_0aaab = true :=
  by decide +kernel

@[expose] def plan15_0aaa : Plan := .branch true plan15_0aaaa plan15_0aaab
theorem leaf15_0aaa : check false plan15_0aaa ⟨911069937664,949187772416,0,4471128064⟩ piece15_0aaa = true :=
  fork_pass (by decide +kernel) eq15_0aaaa eq15_0aaab leaf15_0aaaa leaf15_0aaab

@[expose] def piece15_0aab : ℕ := eval% splitWord true true piece15_0aa
theorem eq15_0aab : splitWord true true piece15_0aa = piece15_0aab := by decide +kernel
@[expose] def plan15_0aab : Plan := (.pay 16080501367702967)
theorem leaf15_0aab : check false plan15_0aab ⟨911069937664,949187772416,4471128064,8942256128⟩ piece15_0aab = true :=
  by decide +kernel

@[expose] def plan15_0aa : Plan := .branch true plan15_0aaa plan15_0aab
theorem leaf15_0aa : check false plan15_0aa ⟨911069937664,949187772416,0,8942256128⟩ piece15_0aa = true :=
  fork_pass (by decide +kernel) eq15_0aaa eq15_0aab leaf15_0aaa leaf15_0aab

@[expose] def piece15_0ab : ℕ := eval% splitWord true true piece15_0a
theorem eq15_0ab : splitWord true true piece15_0a = piece15_0ab := by decide +kernel
@[expose] def plan15_0ab : Plan := (.pay 509608858905968)
theorem leaf15_0ab : check false plan15_0ab ⟨911069937664,949187772416,8942256128,17884512256⟩ piece15_0ab = true :=
  by decide +kernel

@[expose] def plan15_0a : Plan := .branch true plan15_0aa plan15_0ab
theorem leaf15_0a : check false plan15_0a ⟨911069937664,949187772416,0,17884512256⟩ piece15_0a = true :=
  fork_pass (by decide +kernel) eq15_0aa eq15_0ab leaf15_0aa leaf15_0ab

@[expose] def piece15_0b : ℕ := eval% splitWord true true base15_0
theorem eq15_0b : splitWord true true base15_0 = piece15_0b := by decide +kernel
@[expose] def piece15_0ba : ℕ := eval% splitWord true false piece15_0b
theorem eq15_0ba : splitWord true false piece15_0b = piece15_0ba := by decide +kernel
@[expose] def plan15_0ba : Plan := (.curve 543)
theorem leaf15_0ba : check false plan15_0ba ⟨911069937664,949187772416,17884512256,26826768384⟩ piece15_0ba = true :=
  by decide +kernel

@[expose] def piece15_0bb : ℕ := eval% splitWord true true piece15_0b
theorem eq15_0bb : splitWord true true piece15_0b = piece15_0bb := by decide +kernel
@[expose] def piece15_0bba : ℕ := eval% splitWord true false piece15_0bb
theorem eq15_0bba : splitWord true false piece15_0bb = piece15_0bba := by decide +kernel
@[expose] def piece15_0bbaa : ℕ := eval% splitWord false false piece15_0bba
theorem eq15_0bbaa : splitWord false false piece15_0bba = piece15_0bbaa := by decide +kernel
@[expose] def piece15_0bbaaa : ℕ := eval% splitWord true false piece15_0bbaa
theorem eq15_0bbaaa : splitWord true false piece15_0bbaa = piece15_0bbaaa := by decide +kernel
@[expose] def plan15_0bbaaa : Plan := (.branch false (.branch true (.curve 2072) (.curve 2147)) (.curve 1647))
theorem leaf15_0bbaaa : check false plan15_0bbaaa ⟨911069937664,930128855040,26826768384,29062332416⟩ piece15_0bbaaa = true :=
  by decide +kernel

@[expose] def piece15_0bbaab : ℕ := eval% splitWord true true piece15_0bbaa
theorem eq15_0bbaab : splitWord true true piece15_0bbaa = piece15_0bbaab := by decide +kernel
@[expose] def piece15_0bbaaba : ℕ := eval% splitWord false false piece15_0bbaab
theorem eq15_0bbaaba : splitWord false false piece15_0bbaab = piece15_0bbaaba := by decide +kernel
@[expose] def plan15_0bbaaba : Plan := (.curve 1613)
theorem leaf15_0bbaaba : check false plan15_0bbaaba ⟨911069937664,920599396352,29062332416,31297896448⟩ piece15_0bbaaba = true :=
  by decide +kernel

@[expose] def piece15_0bbaabb : ℕ := eval% splitWord false true piece15_0bbaab
theorem eq15_0bbaabb : splitWord false true piece15_0bbaab = piece15_0bbaabb := by decide +kernel
@[expose] def piece15_0bbaabba : ℕ := eval% splitWord true false piece15_0bbaabb
theorem eq15_0bbaabba : splitWord true false piece15_0bbaabb = piece15_0bbaabba := by decide +kernel
@[expose] def plan15_0bbaabba : Plan := (.curve 2123)
theorem leaf15_0bbaabba : check false plan15_0bbaabba ⟨920599396352,930128855040,29062332416,30180114432⟩ piece15_0bbaabba = true :=
  by decide +kernel

@[expose] def piece15_0bbaabbb : ℕ := eval% splitWord true true piece15_0bbaabb
theorem eq15_0bbaabbb : splitWord true true piece15_0bbaabb = piece15_0bbaabbb := by decide +kernel
@[expose] def piece15_0bbaabbba : ℕ := eval% splitWord false false piece15_0bbaabbb
theorem eq15_0bbaabbba : splitWord false false piece15_0bbaabbb = piece15_0bbaabbba := by decide +kernel
@[expose] def plan15_0bbaabbba : Plan := (.branch true (.curve 2610) (.curve 2679))
theorem leaf15_0bbaabbba : check false plan15_0bbaabbba ⟨920599396352,925364125696,30180114432,31297896448⟩ piece15_0bbaabbba = true :=
  by decide +kernel

@[expose] def piece15_0bbaabbbb : ℕ := eval% splitWord false true piece15_0bbaabbb
theorem eq15_0bbaabbbb : splitWord false true piece15_0bbaabbb = piece15_0bbaabbbb := by decide +kernel
@[expose] def plan15_0bbaabbbb : Plan := (.branch true (.branch false (.branch true (.curve 2936) (.curve 3011)) (.curve 2795)) (.branch false (.branch true (.branch false (.curve 3094) (.curve 3150)) (.curve 3035)) (.curve 2835)))
theorem leaf15_0bbaabbbb : check false plan15_0bbaabbbb ⟨925364125696,930128855040,30180114432,31297896448⟩ piece15_0bbaabbbb = true :=
  by decide +kernel

@[expose] def plan15_0bbaabbb : Plan := .branch false plan15_0bbaabbba plan15_0bbaabbbb
theorem leaf15_0bbaabbb : check false plan15_0bbaabbb ⟨920599396352,930128855040,30180114432,31297896448⟩ piece15_0bbaabbb = true :=
  fork_pass (by decide +kernel) eq15_0bbaabbba eq15_0bbaabbbb leaf15_0bbaabbba leaf15_0bbaabbbb

@[expose] def plan15_0bbaabb : Plan := .branch true plan15_0bbaabba plan15_0bbaabbb
theorem leaf15_0bbaabb : check false plan15_0bbaabb ⟨920599396352,930128855040,29062332416,31297896448⟩ piece15_0bbaabb = true :=
  fork_pass (by decide +kernel) eq15_0bbaabba eq15_0bbaabbb leaf15_0bbaabba leaf15_0bbaabbb

@[expose] def plan15_0bbaab : Plan := .branch false plan15_0bbaaba plan15_0bbaabb
theorem leaf15_0bbaab : check false plan15_0bbaab ⟨911069937664,930128855040,29062332416,31297896448⟩ piece15_0bbaab = true :=
  fork_pass (by decide +kernel) eq15_0bbaaba eq15_0bbaabb leaf15_0bbaaba leaf15_0bbaabb

@[expose] def plan15_0bbaa : Plan := .branch true plan15_0bbaaa plan15_0bbaab
theorem leaf15_0bbaa : check false plan15_0bbaa ⟨911069937664,930128855040,26826768384,31297896448⟩ piece15_0bbaa = true :=
  fork_pass (by decide +kernel) eq15_0bbaaa eq15_0bbaab leaf15_0bbaaa leaf15_0bbaab

@[expose] def piece15_0bbab : ℕ := eval% splitWord false true piece15_0bba
theorem eq15_0bbab : splitWord false true piece15_0bba = piece15_0bbab := by decide +kernel
@[expose] def piece15_0bbaba : ℕ := eval% splitWord true false piece15_0bbab
theorem eq15_0bbaba : splitWord true false piece15_0bbab = piece15_0bbaba := by decide +kernel
@[expose] def plan15_0bbaba : Plan := (.branch false (.branch true (.curve 2079) (.curve 2156)) (.branch true (.branch false (.curve 2242) (.curve 2316)) (.curve 2186)))
theorem leaf15_0bbaba : check false plan15_0bbaba ⟨930128855040,949187772416,26826768384,29062332416⟩ piece15_0bbaba = true :=
  by decide +kernel

@[expose] def piece15_0bbabb : ℕ := eval% splitWord true true piece15_0bbab
theorem eq15_0bbabb : splitWord true true piece15_0bbab = piece15_0bbabb := by decide +kernel
@[expose] def piece15_0bbabba : ℕ := eval% splitWord false false piece15_0bbabb
theorem eq15_0bbabba : splitWord false false piece15_0bbabb = piece15_0bbabba := by decide +kernel
@[expose] def piece15_0bbabbaa : ℕ := eval% splitWord true false piece15_0bbabba
theorem eq15_0bbabbaa : splitWord true false piece15_0bbabba = piece15_0bbabbaa := by decide +kernel
@[expose] def plan15_0bbabbaa : Plan := (.branch false (.branch true (.curve 2580) (.branch false (.curve 2746) (.curve 2807))) (.branch true (.curve 2620) (.curve 2686)))
theorem leaf15_0bbabbaa : check false plan15_0bbabbaa ⟨930128855040,939658313728,29062332416,30180114432⟩ piece15_0bbabbaa = true :=
  by decide +kernel

@[expose] def piece15_0bbabbab : ℕ := eval% splitWord true true piece15_0bbabba
theorem eq15_0bbabbab : splitWord true true piece15_0bbabba = piece15_0bbabbab := by decide +kernel
@[expose] def piece15_0bbabbaba : ℕ := eval% splitWord false false piece15_0bbabbab
theorem eq15_0bbabbaba : splitWord false false piece15_0bbabbab = piece15_0bbabbaba := by decide +kernel
@[expose] def plan15_0bbabbaba : Plan := (.branch true (.curve 2599) (.branch false (.curve 2750) (.branch true (.branch false (.branch true (.curve 3216) (.curve 3247)) (.curve 3163)) (.curve 3058))))
theorem leaf15_0bbabbaba : check false plan15_0bbabbaba ⟨930128855040,934893584384,30180114432,31297896448⟩ piece15_0bbabbaba = true :=
  by decide +kernel

@[expose] def piece15_0bbabbabb : ℕ := eval% splitWord false true piece15_0bbabbab
theorem eq15_0bbabbabb : splitWord false true piece15_0bbabbab = piece15_0bbabbabb := by decide +kernel
@[expose] def plan15_0bbabbabb : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 3084) (.curve 3141)) (.curve 3009)) (.curve 2790)) (.curve 2698))
theorem leaf15_0bbabbabb : check false plan15_0bbabbabb ⟨934893584384,939658313728,30180114432,31297896448⟩ piece15_0bbabbabb = true :=
  by decide +kernel

@[expose] def plan15_0bbabbab : Plan := .branch false plan15_0bbabbaba plan15_0bbabbabb
theorem leaf15_0bbabbab : check false plan15_0bbabbab ⟨930128855040,939658313728,30180114432,31297896448⟩ piece15_0bbabbab = true :=
  fork_pass (by decide +kernel) eq15_0bbabbaba eq15_0bbabbabb leaf15_0bbabbaba leaf15_0bbabbabb

@[expose] def plan15_0bbabba : Plan := .branch true plan15_0bbabbaa plan15_0bbabbab
theorem leaf15_0bbabba : check false plan15_0bbabba ⟨930128855040,939658313728,29062332416,31297896448⟩ piece15_0bbabba = true :=
  fork_pass (by decide +kernel) eq15_0bbabbaa eq15_0bbabbab leaf15_0bbabbaa leaf15_0bbabbab

@[expose] def piece15_0bbabbb : ℕ := eval% splitWord false true piece15_0bbabb
theorem eq15_0bbabbb : splitWord false true piece15_0bbabb = piece15_0bbabbb := by decide +kernel
@[expose] def plan15_0bbabbb : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 2721) (.curve 2775)) (.curve 2662)) (.curve 2332)) (.curve 2203))
theorem leaf15_0bbabbb : check false plan15_0bbabbb ⟨939658313728,949187772416,29062332416,31297896448⟩ piece15_0bbabbb = true :=
  by decide +kernel

@[expose] def plan15_0bbabb : Plan := .branch false plan15_0bbabba plan15_0bbabbb
theorem leaf15_0bbabb : check false plan15_0bbabb ⟨930128855040,949187772416,29062332416,31297896448⟩ piece15_0bbabb = true :=
  fork_pass (by decide +kernel) eq15_0bbabba eq15_0bbabbb leaf15_0bbabba leaf15_0bbabbb

@[expose] def plan15_0bbab : Plan := .branch true plan15_0bbaba plan15_0bbabb
theorem leaf15_0bbab : check false plan15_0bbab ⟨930128855040,949187772416,26826768384,31297896448⟩ piece15_0bbab = true :=
  fork_pass (by decide +kernel) eq15_0bbaba eq15_0bbabb leaf15_0bbaba leaf15_0bbabb

@[expose] def plan15_0bba : Plan := .branch false plan15_0bbaa plan15_0bbab
theorem leaf15_0bba : check false plan15_0bba ⟨911069937664,949187772416,26826768384,31297896448⟩ piece15_0bba = true :=
  fork_pass (by decide +kernel) eq15_0bbaa eq15_0bbab leaf15_0bbaa leaf15_0bbab

@[expose] def piece15_0bbb : ℕ := eval% splitWord true true piece15_0bb
theorem eq15_0bbb : splitWord true true piece15_0bb = piece15_0bbb := by decide +kernel
@[expose] def piece15_0bbba : ℕ := eval% splitWord false false piece15_0bbb
theorem eq15_0bbba : splitWord false false piece15_0bbb = piece15_0bbba := by decide +kernel
@[expose] def piece15_0bbbaa : ℕ := eval% splitWord true false piece15_0bbba
theorem eq15_0bbbaa : splitWord true false piece15_0bbba = piece15_0bbbaa := by decide +kernel
@[expose] def piece15_0bbbaaa : ℕ := eval% splitWord false false piece15_0bbbaa
theorem eq15_0bbbaaa : splitWord false false piece15_0bbbaa = piece15_0bbbaaa := by decide +kernel
@[expose] def plan15_0bbbaaa : Plan := (.branch true (.branch false (.curve 2224) (.curve 2295)) (.branch false (.curve 2257) (.curve 2341)))
theorem leaf15_0bbbaaa : check false plan15_0bbbaaa ⟨911069937664,920599396352,31297896448,33533460480⟩ piece15_0bbbaaa = true :=
  by decide +kernel

@[expose] def piece15_0bbbaab : ℕ := eval% splitWord false true piece15_0bbbaa
theorem eq15_0bbbaab : splitWord false true piece15_0bbbaa = piece15_0bbbaab := by decide +kernel
@[expose] def plan15_0bbbaab : Plan := (.branch true (.branch false (.branch true (.curve 2583) (.curve 2653)) (.curve 2314)) (.branch false (.branch true (.curve 2606) (.curve 2677)) (.curve 2361)))
theorem leaf15_0bbbaab : check false plan15_0bbbaab ⟨920599396352,930128855040,31297896448,33533460480⟩ piece15_0bbbaab = true :=
  by decide +kernel

@[expose] def plan15_0bbbaa : Plan := .branch false plan15_0bbbaaa plan15_0bbbaab
theorem leaf15_0bbbaa : check false plan15_0bbbaa ⟨911069937664,930128855040,31297896448,33533460480⟩ piece15_0bbbaa = true :=
  fork_pass (by decide +kernel) eq15_0bbbaaa eq15_0bbbaab leaf15_0bbbaaa leaf15_0bbbaab

@[expose] def piece15_0bbbab : ℕ := eval% splitWord true true piece15_0bbba
theorem eq15_0bbbab : splitWord true true piece15_0bbba = piece15_0bbbab := by decide +kernel
@[expose] def plan15_0bbbab : Plan := (.branch false (.curve 1619) (.curve 1684))
theorem leaf15_0bbbab : check false plan15_0bbbab ⟨911069937664,930128855040,33533460480,35769024512⟩ piece15_0bbbab = true :=
  by decide +kernel

@[expose] def plan15_0bbba : Plan := .branch true plan15_0bbbaa plan15_0bbbab
theorem leaf15_0bbba : check false plan15_0bbba ⟨911069937664,930128855040,31297896448,35769024512⟩ piece15_0bbba = true :=
  fork_pass (by decide +kernel) eq15_0bbbaa eq15_0bbbab leaf15_0bbbaa leaf15_0bbbab

@[expose] def piece15_0bbbb : ℕ := eval% splitWord false true piece15_0bbb
theorem eq15_0bbbb : splitWord false true piece15_0bbb = piece15_0bbbb := by decide +kernel
@[expose] def plan15_0bbbb : Plan := (.branch true (.curve 1487) (.curve 1560))
theorem leaf15_0bbbb : check false plan15_0bbbb ⟨930128855040,949187772416,31297896448,35769024512⟩ piece15_0bbbb = true :=
  by decide +kernel

@[expose] def plan15_0bbb : Plan := .branch false plan15_0bbba plan15_0bbbb
theorem leaf15_0bbb : check false plan15_0bbb ⟨911069937664,949187772416,31297896448,35769024512⟩ piece15_0bbb = true :=
  fork_pass (by decide +kernel) eq15_0bbba eq15_0bbbb leaf15_0bbba leaf15_0bbbb

@[expose] def plan15_0bb : Plan := .branch true plan15_0bba plan15_0bbb
theorem leaf15_0bb : check false plan15_0bb ⟨911069937664,949187772416,26826768384,35769024512⟩ piece15_0bb = true :=
  fork_pass (by decide +kernel) eq15_0bba eq15_0bbb leaf15_0bba leaf15_0bbb

@[expose] def plan15_0b : Plan := .branch true plan15_0ba plan15_0bb
theorem leaf15_0b : check false plan15_0b ⟨911069937664,949187772416,17884512256,35769024512⟩ piece15_0b = true :=
  fork_pass (by decide +kernel) eq15_0ba eq15_0bb leaf15_0ba leaf15_0bb

@[expose] def plan15_0 : Plan := .branch true plan15_0a plan15_0b
theorem leaf15_0 : check false plan15_0 ⟨911069937664,949187772416,0,35769024512⟩ base15_0 = true :=
  fork_pass (by decide +kernel) eq15_0a eq15_0b leaf15_0a leaf15_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
