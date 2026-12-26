module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F105
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F105
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece14_0a : ℕ := eval% splitWord true false base14_0
theorem eq14_0a : splitWord true false base14_0 = piece14_0a := by decide +kernel
@[expose] def piece14_0aa : ℕ := eval% splitWord true false piece14_0a
theorem eq14_0aa : splitWord true false piece14_0a = piece14_0aa := by decide +kernel
@[expose] def piece14_0aaa : ℕ := eval% splitWord true false piece14_0aa
theorem eq14_0aaa : splitWord true false piece14_0aa = piece14_0aaa := by decide +kernel
@[expose] def piece14_0aaaa : ℕ := eval% splitWord true false piece14_0aaa
theorem eq14_0aaaa : splitWord true false piece14_0aaa = piece14_0aaaa := by decide +kernel
@[expose] def piece14_0aaaaa : ℕ := eval% splitWord true false piece14_0aaaa
theorem eq14_0aaaaa : splitWord true false piece14_0aaaa = piece14_0aaaaa := by decide +kernel
@[expose] def piece14_0aaaaaa : ℕ := eval% splitWord true false piece14_0aaaaa
theorem eq14_0aaaaaa : splitWord true false piece14_0aaaaa = piece14_0aaaaaa := by decide +kernel
@[expose] def piece14_0aaaaaaa : ℕ := eval% splitWord true false piece14_0aaaaaa
theorem eq14_0aaaaaaa : splitWord true false piece14_0aaaaaa = piece14_0aaaaaaa := by decide +kernel
@[expose] def plan14_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 2306719109080134)) (.pay 4206771120236399)) (.pay 5668310819516303)) (.pay 8467428038082305)) (.pay 14968729492918471)) (.pay 32383305336147523))
theorem leaf14_0aaaaaaa : check false plan14_0aaaaaaa ⟨869059788800,911069937664,0,279445504⟩ piece14_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece14_0aaaaaab : ℕ := eval% splitWord true true piece14_0aaaaaa
theorem eq14_0aaaaaab : splitWord true true piece14_0aaaaaa = piece14_0aaaaaab := by decide +kernel
@[expose] def plan14_0aaaaaab : Plan := (.pay 52404276112135363)
theorem leaf14_0aaaaaab : check false plan14_0aaaaaab ⟨869059788800,911069937664,279445504,558891008⟩ piece14_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan14_0aaaaaa : Plan := .branch true plan14_0aaaaaaa plan14_0aaaaaab
theorem leaf14_0aaaaaa : check false plan14_0aaaaaa ⟨869059788800,911069937664,0,558891008⟩ piece14_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq14_0aaaaaaa eq14_0aaaaaab leaf14_0aaaaaaa leaf14_0aaaaaab

@[expose] def piece14_0aaaaab : ℕ := eval% splitWord true true piece14_0aaaaa
theorem eq14_0aaaaab : splitWord true true piece14_0aaaaa = piece14_0aaaaab := by decide +kernel
@[expose] def plan14_0aaaaab : Plan := (.pay 101742565533023591)
theorem leaf14_0aaaaab : check false plan14_0aaaaab ⟨869059788800,911069937664,558891008,1117782016⟩ piece14_0aaaaab = true :=
  by decide +kernel

@[expose] def plan14_0aaaaa : Plan := .branch true plan14_0aaaaaa plan14_0aaaaab
theorem leaf14_0aaaaa : check false plan14_0aaaaa ⟨869059788800,911069937664,0,1117782016⟩ piece14_0aaaaa = true :=
  fork_pass (by decide +kernel) eq14_0aaaaaa eq14_0aaaaab leaf14_0aaaaaa leaf14_0aaaaab

@[expose] def piece14_0aaaab : ℕ := eval% splitWord true true piece14_0aaaa
theorem eq14_0aaaab : splitWord true true piece14_0aaaa = piece14_0aaaab := by decide +kernel
@[expose] def plan14_0aaaab : Plan := (.pay 220247291395068679)
theorem leaf14_0aaaab : check false plan14_0aaaab ⟨869059788800,911069937664,1117782016,2235564032⟩ piece14_0aaaab = true :=
  by decide +kernel

@[expose] def plan14_0aaaa : Plan := .branch true plan14_0aaaaa plan14_0aaaab
theorem leaf14_0aaaa : check false plan14_0aaaa ⟨869059788800,911069937664,0,2235564032⟩ piece14_0aaaa = true :=
  fork_pass (by decide +kernel) eq14_0aaaaa eq14_0aaaab leaf14_0aaaaa leaf14_0aaaab

@[expose] def piece14_0aaab : ℕ := eval% splitWord true true piece14_0aaa
theorem eq14_0aaab : splitWord true true piece14_0aaa = piece14_0aaab := by decide +kernel
@[expose] def plan14_0aaab : Plan := (.pay 252568917182220126)
theorem leaf14_0aaab : check false plan14_0aaab ⟨869059788800,911069937664,2235564032,4471128064⟩ piece14_0aaab = true :=
  by decide +kernel

@[expose] def plan14_0aaa : Plan := .branch true plan14_0aaaa plan14_0aaab
theorem leaf14_0aaa : check false plan14_0aaa ⟨869059788800,911069937664,0,4471128064⟩ piece14_0aaa = true :=
  fork_pass (by decide +kernel) eq14_0aaaa eq14_0aaab leaf14_0aaaa leaf14_0aaab

@[expose] def piece14_0aab : ℕ := eval% splitWord true true piece14_0aa
theorem eq14_0aab : splitWord true true piece14_0aa = piece14_0aab := by decide +kernel
@[expose] def plan14_0aab : Plan := (.pay 29625719746731544)
theorem leaf14_0aab : check false plan14_0aab ⟨869059788800,911069937664,4471128064,8942256128⟩ piece14_0aab = true :=
  by decide +kernel

@[expose] def plan14_0aa : Plan := .branch true plan14_0aaa plan14_0aab
theorem leaf14_0aa : check false plan14_0aa ⟨869059788800,911069937664,0,8942256128⟩ piece14_0aa = true :=
  fork_pass (by decide +kernel) eq14_0aaa eq14_0aab leaf14_0aaa leaf14_0aab

@[expose] def piece14_0ab : ℕ := eval% splitWord true true piece14_0a
theorem eq14_0ab : splitWord true true piece14_0a = piece14_0ab := by decide +kernel
@[expose] def plan14_0ab : Plan := (.pay 782541720895601)
theorem leaf14_0ab : check false plan14_0ab ⟨869059788800,911069937664,8942256128,17884512256⟩ piece14_0ab = true :=
  by decide +kernel

@[expose] def plan14_0a : Plan := .branch true plan14_0aa plan14_0ab
theorem leaf14_0a : check false plan14_0a ⟨869059788800,911069937664,0,17884512256⟩ piece14_0a = true :=
  fork_pass (by decide +kernel) eq14_0aa eq14_0ab leaf14_0aa leaf14_0ab

@[expose] def piece14_0b : ℕ := eval% splitWord true true base14_0
theorem eq14_0b : splitWord true true base14_0 = piece14_0b := by decide +kernel
@[expose] def piece14_0ba : ℕ := eval% splitWord true false piece14_0b
theorem eq14_0ba : splitWord true false piece14_0b = piece14_0ba := by decide +kernel
@[expose] def plan14_0ba : Plan := (.curve 542)
theorem leaf14_0ba : check false plan14_0ba ⟨869059788800,911069937664,17884512256,26826768384⟩ piece14_0ba = true :=
  by decide +kernel

@[expose] def piece14_0bb : ℕ := eval% splitWord true true piece14_0b
theorem eq14_0bb : splitWord true true piece14_0b = piece14_0bb := by decide +kernel
@[expose] def piece14_0bba : ℕ := eval% splitWord true false piece14_0bb
theorem eq14_0bba : splitWord true false piece14_0bb = piece14_0bba := by decide +kernel
@[expose] def piece14_0bbaa : ℕ := eval% splitWord false false piece14_0bba
theorem eq14_0bbaa : splitWord false false piece14_0bba = piece14_0bbaa := by decide +kernel
@[expose] def piece14_0bbaaa : ℕ := eval% splitWord true false piece14_0bbaa
theorem eq14_0bbaaa : splitWord true false piece14_0bbaa = piece14_0bbaaa := by decide +kernel
@[expose] def plan14_0bbaaa : Plan := (.curve 1435)
theorem leaf14_0bbaaa : check false plan14_0bbaaa ⟨869059788800,890064863232,26826768384,29062332416⟩ piece14_0bbaaa = true :=
  by decide +kernel

@[expose] def piece14_0bbaab : ℕ := eval% splitWord true true piece14_0bbaa
theorem eq14_0bbaab : splitWord true true piece14_0bbaa = piece14_0bbaab := by decide +kernel
@[expose] def piece14_0bbaaba : ℕ := eval% splitWord false false piece14_0bbaab
theorem eq14_0bbaaba : splitWord false false piece14_0bbaab = piece14_0bbaaba := by decide +kernel
@[expose] def plan14_0bbaaba : Plan := (.curve 1612)
theorem leaf14_0bbaaba : check false plan14_0bbaaba ⟨869059788800,879562326016,29062332416,31297896448⟩ piece14_0bbaaba = true :=
  by decide +kernel

@[expose] def piece14_0bbaabb : ℕ := eval% splitWord false true piece14_0bbaab
theorem eq14_0bbaabb : splitWord false true piece14_0bbaab = piece14_0bbaabb := by decide +kernel
@[expose] def piece14_0bbaabba : ℕ := eval% splitWord true false piece14_0bbaabb
theorem eq14_0bbaabba : splitWord true false piece14_0bbaabb = piece14_0bbaabba := by decide +kernel
@[expose] def plan14_0bbaabba : Plan := (.curve 2122)
theorem leaf14_0bbaabba : check false plan14_0bbaabba ⟨879562326016,890064863232,29062332416,30180114432⟩ piece14_0bbaabba = true :=
  by decide +kernel

@[expose] def piece14_0bbaabbb : ℕ := eval% splitWord true true piece14_0bbaabb
theorem eq14_0bbaabbb : splitWord true true piece14_0bbaabb = piece14_0bbaabbb := by decide +kernel
@[expose] def piece14_0bbaabbba : ℕ := eval% splitWord false false piece14_0bbaabbb
theorem eq14_0bbaabbba : splitWord false false piece14_0bbaabbb = piece14_0bbaabbba := by decide +kernel
@[expose] def plan14_0bbaabbba : Plan := (.curve 2278)
theorem leaf14_0bbaabbba : check false plan14_0bbaabbba ⟨879562326016,884813594624,30180114432,31297896448⟩ piece14_0bbaabbba = true :=
  by decide +kernel

@[expose] def piece14_0bbaabbbb : ℕ := eval% splitWord false true piece14_0bbaabbb
theorem eq14_0bbaabbbb : splitWord false true piece14_0bbaabbb = piece14_0bbaabbbb := by decide +kernel
@[expose] def piece14_0bbaabbbba : ℕ := eval% splitWord true false piece14_0bbaabbbb
theorem eq14_0bbaabbbba : splitWord true false piece14_0bbaabbbb = piece14_0bbaabbbba := by decide +kernel
@[expose] def piece14_0bbaabbbbaa : ℕ := eval% splitWord false false piece14_0bbaabbbba
theorem eq14_0bbaabbbbaa : splitWord false false piece14_0bbaabbbba = piece14_0bbaabbbbaa := by decide +kernel
@[expose] def piece14_0bbaabbbbaaa : ℕ := eval% splitWord true false piece14_0bbaabbbbaa
theorem eq14_0bbaabbbbaaa : splitWord true false piece14_0bbaabbbbaa = piece14_0bbaabbbbaaa := by decide +kernel
@[expose] def plan14_0bbaabbbbaaa : Plan := (.curve 2935)
theorem leaf14_0bbaabbbbaaa : check false plan14_0bbaabbbbaaa ⟨884813594624,887439228928,30180114432,30459559936⟩ piece14_0bbaabbbbaaa = true :=
  by decide +kernel

@[expose] def piece14_0bbaabbbbaab : ℕ := eval% splitWord true true piece14_0bbaabbbbaa
theorem eq14_0bbaabbbbaab : splitWord true true piece14_0bbaabbbbaa = piece14_0bbaabbbbaab := by decide +kernel
@[expose] def plan14_0bbaabbbbaab : Plan := (.branch false (.branch true (.curve 3219) (.branch false (.curve 3289) (.branch true (.curve 3313) (.curve 3317)))) (.branch true (.branch false (.curve 3285) (.curve 3302)) (.curve 3270)))
theorem leaf14_0bbaabbbbaab : check false plan14_0bbaabbbbaab ⟨884813594624,887439228928,30459559936,30739005440⟩ piece14_0bbaabbbbaab = true :=
  by decide +kernel

@[expose] def plan14_0bbaabbbbaa : Plan := .branch true plan14_0bbaabbbbaaa plan14_0bbaabbbbaab
theorem leaf14_0bbaabbbbaa : check false plan14_0bbaabbbbaa ⟨884813594624,887439228928,30180114432,30739005440⟩ piece14_0bbaabbbbaa = true :=
  fork_pass (by decide +kernel) eq14_0bbaabbbbaaa eq14_0bbaabbbbaab leaf14_0bbaabbbbaaa leaf14_0bbaabbbbaab

@[expose] def piece14_0bbaabbbbab : ℕ := eval% splitWord false true piece14_0bbaabbbba
theorem eq14_0bbaabbbbab : splitWord false true piece14_0bbaabbbba = piece14_0bbaabbbbab := by decide +kernel
@[expose] def plan14_0bbaabbbbab : Plan := (.curve 2794)
theorem leaf14_0bbaabbbbab : check false plan14_0bbaabbbbab ⟨887439228928,890064863232,30180114432,30739005440⟩ piece14_0bbaabbbbab = true :=
  by decide +kernel

@[expose] def plan14_0bbaabbbba : Plan := .branch false plan14_0bbaabbbbaa plan14_0bbaabbbbab
theorem leaf14_0bbaabbbba : check false plan14_0bbaabbbba ⟨884813594624,890064863232,30180114432,30739005440⟩ piece14_0bbaabbbba = true :=
  fork_pass (by decide +kernel) eq14_0bbaabbbbaa eq14_0bbaabbbbab leaf14_0bbaabbbbaa leaf14_0bbaabbbbab

@[expose] def piece14_0bbaabbbbb : ℕ := eval% splitWord true true piece14_0bbaabbbb
theorem eq14_0bbaabbbbb : splitWord true true piece14_0bbaabbbb = piece14_0bbaabbbbb := by decide +kernel
@[expose] def plan14_0bbaabbbbb : Plan := (.branch false (.curve 2765) (.curve 2834))
theorem leaf14_0bbaabbbbb : check false plan14_0bbaabbbbb ⟨884813594624,890064863232,30739005440,31297896448⟩ piece14_0bbaabbbbb = true :=
  by decide +kernel

@[expose] def plan14_0bbaabbbb : Plan := .branch true plan14_0bbaabbbba plan14_0bbaabbbbb
theorem leaf14_0bbaabbbb : check false plan14_0bbaabbbb ⟨884813594624,890064863232,30180114432,31297896448⟩ piece14_0bbaabbbb = true :=
  fork_pass (by decide +kernel) eq14_0bbaabbbba eq14_0bbaabbbbb leaf14_0bbaabbbba leaf14_0bbaabbbbb

@[expose] def plan14_0bbaabbb : Plan := .branch false plan14_0bbaabbba plan14_0bbaabbbb
theorem leaf14_0bbaabbb : check false plan14_0bbaabbb ⟨879562326016,890064863232,30180114432,31297896448⟩ piece14_0bbaabbb = true :=
  fork_pass (by decide +kernel) eq14_0bbaabbba eq14_0bbaabbbb leaf14_0bbaabbba leaf14_0bbaabbbb

@[expose] def plan14_0bbaabb : Plan := .branch true plan14_0bbaabba plan14_0bbaabbb
theorem leaf14_0bbaabb : check false plan14_0bbaabb ⟨879562326016,890064863232,29062332416,31297896448⟩ piece14_0bbaabb = true :=
  fork_pass (by decide +kernel) eq14_0bbaabba eq14_0bbaabbb leaf14_0bbaabba leaf14_0bbaabbb

@[expose] def plan14_0bbaab : Plan := .branch false plan14_0bbaaba plan14_0bbaabb
theorem leaf14_0bbaab : check false plan14_0bbaab ⟨869059788800,890064863232,29062332416,31297896448⟩ piece14_0bbaab = true :=
  fork_pass (by decide +kernel) eq14_0bbaaba eq14_0bbaabb leaf14_0bbaaba leaf14_0bbaabb

@[expose] def plan14_0bbaa : Plan := .branch true plan14_0bbaaa plan14_0bbaab
theorem leaf14_0bbaa : check false plan14_0bbaa ⟨869059788800,890064863232,26826768384,31297896448⟩ piece14_0bbaa = true :=
  fork_pass (by decide +kernel) eq14_0bbaaa eq14_0bbaab leaf14_0bbaaa leaf14_0bbaab

@[expose] def piece14_0bbab : ℕ := eval% splitWord false true piece14_0bba
theorem eq14_0bbab : splitWord false true piece14_0bba = piece14_0bbab := by decide +kernel
@[expose] def plan14_0bbab : Plan := (.branch true (.branch false (.curve 1595) (.curve 1665)) (.branch false (.branch true (.curve 2096) (.branch false (.branch true (.curve 2598) (.curve 2675)) (.curve 2350))) (.curve 1692)))
theorem leaf14_0bbab : check false plan14_0bbab ⟨890064863232,911069937664,26826768384,31297896448⟩ piece14_0bbab = true :=
  by decide +kernel

@[expose] def plan14_0bba : Plan := .branch false plan14_0bbaa plan14_0bbab
theorem leaf14_0bba : check false plan14_0bba ⟨869059788800,911069937664,26826768384,31297896448⟩ piece14_0bba = true :=
  fork_pass (by decide +kernel) eq14_0bbaa eq14_0bbab leaf14_0bbaa leaf14_0bbab

@[expose] def piece14_0bbb : ℕ := eval% splitWord true true piece14_0bb
theorem eq14_0bbb : splitWord true true piece14_0bb = piece14_0bbb := by decide +kernel
@[expose] def plan14_0bbb : Plan := (.branch false (.branch true (.branch false (.curve 1588) (.branch true (.curve 2112) (.curve 2184))) (.curve 1531)) (.branch true (.curve 1486) (.curve 1559)))
theorem leaf14_0bbb : check false plan14_0bbb ⟨869059788800,911069937664,31297896448,35769024512⟩ piece14_0bbb = true :=
  by decide +kernel

@[expose] def plan14_0bb : Plan := .branch true plan14_0bba plan14_0bbb
theorem leaf14_0bb : check false plan14_0bb ⟨869059788800,911069937664,26826768384,35769024512⟩ piece14_0bb = true :=
  fork_pass (by decide +kernel) eq14_0bba eq14_0bbb leaf14_0bba leaf14_0bbb

@[expose] def plan14_0b : Plan := .branch true plan14_0ba plan14_0bb
theorem leaf14_0b : check false plan14_0b ⟨869059788800,911069937664,17884512256,35769024512⟩ piece14_0b = true :=
  fork_pass (by decide +kernel) eq14_0ba eq14_0bb leaf14_0ba leaf14_0bb

@[expose] def plan14_0 : Plan := .branch true plan14_0a plan14_0b
theorem leaf14_0 : check false plan14_0 ⟨869059788800,911069937664,0,35769024512⟩ base14_0 = true :=
  fork_pass (by decide +kernel) eq14_0a eq14_0b leaf14_0a leaf14_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
