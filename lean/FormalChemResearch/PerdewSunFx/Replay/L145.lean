module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F093
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F093
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece12_0a : ℕ := eval% splitWord true false base12_0
theorem eq12_0a : splitWord true false base12_0 = piece12_0a := by decide +kernel
@[expose] def piece12_0aa : ℕ := eval% splitWord true false piece12_0a
theorem eq12_0aa : splitWord true false piece12_0a = piece12_0aa := by decide +kernel
@[expose] def piece12_0aaa : ℕ := eval% splitWord true false piece12_0aa
theorem eq12_0aaa : splitWord true false piece12_0aa = piece12_0aaa := by decide +kernel
@[expose] def piece12_0aaaa : ℕ := eval% splitWord true false piece12_0aaa
theorem eq12_0aaaa : splitWord true false piece12_0aaa = piece12_0aaaa := by decide +kernel
@[expose] def piece12_0aaaaa : ℕ := eval% splitWord true false piece12_0aaaa
theorem eq12_0aaaaa : splitWord true false piece12_0aaaa = piece12_0aaaaa := by decide +kernel
@[expose] def piece12_0aaaaaa : ℕ := eval% splitWord true false piece12_0aaaaa
theorem eq12_0aaaaaa : splitWord true false piece12_0aaaaa = piece12_0aaaaaa := by decide +kernel
@[expose] def piece12_0aaaaaaa : ℕ := eval% splitWord true false piece12_0aaaaaa
theorem eq12_0aaaaaaa : splitWord true false piece12_0aaaaaa = piece12_0aaaaaaa := by decide +kernel
@[expose] def plan12_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 200522465474668)) (.pay 348455889366957)) (.pay 635475801976881)) (.pay 2755843936161058)) (.pay 6809057526091312)) (.pay 5498122555777749))
theorem leaf12_0aaaaaaa : check false plan12_0aaaaaaa ⟨774167855104,823358652416,0,279445504⟩ piece12_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece12_0aaaaaab : ℕ := eval% splitWord true true piece12_0aaaaaa
theorem eq12_0aaaaaab : splitWord true true piece12_0aaaaaa = piece12_0aaaaaab := by decide +kernel
@[expose] def plan12_0aaaaaab : Plan := (.pay 13575172540802709)
theorem leaf12_0aaaaaab : check false plan12_0aaaaaab ⟨774167855104,823358652416,279445504,558891008⟩ piece12_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan12_0aaaaaa : Plan := .branch true plan12_0aaaaaaa plan12_0aaaaaab
theorem leaf12_0aaaaaa : check false plan12_0aaaaaa ⟨774167855104,823358652416,0,558891008⟩ piece12_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq12_0aaaaaaa eq12_0aaaaaab leaf12_0aaaaaaa leaf12_0aaaaaab

@[expose] def piece12_0aaaaab : ℕ := eval% splitWord true true piece12_0aaaaa
theorem eq12_0aaaaab : splitWord true true piece12_0aaaaa = piece12_0aaaaab := by decide +kernel
@[expose] def plan12_0aaaaab : Plan := (.pay 37440215582773303)
theorem leaf12_0aaaaab : check false plan12_0aaaaab ⟨774167855104,823358652416,558891008,1117782016⟩ piece12_0aaaaab = true :=
  by decide +kernel

@[expose] def plan12_0aaaaa : Plan := .branch true plan12_0aaaaaa plan12_0aaaaab
theorem leaf12_0aaaaa : check false plan12_0aaaaa ⟨774167855104,823358652416,0,1117782016⟩ piece12_0aaaaa = true :=
  fork_pass (by decide +kernel) eq12_0aaaaaa eq12_0aaaaab leaf12_0aaaaaa leaf12_0aaaaab

@[expose] def piece12_0aaaab : ℕ := eval% splitWord true true piece12_0aaaa
theorem eq12_0aaaab : splitWord true true piece12_0aaaa = piece12_0aaaab := by decide +kernel
@[expose] def plan12_0aaaab : Plan := (.pay 36313981566380589)
theorem leaf12_0aaaab : check false plan12_0aaaab ⟨774167855104,823358652416,1117782016,2235564032⟩ piece12_0aaaab = true :=
  by decide +kernel

@[expose] def plan12_0aaaa : Plan := .branch true plan12_0aaaaa plan12_0aaaab
theorem leaf12_0aaaa : check false plan12_0aaaa ⟨774167855104,823358652416,0,2235564032⟩ piece12_0aaaa = true :=
  fork_pass (by decide +kernel) eq12_0aaaaa eq12_0aaaab leaf12_0aaaaa leaf12_0aaaab

@[expose] def piece12_0aaab : ℕ := eval% splitWord true true piece12_0aaa
theorem eq12_0aaab : splitWord true true piece12_0aaa = piece12_0aaab := by decide +kernel
@[expose] def plan12_0aaab : Plan := (.pay 85687306899509825)
theorem leaf12_0aaab : check false plan12_0aaab ⟨774167855104,823358652416,2235564032,4471128064⟩ piece12_0aaab = true :=
  by decide +kernel

@[expose] def plan12_0aaa : Plan := .branch true plan12_0aaaa plan12_0aaab
theorem leaf12_0aaa : check false plan12_0aaa ⟨774167855104,823358652416,0,4471128064⟩ piece12_0aaa = true :=
  fork_pass (by decide +kernel) eq12_0aaaa eq12_0aaab leaf12_0aaaa leaf12_0aaab

@[expose] def piece12_0aab : ℕ := eval% splitWord true true piece12_0aa
theorem eq12_0aab : splitWord true true piece12_0aa = piece12_0aab := by decide +kernel
@[expose] def plan12_0aab : Plan := (.pay 59060432970909138)
theorem leaf12_0aab : check false plan12_0aab ⟨774167855104,823358652416,4471128064,8942256128⟩ piece12_0aab = true :=
  by decide +kernel

@[expose] def plan12_0aa : Plan := .branch true plan12_0aaa plan12_0aab
theorem leaf12_0aa : check false plan12_0aa ⟨774167855104,823358652416,0,8942256128⟩ piece12_0aa = true :=
  fork_pass (by decide +kernel) eq12_0aaa eq12_0aab leaf12_0aaa leaf12_0aab

@[expose] def piece12_0ab : ℕ := eval% splitWord true true piece12_0a
theorem eq12_0ab : splitWord true true piece12_0a = piece12_0ab := by decide +kernel
@[expose] def plan12_0ab : Plan := (.pay 2806334865969865)
theorem leaf12_0ab : check false plan12_0ab ⟨774167855104,823358652416,8942256128,17884512256⟩ piece12_0ab = true :=
  by decide +kernel

@[expose] def plan12_0a : Plan := .branch true plan12_0aa plan12_0ab
theorem leaf12_0a : check false plan12_0a ⟨774167855104,823358652416,0,17884512256⟩ piece12_0a = true :=
  fork_pass (by decide +kernel) eq12_0aa eq12_0ab leaf12_0aa leaf12_0ab

@[expose] def piece12_0b : ℕ := eval% splitWord true true base12_0
theorem eq12_0b : splitWord true true base12_0 = piece12_0b := by decide +kernel
@[expose] def piece12_0ba : ℕ := eval% splitWord true false piece12_0b
theorem eq12_0ba : splitWord true false piece12_0b = piece12_0ba := by decide +kernel
@[expose] def plan12_0ba : Plan := (.curve 540)
theorem leaf12_0ba : check false plan12_0ba ⟨774167855104,823358652416,17884512256,26826768384⟩ piece12_0ba = true :=
  by decide +kernel

@[expose] def piece12_0bb : ℕ := eval% splitWord true true piece12_0b
theorem eq12_0bb : splitWord true true piece12_0b = piece12_0bb := by decide +kernel
@[expose] def piece12_0bba : ℕ := eval% splitWord true false piece12_0bb
theorem eq12_0bba : splitWord true false piece12_0bb = piece12_0bba := by decide +kernel
@[expose] def piece12_0bbaa : ℕ := eval% splitWord false false piece12_0bba
theorem eq12_0bbaa : splitWord false false piece12_0bba = piece12_0bbaa := by decide +kernel
@[expose] def plan12_0bbaa : Plan := (.branch true (.curve 1433) (.curve 1517))
theorem leaf12_0bbaa : check false plan12_0bbaa ⟨774167855104,798763253760,26826768384,31297896448⟩ piece12_0bbaa = true :=
  by decide +kernel

@[expose] def piece12_0bbab : ℕ := eval% splitWord false true piece12_0bba
theorem eq12_0bbab : splitWord false true piece12_0bba = piece12_0bbab := by decide +kernel
@[expose] def piece12_0bbaba : ℕ := eval% splitWord true false piece12_0bbab
theorem eq12_0bbaba : splitWord true false piece12_0bbab = piece12_0bbaba := by decide +kernel
@[expose] def plan12_0bbaba : Plan := (.curve 1462)
theorem leaf12_0bbaba : check false plan12_0bbaba ⟨798763253760,823358652416,26826768384,29062332416⟩ piece12_0bbaba = true :=
  by decide +kernel

@[expose] def piece12_0bbabb : ℕ := eval% splitWord true true piece12_0bbab
theorem eq12_0bbabb : splitWord true true piece12_0bbab = piece12_0bbabb := by decide +kernel
@[expose] def piece12_0bbabba : ℕ := eval% splitWord false false piece12_0bbabb
theorem eq12_0bbabba : splitWord false false piece12_0bbabb = piece12_0bbabba := by decide +kernel
@[expose] def plan12_0bbabba : Plan := (.curve 1625)
theorem leaf12_0bbabba : check false plan12_0bbabba ⟨798763253760,811060953088,29062332416,31297896448⟩ piece12_0bbabba = true :=
  by decide +kernel

@[expose] def piece12_0bbabbb : ℕ := eval% splitWord false true piece12_0bbabb
theorem eq12_0bbabbb : splitWord false true piece12_0bbabb = piece12_0bbabbb := by decide +kernel
@[expose] def piece12_0bbabbba : ℕ := eval% splitWord true false piece12_0bbabbb
theorem eq12_0bbabbba : splitWord true false piece12_0bbabbb = piece12_0bbabbba := by decide +kernel
@[expose] def plan12_0bbabbba : Plan := (.curve 2127)
theorem leaf12_0bbabbba : check false plan12_0bbabbba ⟨811060953088,823358652416,29062332416,30180114432⟩ piece12_0bbabbba = true :=
  by decide +kernel

@[expose] def piece12_0bbabbbb : ℕ := eval% splitWord true true piece12_0bbabbb
theorem eq12_0bbabbbb : splitWord true true piece12_0bbabbb = piece12_0bbabbbb := by decide +kernel
@[expose] def piece12_0bbabbbba : ℕ := eval% splitWord false false piece12_0bbabbbb
theorem eq12_0bbabbbba : splitWord false false piece12_0bbabbbb = piece12_0bbabbbba := by decide +kernel
@[expose] def plan12_0bbabbbba : Plan := (.branch true (.curve 2611) (.branch false (.curve 2757) (.branch true (.curve 2982) (.curve 3060))))
theorem leaf12_0bbabbbba : check false plan12_0bbabbbba ⟨811060953088,817209802752,30180114432,31297896448⟩ piece12_0bbabbbba = true :=
  by decide +kernel

@[expose] def piece12_0bbabbbbb : ℕ := eval% splitWord false true piece12_0bbabbbb
theorem eq12_0bbabbbbb : splitWord false true piece12_0bbabbbb = piece12_0bbabbbbb := by decide +kernel
@[expose] def piece12_0bbabbbbba : ℕ := eval% splitWord true false piece12_0bbabbbbb
theorem eq12_0bbabbbbba : splitWord true false piece12_0bbabbbbb = piece12_0bbabbbbba := by decide +kernel
@[expose] def plan12_0bbabbbbba : Plan := (.branch false (.curve 2737) (.branch true (.curve 2974) (.branch false (.curve 3126) (.branch true (.curve 3240) (.branch false (.curve 3294) (.curve 3307))))))
theorem leaf12_0bbabbbbba : check false plan12_0bbabbbbba ⟨817209802752,823358652416,30180114432,30739005440⟩ piece12_0bbabbbbba = true :=
  by decide +kernel

@[expose] def piece12_0bbabbbbbb : ℕ := eval% splitWord true true piece12_0bbabbbbb
theorem eq12_0bbabbbbbb : splitWord true true piece12_0bbabbbbb = piece12_0bbabbbbbb := by decide +kernel
@[expose] def piece12_0bbabbbbbba : ℕ := eval% splitWord false false piece12_0bbabbbbbb
theorem eq12_0bbabbbbbba : splitWord false false piece12_0bbabbbbbb = piece12_0bbabbbbbba := by decide +kernel
@[expose] def piece12_0bbabbbbbbaa : ℕ := eval% splitWord true false piece12_0bbabbbbbba
theorem eq12_0bbabbbbbbaa : splitWord true false piece12_0bbabbbbbba = piece12_0bbabbbbbbaa := by decide +kernel
@[expose] def plan12_0bbabbbbbbaa : Plan := (.branch false (.curve 3095) (.branch true (.curve 3233) (.branch false (.curve 3292) (.branch true (.curve 3315) (.curve 3319)))))
theorem leaf12_0bbabbbbbbaa : check false plan12_0bbabbbbbbaa ⟨817209802752,820284227584,30739005440,31018450944⟩ piece12_0bbabbbbbbaa = true :=
  by decide +kernel

@[expose] def piece12_0bbabbbbbbab : ℕ := eval% splitWord true true piece12_0bbabbbbbba
theorem eq12_0bbabbbbbbab : splitWord true true piece12_0bbabbbbbba = piece12_0bbabbbbbbab := by decide +kernel
@[expose] def plan12_0bbabbbbbbab : Plan := (.branch false (.branch true (.curve 3224) (.curve 3257)) (.curve 3181))
theorem leaf12_0bbabbbbbbab : check false plan12_0bbabbbbbbab ⟨817209802752,820284227584,31018450944,31297896448⟩ piece12_0bbabbbbbbab = true :=
  by decide +kernel

@[expose] def plan12_0bbabbbbbba : Plan := .branch true plan12_0bbabbbbbbaa plan12_0bbabbbbbbab
theorem leaf12_0bbabbbbbba : check false plan12_0bbabbbbbba ⟨817209802752,820284227584,30739005440,31297896448⟩ piece12_0bbabbbbbba = true :=
  fork_pass (by decide +kernel) eq12_0bbabbbbbbaa eq12_0bbabbbbbbab leaf12_0bbabbbbbbaa leaf12_0bbabbbbbbab

@[expose] def piece12_0bbabbbbbbb : ℕ := eval% splitWord false true piece12_0bbabbbbbb
theorem eq12_0bbabbbbbbb : splitWord false true piece12_0bbabbbbbb = piece12_0bbabbbbbbb := by decide +kernel
@[expose] def plan12_0bbabbbbbbb : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 3279) (.curve 3296)) (.curve 3249)) (.curve 3166)) (.curve 3066))
theorem leaf12_0bbabbbbbbb : check false plan12_0bbabbbbbbb ⟨820284227584,823358652416,30739005440,31297896448⟩ piece12_0bbabbbbbbb = true :=
  by decide +kernel

@[expose] def plan12_0bbabbbbbb : Plan := .branch false plan12_0bbabbbbbba plan12_0bbabbbbbbb
theorem leaf12_0bbabbbbbb : check false plan12_0bbabbbbbb ⟨817209802752,823358652416,30739005440,31297896448⟩ piece12_0bbabbbbbb = true :=
  fork_pass (by decide +kernel) eq12_0bbabbbbbba eq12_0bbabbbbbbb leaf12_0bbabbbbbba leaf12_0bbabbbbbbb

@[expose] def plan12_0bbabbbbb : Plan := .branch true plan12_0bbabbbbba plan12_0bbabbbbbb
theorem leaf12_0bbabbbbb : check false plan12_0bbabbbbb ⟨817209802752,823358652416,30180114432,31297896448⟩ piece12_0bbabbbbb = true :=
  fork_pass (by decide +kernel) eq12_0bbabbbbba eq12_0bbabbbbbb leaf12_0bbabbbbba leaf12_0bbabbbbbb

@[expose] def plan12_0bbabbbb : Plan := .branch false plan12_0bbabbbba plan12_0bbabbbbb
theorem leaf12_0bbabbbb : check false plan12_0bbabbbb ⟨811060953088,823358652416,30180114432,31297896448⟩ piece12_0bbabbbb = true :=
  fork_pass (by decide +kernel) eq12_0bbabbbba eq12_0bbabbbbb leaf12_0bbabbbba leaf12_0bbabbbbb

@[expose] def plan12_0bbabbb : Plan := .branch true plan12_0bbabbba plan12_0bbabbbb
theorem leaf12_0bbabbb : check false plan12_0bbabbb ⟨811060953088,823358652416,29062332416,31297896448⟩ piece12_0bbabbb = true :=
  fork_pass (by decide +kernel) eq12_0bbabbba eq12_0bbabbbb leaf12_0bbabbba leaf12_0bbabbbb

@[expose] def plan12_0bbabb : Plan := .branch false plan12_0bbabba plan12_0bbabbb
theorem leaf12_0bbabb : check false plan12_0bbabb ⟨798763253760,823358652416,29062332416,31297896448⟩ piece12_0bbabb = true :=
  fork_pass (by decide +kernel) eq12_0bbabba eq12_0bbabbb leaf12_0bbabba leaf12_0bbabbb

@[expose] def plan12_0bbab : Plan := .branch true plan12_0bbaba plan12_0bbabb
theorem leaf12_0bbab : check false plan12_0bbab ⟨798763253760,823358652416,26826768384,31297896448⟩ piece12_0bbab = true :=
  fork_pass (by decide +kernel) eq12_0bbaba eq12_0bbabb leaf12_0bbaba leaf12_0bbabb

@[expose] def plan12_0bba : Plan := .branch false plan12_0bbaa plan12_0bbab
theorem leaf12_0bba : check false plan12_0bba ⟨774167855104,823358652416,26826768384,31297896448⟩ piece12_0bba = true :=
  fork_pass (by decide +kernel) eq12_0bbaa eq12_0bbab leaf12_0bbaa leaf12_0bbab

@[expose] def piece12_0bbb : ℕ := eval% splitWord true true piece12_0bb
theorem eq12_0bbb : splitWord true true piece12_0bb = piece12_0bbb := by decide +kernel
@[expose] def piece12_0bbba : ℕ := eval% splitWord false false piece12_0bbb
theorem eq12_0bbba : splitWord false false piece12_0bbb = piece12_0bbba := by decide +kernel
@[expose] def plan12_0bbba : Plan := (.curve 888)
theorem leaf12_0bbba : check false plan12_0bbba ⟨774167855104,798763253760,31297896448,35769024512⟩ piece12_0bbba = true :=
  by decide +kernel

@[expose] def piece12_0bbbb : ℕ := eval% splitWord false true piece12_0bbb
theorem eq12_0bbbb : splitWord false true piece12_0bbb = piece12_0bbbb := by decide +kernel
@[expose] def piece12_0bbbba : ℕ := eval% splitWord true false piece12_0bbbb
theorem eq12_0bbbba : splitWord true false piece12_0bbbb = piece12_0bbbba := by decide +kernel
@[expose] def piece12_0bbbbaa : ℕ := eval% splitWord false false piece12_0bbbba
theorem eq12_0bbbbaa : splitWord false false piece12_0bbbba = piece12_0bbbbaa := by decide +kernel
@[expose] def plan12_0bbbbaa : Plan := (.curve 1603)
theorem leaf12_0bbbbaa : check false plan12_0bbbbaa ⟨798763253760,811060953088,31297896448,33533460480⟩ piece12_0bbbbaa = true :=
  by decide +kernel

@[expose] def piece12_0bbbbab : ℕ := eval% splitWord false true piece12_0bbbba
theorem eq12_0bbbbab : splitWord false true piece12_0bbbba = piece12_0bbbbab := by decide +kernel
@[expose] def piece12_0bbbbaba : ℕ := eval% splitWord true false piece12_0bbbbab
theorem eq12_0bbbbaba : splitWord true false piece12_0bbbbab = piece12_0bbbbaba := by decide +kernel
@[expose] def plan12_0bbbbaba : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2924) (.curve 2994)) (.branch true (.branch false (.curve 3098) (.curve 3154)) (.curve 3039))) (.curve 2654)) (.curve 2319))
theorem leaf12_0bbbbaba : check false plan12_0bbbbaba ⟨811060953088,823358652416,31297896448,32415678464⟩ piece12_0bbbbaba = true :=
  by decide +kernel

@[expose] def piece12_0bbbbabb : ℕ := eval% splitWord true true piece12_0bbbbab
theorem eq12_0bbbbabb : splitWord true true piece12_0bbbbab = piece12_0bbbbabb := by decide +kernel
@[expose] def plan12_0bbbbabb : Plan := (.curve 2190)
theorem leaf12_0bbbbabb : check false plan12_0bbbbabb ⟨811060953088,823358652416,32415678464,33533460480⟩ piece12_0bbbbabb = true :=
  by decide +kernel

@[expose] def plan12_0bbbbab : Plan := .branch true plan12_0bbbbaba plan12_0bbbbabb
theorem leaf12_0bbbbab : check false plan12_0bbbbab ⟨811060953088,823358652416,31297896448,33533460480⟩ piece12_0bbbbab = true :=
  fork_pass (by decide +kernel) eq12_0bbbbaba eq12_0bbbbabb leaf12_0bbbbaba leaf12_0bbbbabb

@[expose] def plan12_0bbbba : Plan := .branch false plan12_0bbbbaa plan12_0bbbbab
theorem leaf12_0bbbba : check false plan12_0bbbba ⟨798763253760,823358652416,31297896448,33533460480⟩ piece12_0bbbba = true :=
  fork_pass (by decide +kernel) eq12_0bbbbaa eq12_0bbbbab leaf12_0bbbbaa leaf12_0bbbbab

@[expose] def piece12_0bbbbb : ℕ := eval% splitWord true true piece12_0bbbb
theorem eq12_0bbbbb : splitWord true true piece12_0bbbb = piece12_0bbbbb := by decide +kernel
@[expose] def plan12_0bbbbb : Plan := (.curve 1557)
theorem leaf12_0bbbbb : check false plan12_0bbbbb ⟨798763253760,823358652416,33533460480,35769024512⟩ piece12_0bbbbb = true :=
  by decide +kernel

@[expose] def plan12_0bbbb : Plan := .branch true plan12_0bbbba plan12_0bbbbb
theorem leaf12_0bbbb : check false plan12_0bbbb ⟨798763253760,823358652416,31297896448,35769024512⟩ piece12_0bbbb = true :=
  fork_pass (by decide +kernel) eq12_0bbbba eq12_0bbbbb leaf12_0bbbba leaf12_0bbbbb

@[expose] def plan12_0bbb : Plan := .branch false plan12_0bbba plan12_0bbbb
theorem leaf12_0bbb : check false plan12_0bbb ⟨774167855104,823358652416,31297896448,35769024512⟩ piece12_0bbb = true :=
  fork_pass (by decide +kernel) eq12_0bbba eq12_0bbbb leaf12_0bbba leaf12_0bbbb

@[expose] def plan12_0bb : Plan := .branch true plan12_0bba plan12_0bbb
theorem leaf12_0bb : check false plan12_0bb ⟨774167855104,823358652416,26826768384,35769024512⟩ piece12_0bb = true :=
  fork_pass (by decide +kernel) eq12_0bba eq12_0bbb leaf12_0bba leaf12_0bbb

@[expose] def plan12_0b : Plan := .branch true plan12_0ba plan12_0bb
theorem leaf12_0b : check false plan12_0b ⟨774167855104,823358652416,17884512256,35769024512⟩ piece12_0b = true :=
  fork_pass (by decide +kernel) eq12_0ba eq12_0bb leaf12_0ba leaf12_0bb

@[expose] def plan12_0 : Plan := .branch true plan12_0a plan12_0b
theorem leaf12_0 : check false plan12_0 ⟨774167855104,823358652416,0,35769024512⟩ base12_0 = true :=
  fork_pass (by decide +kernel) eq12_0a eq12_0b leaf12_0a leaf12_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
