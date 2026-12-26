module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F100
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F100
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece13_0a : ℕ := eval% splitWord true false base13_0
theorem eq13_0a : splitWord true false base13_0 = piece13_0a := by decide +kernel
@[expose] def piece13_0aa : ℕ := eval% splitWord true false piece13_0a
theorem eq13_0aa : splitWord true false piece13_0a = piece13_0aa := by decide +kernel
@[expose] def piece13_0aaa : ℕ := eval% splitWord true false piece13_0aa
theorem eq13_0aaa : splitWord true false piece13_0aa = piece13_0aaa := by decide +kernel
@[expose] def piece13_0aaaa : ℕ := eval% splitWord true false piece13_0aaa
theorem eq13_0aaaa : splitWord true false piece13_0aaa = piece13_0aaaa := by decide +kernel
@[expose] def piece13_0aaaaa : ℕ := eval% splitWord true false piece13_0aaaa
theorem eq13_0aaaaa : splitWord true false piece13_0aaaa = piece13_0aaaaa := by decide +kernel
@[expose] def piece13_0aaaaaa : ℕ := eval% splitWord true false piece13_0aaaaa
theorem eq13_0aaaaaa : splitWord true false piece13_0aaaaa = piece13_0aaaaaa := by decide +kernel
@[expose] def piece13_0aaaaaaa : ℕ := eval% splitWord true false piece13_0aaaaaa
theorem eq13_0aaaaaaa : splitWord true false piece13_0aaaaaa = piece13_0aaaaaaa := by decide +kernel
@[expose] def plan13_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 2574102014935412)) (.pay 4694378677096924)) (.pay 6325326192255918)) (.pay 4178162317300356)) (.pay 8068289909290379)) (.pay 13278558516099704))
theorem leaf13_0aaaaaaa : check false plan13_0aaaaaaa ⟨823358652416,869059788800,0,279445504⟩ piece13_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece13_0aaaaaab : ℕ := eval% splitWord true true piece13_0aaaaaa
theorem eq13_0aaaaaab : splitWord true true piece13_0aaaaaa = piece13_0aaaaaab := by decide +kernel
@[expose] def plan13_0aaaaaab : Plan := (.pay 18709886082437567)
theorem leaf13_0aaaaaab : check false plan13_0aaaaaab ⟨823358652416,869059788800,279445504,558891008⟩ piece13_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan13_0aaaaaa : Plan := .branch true plan13_0aaaaaaa plan13_0aaaaaab
theorem leaf13_0aaaaaa : check false plan13_0aaaaaa ⟨823358652416,869059788800,0,558891008⟩ piece13_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq13_0aaaaaaa eq13_0aaaaaab leaf13_0aaaaaaa leaf13_0aaaaaab

@[expose] def piece13_0aaaaab : ℕ := eval% splitWord true true piece13_0aaaaa
theorem eq13_0aaaaab : splitWord true true piece13_0aaaaa = piece13_0aaaaab := by decide +kernel
@[expose] def plan13_0aaaaab : Plan := (.pay 36475840579151187)
theorem leaf13_0aaaaab : check false plan13_0aaaaab ⟨823358652416,869059788800,558891008,1117782016⟩ piece13_0aaaaab = true :=
  by decide +kernel

@[expose] def plan13_0aaaaa : Plan := .branch true plan13_0aaaaaa plan13_0aaaaab
theorem leaf13_0aaaaa : check false plan13_0aaaaa ⟨823358652416,869059788800,0,1117782016⟩ piece13_0aaaaa = true :=
  fork_pass (by decide +kernel) eq13_0aaaaaa eq13_0aaaaab leaf13_0aaaaaa leaf13_0aaaaab

@[expose] def piece13_0aaaab : ℕ := eval% splitWord true true piece13_0aaaa
theorem eq13_0aaaab : splitWord true true piece13_0aaaa = piece13_0aaaab := by decide +kernel
@[expose] def plan13_0aaaab : Plan := (.pay 91822815746272810)
theorem leaf13_0aaaab : check false plan13_0aaaab ⟨823358652416,869059788800,1117782016,2235564032⟩ piece13_0aaaab = true :=
  by decide +kernel

@[expose] def plan13_0aaaa : Plan := .branch true plan13_0aaaaa plan13_0aaaab
theorem leaf13_0aaaa : check false plan13_0aaaa ⟨823358652416,869059788800,0,2235564032⟩ piece13_0aaaa = true :=
  fork_pass (by decide +kernel) eq13_0aaaaa eq13_0aaaab leaf13_0aaaaa leaf13_0aaaab

@[expose] def piece13_0aaab : ℕ := eval% splitWord true true piece13_0aaa
theorem eq13_0aaab : splitWord true true piece13_0aaa = piece13_0aaab := by decide +kernel
@[expose] def plan13_0aaab : Plan := (.pay 111325098365098546)
theorem leaf13_0aaab : check false plan13_0aaab ⟨823358652416,869059788800,2235564032,4471128064⟩ piece13_0aaab = true :=
  by decide +kernel

@[expose] def plan13_0aaa : Plan := .branch true plan13_0aaaa plan13_0aaab
theorem leaf13_0aaa : check false plan13_0aaa ⟨823358652416,869059788800,0,4471128064⟩ piece13_0aaa = true :=
  fork_pass (by decide +kernel) eq13_0aaaa eq13_0aaab leaf13_0aaaa leaf13_0aaab

@[expose] def piece13_0aab : ℕ := eval% splitWord true true piece13_0aa
theorem eq13_0aab : splitWord true true piece13_0aa = piece13_0aab := by decide +kernel
@[expose] def plan13_0aab : Plan := (.pay 50107727457910205)
theorem leaf13_0aab : check false plan13_0aab ⟨823358652416,869059788800,4471128064,8942256128⟩ piece13_0aab = true :=
  by decide +kernel

@[expose] def plan13_0aa : Plan := .branch true plan13_0aaa plan13_0aab
theorem leaf13_0aa : check false plan13_0aa ⟨823358652416,869059788800,0,8942256128⟩ piece13_0aa = true :=
  fork_pass (by decide +kernel) eq13_0aaa eq13_0aab leaf13_0aaa leaf13_0aab

@[expose] def piece13_0ab : ℕ := eval% splitWord true true piece13_0a
theorem eq13_0ab : splitWord true true piece13_0a = piece13_0ab := by decide +kernel
@[expose] def plan13_0ab : Plan := (.pay 1502210553712532)
theorem leaf13_0ab : check false plan13_0ab ⟨823358652416,869059788800,8942256128,17884512256⟩ piece13_0ab = true :=
  by decide +kernel

@[expose] def plan13_0a : Plan := .branch true plan13_0aa plan13_0ab
theorem leaf13_0a : check false plan13_0a ⟨823358652416,869059788800,0,17884512256⟩ piece13_0a = true :=
  fork_pass (by decide +kernel) eq13_0aa eq13_0ab leaf13_0aa leaf13_0ab

@[expose] def piece13_0b : ℕ := eval% splitWord true true base13_0
theorem eq13_0b : splitWord true true base13_0 = piece13_0b := by decide +kernel
@[expose] def piece13_0ba : ℕ := eval% splitWord true false piece13_0b
theorem eq13_0ba : splitWord true false piece13_0b = piece13_0ba := by decide +kernel
@[expose] def plan13_0ba : Plan := (.curve 541)
theorem leaf13_0ba : check false plan13_0ba ⟨823358652416,869059788800,17884512256,26826768384⟩ piece13_0ba = true :=
  by decide +kernel

@[expose] def piece13_0bb : ℕ := eval% splitWord true true piece13_0b
theorem eq13_0bb : splitWord true true piece13_0b = piece13_0bb := by decide +kernel
@[expose] def piece13_0bba : ℕ := eval% splitWord true false piece13_0bb
theorem eq13_0bba : splitWord true false piece13_0bb = piece13_0bba := by decide +kernel
@[expose] def piece13_0bbaa : ℕ := eval% splitWord false false piece13_0bba
theorem eq13_0bbaa : splitWord false false piece13_0bba = piece13_0bbaa := by decide +kernel
@[expose] def piece13_0bbaaa : ℕ := eval% splitWord true false piece13_0bbaa
theorem eq13_0bbaaa : splitWord true false piece13_0bbaa = piece13_0bbaaa := by decide +kernel
@[expose] def plan13_0bbaaa : Plan := (.curve 1434)
theorem leaf13_0bbaaa : check false plan13_0bbaaa ⟨823358652416,846209220608,26826768384,29062332416⟩ piece13_0bbaaa = true :=
  by decide +kernel

@[expose] def piece13_0bbaab : ℕ := eval% splitWord true true piece13_0bbaa
theorem eq13_0bbaab : splitWord true true piece13_0bbaa = piece13_0bbaab := by decide +kernel
@[expose] def piece13_0bbaaba : ℕ := eval% splitWord false false piece13_0bbaab
theorem eq13_0bbaaba : splitWord false false piece13_0bbaab = piece13_0bbaaba := by decide +kernel
@[expose] def piece13_0bbaabaa : ℕ := eval% splitWord true false piece13_0bbaaba
theorem eq13_0bbaabaa : splitWord true false piece13_0bbaaba = piece13_0bbaabaa := by decide +kernel
@[expose] def piece13_0bbaabaaa : ℕ := eval% splitWord false false piece13_0bbaabaa
theorem eq13_0bbaabaaa : splitWord false false piece13_0bbaabaa = piece13_0bbaabaaa := by decide +kernel
@[expose] def piece13_0bbaabaaaa : ℕ := eval% splitWord true false piece13_0bbaabaaa
theorem eq13_0bbaabaaaa : splitWord true false piece13_0bbaabaaa = piece13_0bbaabaaaa := by decide +kernel
@[expose] def plan13_0bbaabaaaa : Plan := (.curve 2577)
theorem leaf13_0bbaabaaaa : check false plan13_0bbaabaaaa ⟨823358652416,829071294464,29062332416,29621223424⟩ piece13_0bbaabaaaa = true :=
  by decide +kernel

@[expose] def piece13_0bbaabaaab : ℕ := eval% splitWord true true piece13_0bbaabaaa
theorem eq13_0bbaabaaab : splitWord true true piece13_0bbaabaaa = piece13_0bbaabaaab := by decide +kernel
@[expose] def piece13_0bbaabaaaba : ℕ := eval% splitWord false false piece13_0bbaabaaab
theorem eq13_0bbaabaaaba : splitWord false false piece13_0bbaabaaab = piece13_0bbaabaaaba := by decide +kernel
@[expose] def plan13_0bbaabaaaba : Plan := (.curve 2744)
theorem leaf13_0bbaabaaaba : check false plan13_0bbaabaaaba ⟨823358652416,826214973440,29621223424,30180114432⟩ piece13_0bbaabaaaba = true :=
  by decide +kernel

@[expose] def piece13_0bbaabaaabb : ℕ := eval% splitWord false true piece13_0bbaabaaab
theorem eq13_0bbaabaaabb : splitWord false true piece13_0bbaabaaab = piece13_0bbaabaaabb := by decide +kernel
@[expose] def piece13_0bbaabaaabba : ℕ := eval% splitWord true false piece13_0bbaabaaabb
theorem eq13_0bbaabaaabba : splitWord true false piece13_0bbaabaaabb = piece13_0bbaabaaabba := by decide +kernel
@[expose] def plan13_0bbaabaaabba : Plan := (.curve 2976)
theorem leaf13_0bbaabaaabba : check false plan13_0bbaabaaabba ⟨826214973440,829071294464,29621223424,29900668928⟩ piece13_0bbaabaaabba = true :=
  by decide +kernel

@[expose] def piece13_0bbaabaaabbb : ℕ := eval% splitWord true true piece13_0bbaabaaabb
theorem eq13_0bbaabaaabbb : splitWord true true piece13_0bbaabaaabb = piece13_0bbaabaaabbb := by decide +kernel
@[expose] def piece13_0bbaabaaabbba : ℕ := eval% splitWord false false piece13_0bbaabaaabbb
theorem eq13_0bbaabaaabbba : splitWord false false piece13_0bbaabaaabbb = piece13_0bbaabaaabbba := by decide +kernel
@[expose] def plan13_0bbaabaaabbba : Plan := (.branch true (.curve 3228) (.branch false (.curve 3291) (.branch true (.curve 3314) (.curve 3318))))
theorem leaf13_0bbaabaaabbba : check false plan13_0bbaabaaabbba ⟨826214973440,827643133952,29900668928,30180114432⟩ piece13_0bbaabaaabbba = true :=
  by decide +kernel

@[expose] def piece13_0bbaabaaabbbb : ℕ := eval% splitWord false true piece13_0bbaabaaabbb
theorem eq13_0bbaabaaabbbb : splitWord false true piece13_0bbaabaaabbb = piece13_0bbaabaaabbbb := by decide +kernel
@[expose] def plan13_0bbaabaaabbbb : Plan := (.branch true (.branch false (.curve 3286) (.branch true (.curve 3312) (.curve 3316))) (.curve 3274))
theorem leaf13_0bbaabaaabbbb : check false plan13_0bbaabaaabbbb ⟨827643133952,829071294464,29900668928,30180114432⟩ piece13_0bbaabaaabbbb = true :=
  by decide +kernel

@[expose] def plan13_0bbaabaaabbb : Plan := .branch false plan13_0bbaabaaabbba plan13_0bbaabaaabbbb
theorem leaf13_0bbaabaaabbb : check false plan13_0bbaabaaabbb ⟨826214973440,829071294464,29900668928,30180114432⟩ piece13_0bbaabaaabbb = true :=
  fork_pass (by decide +kernel) eq13_0bbaabaaabbba eq13_0bbaabaaabbbb leaf13_0bbaabaaabbba leaf13_0bbaabaaabbbb

@[expose] def plan13_0bbaabaaabb : Plan := .branch true plan13_0bbaabaaabba plan13_0bbaabaaabbb
theorem leaf13_0bbaabaaabb : check false plan13_0bbaabaaabb ⟨826214973440,829071294464,29621223424,30180114432⟩ piece13_0bbaabaaabb = true :=
  fork_pass (by decide +kernel) eq13_0bbaabaaabba eq13_0bbaabaaabbb leaf13_0bbaabaaabba leaf13_0bbaabaaabbb

@[expose] def plan13_0bbaabaaab : Plan := .branch false plan13_0bbaabaaaba plan13_0bbaabaaabb
theorem leaf13_0bbaabaaab : check false plan13_0bbaabaaab ⟨823358652416,829071294464,29621223424,30180114432⟩ piece13_0bbaabaaab = true :=
  fork_pass (by decide +kernel) eq13_0bbaabaaaba eq13_0bbaabaaabb leaf13_0bbaabaaaba leaf13_0bbaabaaabb

@[expose] def plan13_0bbaabaaa : Plan := .branch true plan13_0bbaabaaaa plan13_0bbaabaaab
theorem leaf13_0bbaabaaa : check false plan13_0bbaabaaa ⟨823358652416,829071294464,29062332416,30180114432⟩ piece13_0bbaabaaa = true :=
  fork_pass (by decide +kernel) eq13_0bbaabaaaa eq13_0bbaabaaab leaf13_0bbaabaaaa leaf13_0bbaabaaab

@[expose] def piece13_0bbaabaab : ℕ := eval% splitWord false true piece13_0bbaabaa
theorem eq13_0bbaabaab : splitWord false true piece13_0bbaabaa = piece13_0bbaabaab := by decide +kernel
@[expose] def piece13_0bbaabaaba : ℕ := eval% splitWord true false piece13_0bbaabaab
theorem eq13_0bbaabaaba : splitWord true false piece13_0bbaabaab = piece13_0bbaabaaba := by decide +kernel
@[expose] def plan13_0bbaabaaba : Plan := (.branch false (.curve 2728) (.branch true (.curve 2966) (.branch false (.branch true (.curve 3225) (.branch false (.curve 3290) (.curve 3305))) (.branch true (.curve 3239) (.curve 3272)))))
theorem leaf13_0bbaabaaba : check false plan13_0bbaabaaba ⟨829071294464,834783936512,29062332416,29621223424⟩ piece13_0bbaabaaba = true :=
  by decide +kernel

@[expose] def piece13_0bbaabaabb : ℕ := eval% splitWord true true piece13_0bbaabaab
theorem eq13_0bbaabaabb : splitWord true true piece13_0bbaabaab = piece13_0bbaabaabb := by decide +kernel
@[expose] def piece13_0bbaabaabba : ℕ := eval% splitWord false false piece13_0bbaabaabb
theorem eq13_0bbaabaabba : splitWord false false piece13_0bbaabaabb = piece13_0bbaabaabba := by decide +kernel
@[expose] def plan13_0bbaabaabba : Plan := (.branch true (.branch false (.branch true (.curve 3213) (.branch false (.curve 3288) (.curve 3304))) (.branch true (.branch false (.curve 3284) (.curve 3301)) (.curve 3265))) (.curve 3026))
theorem leaf13_0bbaabaabba : check false plan13_0bbaabaabba ⟨829071294464,831927615488,29621223424,30180114432⟩ piece13_0bbaabaabba = true :=
  by decide +kernel

@[expose] def piece13_0bbaabaabbb : ℕ := eval% splitWord false true piece13_0bbaabaabb
theorem eq13_0bbaabaabbb : splitWord false true piece13_0bbaabaabb = piece13_0bbaabaabbb := by decide +kernel
@[expose] def plan13_0bbaabaabbb : Plan := (.curve 2822)
theorem leaf13_0bbaabaabbb : check false plan13_0bbaabaabbb ⟨831927615488,834783936512,29621223424,30180114432⟩ piece13_0bbaabaabbb = true :=
  by decide +kernel

@[expose] def plan13_0bbaabaabb : Plan := .branch false plan13_0bbaabaabba plan13_0bbaabaabbb
theorem leaf13_0bbaabaabb : check false plan13_0bbaabaabb ⟨829071294464,834783936512,29621223424,30180114432⟩ piece13_0bbaabaabb = true :=
  fork_pass (by decide +kernel) eq13_0bbaabaabba eq13_0bbaabaabbb leaf13_0bbaabaabba leaf13_0bbaabaabbb

@[expose] def plan13_0bbaabaab : Plan := .branch true plan13_0bbaabaaba plan13_0bbaabaabb
theorem leaf13_0bbaabaab : check false plan13_0bbaabaab ⟨829071294464,834783936512,29062332416,30180114432⟩ piece13_0bbaabaab = true :=
  fork_pass (by decide +kernel) eq13_0bbaabaaba eq13_0bbaabaabb leaf13_0bbaabaaba leaf13_0bbaabaabb

@[expose] def plan13_0bbaabaa : Plan := .branch false plan13_0bbaabaaa plan13_0bbaabaab
theorem leaf13_0bbaabaa : check false plan13_0bbaabaa ⟨823358652416,834783936512,29062332416,30180114432⟩ piece13_0bbaabaa = true :=
  fork_pass (by decide +kernel) eq13_0bbaabaaa eq13_0bbaabaab leaf13_0bbaabaaa leaf13_0bbaabaab

@[expose] def piece13_0bbaabab : ℕ := eval% splitWord true true piece13_0bbaaba
theorem eq13_0bbaabab : splitWord true true piece13_0bbaaba = piece13_0bbaabab := by decide +kernel
@[expose] def piece13_0bbaababa : ℕ := eval% splitWord false false piece13_0bbaabab
theorem eq13_0bbaababa : splitWord false false piece13_0bbaabab = piece13_0bbaababa := by decide +kernel
@[expose] def piece13_0bbaababaa : ℕ := eval% splitWord true false piece13_0bbaababa
theorem eq13_0bbaababaa : splitWord true false piece13_0bbaababa = piece13_0bbaababaa := by decide +kernel
@[expose] def piece13_0bbaababaaa : ℕ := eval% splitWord false false piece13_0bbaababaa
theorem eq13_0bbaababaaa : splitWord false false piece13_0bbaababaa = piece13_0bbaababaaa := by decide +kernel
@[expose] def piece13_0bbaababaaaa : ℕ := eval% splitWord true false piece13_0bbaababaaa
theorem eq13_0bbaababaaaa : splitWord true false piece13_0bbaababaaa = piece13_0bbaababaaaa := by decide +kernel
@[expose] def plan13_0bbaababaaaa : Plan := (.branch false (.branch true (.curve 3210) (.curve 3243)) (.branch true (.branch false (.curve 3283) (.curve 3300)) (.curve 3262)))
theorem leaf13_0bbaababaaaa : check false plan13_0bbaababaaaa ⟨823358652416,826214973440,30180114432,30459559936⟩ piece13_0bbaababaaaa = true :=
  by decide +kernel

@[expose] def piece13_0bbaababaaab : ℕ := eval% splitWord true true piece13_0bbaababaaa
theorem eq13_0bbaababaaab : splitWord true true piece13_0bbaababaaa = piece13_0bbaababaaab := by decide +kernel
@[expose] def plan13_0bbaababaaab : Plan := (.branch false (.branch true (.branch false (.curve 3281) (.curve 3298)) (.curve 3252)) (.curve 3170))
theorem leaf13_0bbaababaaab : check false plan13_0bbaababaaab ⟨823358652416,826214973440,30459559936,30739005440⟩ piece13_0bbaababaaab = true :=
  by decide +kernel

@[expose] def plan13_0bbaababaaa : Plan := .branch true plan13_0bbaababaaaa plan13_0bbaababaaab
theorem leaf13_0bbaababaaa : check false plan13_0bbaababaaa ⟨823358652416,826214973440,30180114432,30739005440⟩ piece13_0bbaababaaa = true :=
  fork_pass (by decide +kernel) eq13_0bbaababaaaa eq13_0bbaababaaab leaf13_0bbaababaaaa leaf13_0bbaababaaab

@[expose] def piece13_0bbaababaab : ℕ := eval% splitWord false true piece13_0bbaababaa
theorem eq13_0bbaababaab : splitWord false true piece13_0bbaababaa = piece13_0bbaababaab := by decide +kernel
@[expose] def plan13_0bbaababaab : Plan := (.curve 2779)
theorem leaf13_0bbaababaab : check false plan13_0bbaababaab ⟨826214973440,829071294464,30180114432,30739005440⟩ piece13_0bbaababaab = true :=
  by decide +kernel

@[expose] def plan13_0bbaababaa : Plan := .branch false plan13_0bbaababaaa plan13_0bbaababaab
theorem leaf13_0bbaababaa : check false plan13_0bbaababaa ⟨823358652416,829071294464,30180114432,30739005440⟩ piece13_0bbaababaa = true :=
  fork_pass (by decide +kernel) eq13_0bbaababaaa eq13_0bbaababaab leaf13_0bbaababaaa leaf13_0bbaababaab

@[expose] def piece13_0bbaababab : ℕ := eval% splitWord true true piece13_0bbaababa
theorem eq13_0bbaababab : splitWord true true piece13_0bbaababa = piece13_0bbaababab := by decide +kernel
@[expose] def plan13_0bbaababab : Plan := (.curve 2673)
theorem leaf13_0bbaababab : check false plan13_0bbaababab ⟨823358652416,829071294464,30739005440,31297896448⟩ piece13_0bbaababab = true :=
  by decide +kernel

@[expose] def plan13_0bbaababa : Plan := .branch true plan13_0bbaababaa plan13_0bbaababab
theorem leaf13_0bbaababa : check false plan13_0bbaababa ⟨823358652416,829071294464,30180114432,31297896448⟩ piece13_0bbaababa = true :=
  fork_pass (by decide +kernel) eq13_0bbaababaa eq13_0bbaababab leaf13_0bbaababaa leaf13_0bbaababab

@[expose] def piece13_0bbaababb : ℕ := eval% splitWord false true piece13_0bbaabab
theorem eq13_0bbaababb : splitWord false true piece13_0bbaabab = piece13_0bbaababb := by decide +kernel
@[expose] def plan13_0bbaababb : Plan := (.curve 2346)
theorem leaf13_0bbaababb : check false plan13_0bbaababb ⟨829071294464,834783936512,30180114432,31297896448⟩ piece13_0bbaababb = true :=
  by decide +kernel

@[expose] def plan13_0bbaabab : Plan := .branch false plan13_0bbaababa plan13_0bbaababb
theorem leaf13_0bbaabab : check false plan13_0bbaabab ⟨823358652416,834783936512,30180114432,31297896448⟩ piece13_0bbaabab = true :=
  fork_pass (by decide +kernel) eq13_0bbaababa eq13_0bbaababb leaf13_0bbaababa leaf13_0bbaababb

@[expose] def plan13_0bbaaba : Plan := .branch true plan13_0bbaabaa plan13_0bbaabab
theorem leaf13_0bbaaba : check false plan13_0bbaaba ⟨823358652416,834783936512,29062332416,31297896448⟩ piece13_0bbaaba = true :=
  fork_pass (by decide +kernel) eq13_0bbaabaa eq13_0bbaabab leaf13_0bbaabaa leaf13_0bbaabab

@[expose] def piece13_0bbaabb : ℕ := eval% splitWord false true piece13_0bbaab
theorem eq13_0bbaabb : splitWord false true piece13_0bbaab = piece13_0bbaabb := by decide +kernel
@[expose] def plan13_0bbaabb : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 3079) (.curve 3134)) (.curve 2996)) (.curve 2773)) (.curve 2657)) (.curve 2325)) (.curve 2196))
theorem leaf13_0bbaabb : check false plan13_0bbaabb ⟨834783936512,846209220608,29062332416,31297896448⟩ piece13_0bbaabb = true :=
  by decide +kernel

@[expose] def plan13_0bbaab : Plan := .branch false plan13_0bbaaba plan13_0bbaabb
theorem leaf13_0bbaab : check false plan13_0bbaab ⟨823358652416,846209220608,29062332416,31297896448⟩ piece13_0bbaab = true :=
  fork_pass (by decide +kernel) eq13_0bbaaba eq13_0bbaabb leaf13_0bbaaba leaf13_0bbaabb

@[expose] def plan13_0bbaa : Plan := .branch true plan13_0bbaaa plan13_0bbaab
theorem leaf13_0bbaa : check false plan13_0bbaa ⟨823358652416,846209220608,26826768384,31297896448⟩ piece13_0bbaa = true :=
  fork_pass (by decide +kernel) eq13_0bbaaa eq13_0bbaab leaf13_0bbaaa leaf13_0bbaab

@[expose] def piece13_0bbab : ℕ := eval% splitWord false true piece13_0bba
theorem eq13_0bbab : splitWord false true piece13_0bba = piece13_0bbab := by decide +kernel
@[expose] def plan13_0bbab : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 2226) (.curve 2299)) (.curve 2155)) (.curve 1664)) (.branch false (.curve 1626) (.branch true (.curve 2128) (.curve 2202))))
theorem leaf13_0bbab : check false plan13_0bbab ⟨846209220608,869059788800,26826768384,31297896448⟩ piece13_0bbab = true :=
  by decide +kernel

@[expose] def plan13_0bba : Plan := .branch false plan13_0bbaa plan13_0bbab
theorem leaf13_0bba : check false plan13_0bba ⟨823358652416,869059788800,26826768384,31297896448⟩ piece13_0bba = true :=
  fork_pass (by decide +kernel) eq13_0bbaa eq13_0bbab leaf13_0bbaa leaf13_0bbab

@[expose] def piece13_0bbb : ℕ := eval% splitWord true true piece13_0bb
theorem eq13_0bbb : splitWord true true piece13_0bb = piece13_0bbb := by decide +kernel
@[expose] def plan13_0bbb : Plan := (.branch false (.branch true (.curve 1449) (.curve 1530)) (.branch true (.curve 1485) (.curve 1558)))
theorem leaf13_0bbb : check false plan13_0bbb ⟨823358652416,869059788800,31297896448,35769024512⟩ piece13_0bbb = true :=
  by decide +kernel

@[expose] def plan13_0bb : Plan := .branch true plan13_0bba plan13_0bbb
theorem leaf13_0bb : check false plan13_0bb ⟨823358652416,869059788800,26826768384,35769024512⟩ piece13_0bb = true :=
  fork_pass (by decide +kernel) eq13_0bba eq13_0bbb leaf13_0bba leaf13_0bbb

@[expose] def plan13_0b : Plan := .branch true plan13_0ba plan13_0bb
theorem leaf13_0b : check false plan13_0b ⟨823358652416,869059788800,17884512256,35769024512⟩ piece13_0b = true :=
  fork_pass (by decide +kernel) eq13_0ba eq13_0bb leaf13_0ba leaf13_0bb

@[expose] def plan13_0 : Plan := .branch true plan13_0a plan13_0b
theorem leaf13_0 : check false plan13_0 ⟨823358652416,869059788800,0,35769024512⟩ base13_0 = true :=
  fork_pass (by decide +kernel) eq13_0a eq13_0b leaf13_0a leaf13_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
