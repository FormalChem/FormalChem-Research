module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public import FormalChemResearch.PerdewSunFx.Replay.DeepStart
meta import FormalChemResearch.PerdewSunFx.Replay.DeepStart

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece0_3aba : ℕ := eval% splitWord true false piece0_3ab
theorem eq0_3aba : splitWord true false piece0_3ab = piece0_3aba := by decide +kernel
@[expose] def piece0_3abaa : ℕ := eval% splitWord false false piece0_3aba
theorem eq0_3abaa : splitWord false false piece0_3aba = piece0_3abaa := by decide +kernel
@[expose] def piece0_3abaaa : ℕ := eval% splitWord true false piece0_3abaa
theorem eq0_3abaaa : splitWord true false piece0_3abaa = piece0_3abaaa := by decide +kernel
@[expose] def piece0_3abaaaa : ℕ := eval% splitWord false false piece0_3abaaa
theorem eq0_3abaaaa : splitWord false false piece0_3abaaa = piece0_3abaaaa := by decide +kernel
@[expose] def plan0_3abaaaa : Plan := (.curve 1577)
theorem leaf0_3abaaaa : check false plan0_3abaaaa ⟨0,17884512256,116635205632,118900129792⟩ piece0_3abaaaa = true :=
  by decide +kernel

@[expose] def piece0_3abaaab : ℕ := eval% splitWord false true piece0_3abaaa
theorem eq0_3abaaab : splitWord false true piece0_3abaaa = piece0_3abaaab := by decide +kernel
@[expose] def piece0_3abaaaba : ℕ := eval% splitWord true false piece0_3abaaab
theorem eq0_3abaaaba : splitWord true false piece0_3abaaab = piece0_3abaaaba := by decide +kernel
@[expose] def plan0_3abaaaba : Plan := (.branch false (.curve 2237) (.branch true (.curve 2622) (.branch false (.curve 2759) (.branch true (.curve 2983) (.curve 3062)))))
theorem leaf0_3abaaaba : check false plan0_3abaaaba ⟨17884512256,35769024512,116635205632,117767667712⟩ piece0_3abaaaba = true :=
  by decide +kernel

@[expose] def piece0_3abaaabb : ℕ := eval% splitWord true true piece0_3abaaab
theorem eq0_3abaaabb : splitWord true true piece0_3abaaab = piece0_3abaaabb := by decide +kernel
@[expose] def piece0_3abaaabba : ℕ := eval% splitWord false false piece0_3abaaabb
theorem eq0_3abaaabba : splitWord false false piece0_3abaaabb = piece0_3abaaabba := by decide +kernel
@[expose] def plan0_3abaaabba : Plan := (.branch true (.curve 2604) (.branch false (.curve 2754) (.branch true (.curve 2980) (.branch false (.curve 3128) (.curve 3191)))))
theorem leaf0_3abaaabba : check false plan0_3abaaabba ⟨17884512256,26826768384,117767667712,118900129792⟩ piece0_3abaaabba = true :=
  by decide +kernel

@[expose] def piece0_3abaaabbb : ℕ := eval% splitWord false true piece0_3abaaabb
theorem eq0_3abaaabbb : splitWord false true piece0_3abaaabb = piece0_3abaaabbb := by decide +kernel
@[expose] def plan0_3abaaabbb : Plan := (.branch true (.branch false (.branch true (.curve 2932) (.curve 3010)) (.branch true (.curve 2972) (.curve 3049))) (.branch false (.branch true (.curve 2957) (.curve 3033)) (.curve 2831)))
theorem leaf0_3abaaabbb : check false plan0_3abaaabbb ⟨26826768384,35769024512,117767667712,118900129792⟩ piece0_3abaaabbb = true :=
  by decide +kernel

@[expose] def plan0_3abaaabb : Plan := .branch false plan0_3abaaabba plan0_3abaaabbb
theorem leaf0_3abaaabb : check false plan0_3abaaabb ⟨17884512256,35769024512,117767667712,118900129792⟩ piece0_3abaaabb = true :=
  fork_pass (by decide +kernel) eq0_3abaaabba eq0_3abaaabbb leaf0_3abaaabba leaf0_3abaaabbb

@[expose] def plan0_3abaaab : Plan := .branch true plan0_3abaaaba plan0_3abaaabb
theorem leaf0_3abaaab : check false plan0_3abaaab ⟨17884512256,35769024512,116635205632,118900129792⟩ piece0_3abaaab = true :=
  fork_pass (by decide +kernel) eq0_3abaaaba eq0_3abaaabb leaf0_3abaaaba leaf0_3abaaabb

@[expose] def plan0_3abaaa : Plan := .branch false plan0_3abaaaa plan0_3abaaab
theorem leaf0_3abaaa : check false plan0_3abaaa ⟨0,35769024512,116635205632,118900129792⟩ piece0_3abaaa = true :=
  fork_pass (by decide +kernel) eq0_3abaaaa eq0_3abaaab leaf0_3abaaaa leaf0_3abaaab

@[expose] def piece0_3abaab : ℕ := eval% splitWord true true piece0_3abaa
theorem eq0_3abaab : splitWord true true piece0_3abaa = piece0_3abaab := by decide +kernel
@[expose] def piece0_3abaaba : ℕ := eval% splitWord false false piece0_3abaab
theorem eq0_3abaaba : splitWord false false piece0_3abaab = piece0_3abaaba := by decide +kernel
@[expose] def piece0_3abaabaa : ℕ := eval% splitWord true false piece0_3abaaba
theorem eq0_3abaabaa : splitWord true false piece0_3abaaba = piece0_3abaabaa := by decide +kernel
@[expose] def piece0_3abaabaaa : ℕ := eval% splitWord false false piece0_3abaabaa
theorem eq0_3abaabaaa : splitWord false false piece0_3abaabaa = piece0_3abaabaaa := by decide +kernel
@[expose] def plan0_3abaabaaa : Plan := (.curve 2229)
theorem leaf0_3abaabaaa : check false plan0_3abaabaaa ⟨0,8942256128,118900129792,120032591872⟩ piece0_3abaabaaa = true :=
  by decide +kernel

@[expose] def piece0_3abaabaab : ℕ := eval% splitWord false true piece0_3abaabaa
theorem eq0_3abaabaab : splitWord false true piece0_3abaabaa = piece0_3abaabaab := by decide +kernel
@[expose] def plan0_3abaabaab : Plan := (.branch true (.curve 2618) (.branch false (.branch true (.curve 2951) (.curve 3025)) (.branch true (.branch false (.curve 3109) (.branch true (.curve 3235) (.curve 3268))) (.curve 3061))))
theorem leaf0_3abaabaab : check false plan0_3abaabaab ⟨8942256128,17884512256,118900129792,120032591872⟩ piece0_3abaabaab = true :=
  by decide +kernel

@[expose] def plan0_3abaabaa : Plan := .branch false plan0_3abaabaaa plan0_3abaabaab
theorem leaf0_3abaabaa : check false plan0_3abaabaa ⟨0,17884512256,118900129792,120032591872⟩ piece0_3abaabaa = true :=
  fork_pass (by decide +kernel) eq0_3abaabaaa eq0_3abaabaab leaf0_3abaabaaa leaf0_3abaabaab

@[expose] def piece0_3abaabab : ℕ := eval% splitWord true true piece0_3abaaba
theorem eq0_3abaabab : splitWord true true piece0_3abaaba = piece0_3abaabab := by decide +kernel
@[expose] def piece0_3abaababa : ℕ := eval% splitWord false false piece0_3abaabab
theorem eq0_3abaababa : splitWord false false piece0_3abaabab = piece0_3abaababa := by decide +kernel
@[expose] def piece0_3abaababaa : ℕ := eval% splitWord true false piece0_3abaababa
theorem eq0_3abaababaa : splitWord true false piece0_3abaababa = piece0_3abaababaa := by decide +kernel
@[expose] def plan0_3abaababaa : Plan := (.branch false (.curve 2725) (.branch true (.curve 2965) (.branch false (.curve 3123) (.curve 3185))))
theorem leaf0_3abaababaa : check false plan0_3abaababaa ⟨0,8942256128,120032591872,120598822912⟩ piece0_3abaababaa = true :=
  by decide +kernel

@[expose] def piece0_3abaababab : ℕ := eval% splitWord true true piece0_3abaababa
theorem eq0_3abaababab : splitWord true true piece0_3abaababa = piece0_3abaababab := by decide +kernel
@[expose] def plan0_3abaababab : Plan := (.branch false (.branch true (.curve 2944) (.curve 3020)) (.branch true (.branch false (.curve 3107) (.curve 3162)) (.curve 3056)))
theorem leaf0_3abaababab : check false plan0_3abaababab ⟨0,8942256128,120598822912,121165053952⟩ piece0_3abaababab = true :=
  by decide +kernel

@[expose] def plan0_3abaababa : Plan := .branch true plan0_3abaababaa plan0_3abaababab
theorem leaf0_3abaababa : check false plan0_3abaababa ⟨0,8942256128,120032591872,121165053952⟩ piece0_3abaababa = true :=
  fork_pass (by decide +kernel) eq0_3abaababaa eq0_3abaababab leaf0_3abaababaa leaf0_3abaababab

@[expose] def piece0_3abaababb : ℕ := eval% splitWord false true piece0_3abaabab
theorem eq0_3abaababb : splitWord false true piece0_3abaabab = piece0_3abaababb := by decide +kernel
@[expose] def plan0_3abaababb : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 3083) (.branch true (.curve 3230) (.curve 3263))) (.curve 3007)) (.curve 2789)) (.curve 2697))
theorem leaf0_3abaababb : check false plan0_3abaababb ⟨8942256128,17884512256,120032591872,121165053952⟩ piece0_3abaababb = true :=
  by decide +kernel

@[expose] def plan0_3abaabab : Plan := .branch false plan0_3abaababa plan0_3abaababb
theorem leaf0_3abaabab : check false plan0_3abaabab ⟨0,17884512256,120032591872,121165053952⟩ piece0_3abaabab = true :=
  fork_pass (by decide +kernel) eq0_3abaababa eq0_3abaababb leaf0_3abaababa leaf0_3abaababb

@[expose] def plan0_3abaaba : Plan := .branch true plan0_3abaabaa plan0_3abaabab
theorem leaf0_3abaaba : check false plan0_3abaaba ⟨0,17884512256,118900129792,121165053952⟩ piece0_3abaaba = true :=
  fork_pass (by decide +kernel) eq0_3abaabaa eq0_3abaabab leaf0_3abaabaa leaf0_3abaabab

@[expose] def piece0_3abaabb : ℕ := eval% splitWord false true piece0_3abaab
theorem eq0_3abaabb : splitWord false true piece0_3abaab = piece0_3abaabb := by decide +kernel
@[expose] def piece0_3abaabba : ℕ := eval% splitWord true false piece0_3abaabb
theorem eq0_3abaabba : splitWord true false piece0_3abaabb = piece0_3abaabba := by decide +kernel
@[expose] def piece0_3abaabbaa : ℕ := eval% splitWord false false piece0_3abaabba
theorem eq0_3abaabbaa : splitWord false false piece0_3abaabba = piece0_3abaabbaa := by decide +kernel
@[expose] def piece0_3abaabbaaa : ℕ := eval% splitWord true false piece0_3abaabbaa
theorem eq0_3abaabbaaa : splitWord true false piece0_3abaabbaa = piece0_3abaabbaaa := by decide +kernel
@[expose] def plan0_3abaabbaaa : Plan := (.branch false (.branch true (.branch false (.curve 3078) (.curve 3133)) (.curve 2995)) (.branch true (.curve 2960) (.curve 3040)))
theorem leaf0_3abaabbaaa : check false plan0_3abaabbaaa ⟨17884512256,26826768384,118900129792,119466360832⟩ piece0_3abaabbaaa = true :=
  by decide +kernel

@[expose] def piece0_3abaabbaab : ℕ := eval% splitWord true true piece0_3abaabbaa
theorem eq0_3abaabbaab : splitWord true true piece0_3abaabbaa = piece0_3abaabbaab := by decide +kernel
@[expose] def plan0_3abaabbaab : Plan := (.branch false (.branch true (.curve 2942) (.curve 3018)) (.curve 2809))
theorem leaf0_3abaabbaab : check false plan0_3abaabbaab ⟨17884512256,26826768384,119466360832,120032591872⟩ piece0_3abaabbaab = true :=
  by decide +kernel

@[expose] def plan0_3abaabbaa : Plan := .branch true plan0_3abaabbaaa plan0_3abaabbaab
theorem leaf0_3abaabbaa : check false plan0_3abaabbaa ⟨17884512256,26826768384,118900129792,120032591872⟩ piece0_3abaabbaa = true :=
  fork_pass (by decide +kernel) eq0_3abaabbaaa eq0_3abaabbaab leaf0_3abaabbaaa leaf0_3abaabbaab

@[expose] def piece0_3abaabbab : ℕ := eval% splitWord false true piece0_3abaabba
theorem eq0_3abaabbab : splitWord false true piece0_3abaabba = piece0_3abaabbab := by decide +kernel
@[expose] def plan0_3abaabbab : Plan := (.curve 2324)
theorem leaf0_3abaabbab : check false plan0_3abaabbab ⟨26826768384,35769024512,118900129792,120032591872⟩ piece0_3abaabbab = true :=
  by decide +kernel

@[expose] def plan0_3abaabba : Plan := .branch false plan0_3abaabbaa plan0_3abaabbab
theorem leaf0_3abaabba : check false plan0_3abaabba ⟨17884512256,35769024512,118900129792,120032591872⟩ piece0_3abaabba = true :=
  fork_pass (by decide +kernel) eq0_3abaabbaa eq0_3abaabbab leaf0_3abaabbaa leaf0_3abaabbab

@[expose] def piece0_3abaabbb : ℕ := eval% splitWord true true piece0_3abaabb
theorem eq0_3abaabbb : splitWord true true piece0_3abaabb = piece0_3abaabbb := by decide +kernel
@[expose] def plan0_3abaabbb : Plan := (.curve 2195)
theorem leaf0_3abaabbb : check false plan0_3abaabbb ⟨17884512256,35769024512,120032591872,121165053952⟩ piece0_3abaabbb = true :=
  by decide +kernel

@[expose] def plan0_3abaabb : Plan := .branch true plan0_3abaabba plan0_3abaabbb
theorem leaf0_3abaabb : check false plan0_3abaabb ⟨17884512256,35769024512,118900129792,121165053952⟩ piece0_3abaabb = true :=
  fork_pass (by decide +kernel) eq0_3abaabba eq0_3abaabbb leaf0_3abaabba leaf0_3abaabbb

@[expose] def plan0_3abaab : Plan := .branch false plan0_3abaaba plan0_3abaabb
theorem leaf0_3abaab : check false plan0_3abaab ⟨0,35769024512,118900129792,121165053952⟩ piece0_3abaab = true :=
  fork_pass (by decide +kernel) eq0_3abaaba eq0_3abaabb leaf0_3abaaba leaf0_3abaabb

@[expose] def plan0_3abaa : Plan := .branch true plan0_3abaaa plan0_3abaab
theorem leaf0_3abaa : check false plan0_3abaa ⟨0,35769024512,116635205632,121165053952⟩ piece0_3abaa = true :=
  fork_pass (by decide +kernel) eq0_3abaaa eq0_3abaab leaf0_3abaaa leaf0_3abaab

@[expose] def piece0_3abab : ℕ := eval% splitWord false true piece0_3aba
theorem eq0_3abab : splitWord false true piece0_3aba = piece0_3abab := by decide +kernel
@[expose] def piece0_3ababa : ℕ := eval% splitWord true false piece0_3abab
theorem eq0_3ababa : splitWord true false piece0_3abab = piece0_3ababa := by decide +kernel
@[expose] def piece0_3ababaa : ℕ := eval% splitWord false false piece0_3ababa
theorem eq0_3ababaa : splitWord false false piece0_3ababa = piece0_3ababaa := by decide +kernel
@[expose] def piece0_3ababaaa : ℕ := eval% splitWord true false piece0_3ababaa
theorem eq0_3ababaaa : splitWord true false piece0_3ababaa = piece0_3ababaaa := by decide +kernel
@[expose] def piece0_3ababaaaa : ℕ := eval% splitWord false false piece0_3ababaaa
theorem eq0_3ababaaaa : splitWord false false piece0_3ababaaa = piece0_3ababaaaa := by decide +kernel
@[expose] def piece0_3ababaaaaa : ℕ := eval% splitWord true false piece0_3ababaaaa
theorem eq0_3ababaaaaa : splitWord true false piece0_3ababaaaa = piece0_3ababaaaaa := by decide +kernel
@[expose] def plan0_3ababaaaaa : Plan := (.branch false (.branch true (.curve 2921) (.curve 2990)) (.branch true (.curve 2958) (.curve 3038)))
theorem leaf0_3ababaaaaa : check false plan0_3ababaaaaa ⟨35769024512,44711280640,116635205632,117201436672⟩ piece0_3ababaaaaa = true :=
  by decide +kernel

@[expose] def piece0_3ababaaaab : ℕ := eval% splitWord true true piece0_3ababaaaa
theorem eq0_3ababaaaab : splitWord true true piece0_3ababaaaa = piece0_3ababaaaab := by decide +kernel
@[expose] def plan0_3ababaaaab : Plan := (.branch false (.branch true (.branch false (.curve 3087) (.curve 3143)) (.curve 3015)) (.curve 2804))
theorem leaf0_3ababaaaab : check false plan0_3ababaaaab ⟨35769024512,44711280640,117201436672,117767667712⟩ piece0_3ababaaaab = true :=
  by decide +kernel

@[expose] def plan0_3ababaaaa : Plan := .branch true plan0_3ababaaaaa plan0_3ababaaaab
theorem leaf0_3ababaaaa : check false plan0_3ababaaaa ⟨35769024512,44711280640,116635205632,117767667712⟩ piece0_3ababaaaa = true :=
  fork_pass (by decide +kernel) eq0_3ababaaaaa eq0_3ababaaaab leaf0_3ababaaaaa leaf0_3ababaaaab

@[expose] def piece0_3ababaaab : ℕ := eval% splitWord false true piece0_3ababaaa
theorem eq0_3ababaaab : splitWord false true piece0_3ababaaa = piece0_3ababaaab := by decide +kernel
@[expose] def plan0_3ababaaab : Plan := (.curve 2298)
theorem leaf0_3ababaaab : check false plan0_3ababaaab ⟨44711280640,53653536768,116635205632,117767667712⟩ piece0_3ababaaab = true :=
  by decide +kernel

@[expose] def plan0_3ababaaa : Plan := .branch false plan0_3ababaaaa plan0_3ababaaab
theorem leaf0_3ababaaa : check false plan0_3ababaaa ⟨35769024512,53653536768,116635205632,117767667712⟩ piece0_3ababaaa = true :=
  fork_pass (by decide +kernel) eq0_3ababaaaa eq0_3ababaaab leaf0_3ababaaaa leaf0_3ababaaab

@[expose] def piece0_3ababaab : ℕ := eval% splitWord true true piece0_3ababaa
theorem eq0_3ababaab : splitWord true true piece0_3ababaa = piece0_3ababaab := by decide +kernel
@[expose] def plan0_3ababaab : Plan := (.curve 2154)
theorem leaf0_3ababaab : check false plan0_3ababaab ⟨35769024512,53653536768,117767667712,118900129792⟩ piece0_3ababaab = true :=
  by decide +kernel

@[expose] def plan0_3ababaa : Plan := .branch true plan0_3ababaaa plan0_3ababaab
theorem leaf0_3ababaa : check false plan0_3ababaa ⟨35769024512,53653536768,116635205632,118900129792⟩ piece0_3ababaa = true :=
  fork_pass (by decide +kernel) eq0_3ababaaa eq0_3ababaab leaf0_3ababaaa leaf0_3ababaab

@[expose] def piece0_3ababab : ℕ := eval% splitWord false true piece0_3ababa
theorem eq0_3ababab : splitWord false true piece0_3ababa = piece0_3ababab := by decide +kernel
@[expose] def plan0_3ababab : Plan := (.curve 1662)
theorem leaf0_3ababab : check false plan0_3ababab ⟨53653536768,71538049024,116635205632,118900129792⟩ piece0_3ababab = true :=
  by decide +kernel

@[expose] def plan0_3ababa : Plan := .branch false plan0_3ababaa plan0_3ababab
theorem leaf0_3ababa : check false plan0_3ababa ⟨35769024512,71538049024,116635205632,118900129792⟩ piece0_3ababa = true :=
  fork_pass (by decide +kernel) eq0_3ababaa eq0_3ababab leaf0_3ababaa leaf0_3ababab

@[expose] def piece0_3ababb : ℕ := eval% splitWord true true piece0_3abab
theorem eq0_3ababb : splitWord true true piece0_3abab = piece0_3ababb := by decide +kernel
@[expose] def plan0_3ababb : Plan := (.curve 1540)
theorem leaf0_3ababb : check false plan0_3ababb ⟨35769024512,71538049024,118900129792,121165053952⟩ piece0_3ababb = true :=
  by decide +kernel

@[expose] def plan0_3abab : Plan := .branch true plan0_3ababa plan0_3ababb
theorem leaf0_3abab : check false plan0_3abab ⟨35769024512,71538049024,116635205632,121165053952⟩ piece0_3abab = true :=
  fork_pass (by decide +kernel) eq0_3ababa eq0_3ababb leaf0_3ababa leaf0_3ababb

@[expose] def plan0_3aba : Plan := .branch false plan0_3abaa plan0_3abab
theorem leaf0_3aba : check false plan0_3aba ⟨0,71538049024,116635205632,121165053952⟩ piece0_3aba = true :=
  fork_pass (by decide +kernel) eq0_3abaa eq0_3abab leaf0_3abaa leaf0_3abab

end FormalChemResearch.PerdewSunFx.D128.Replay
