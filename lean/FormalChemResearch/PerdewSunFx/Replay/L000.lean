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

@[expose] def piece0_0a : ℕ := eval% splitWord true false base0_0
theorem eq0_0a : splitWord true false base0_0 = piece0_0a := by decide +kernel
@[expose] def piece0_0aa : ℕ := eval% splitWord true false piece0_0a
theorem eq0_0aa : splitWord true false piece0_0a = piece0_0aa := by decide +kernel
@[expose] def piece0_0aaa : ℕ := eval% splitWord true false piece0_0aa
theorem eq0_0aaa : splitWord true false piece0_0aa = piece0_0aaa := by decide +kernel
@[expose] def piece0_0aaaa : ℕ := eval% splitWord true false piece0_0aaa
theorem eq0_0aaaa : splitWord true false piece0_0aaa = piece0_0aaaa := by decide +kernel
@[expose] def piece0_0aaaaa : ℕ := eval% splitWord true false piece0_0aaaa
theorem eq0_0aaaaa : splitWord true false piece0_0aaaa = piece0_0aaaaa := by decide +kernel
@[expose] def piece0_0aaaaaa : ℕ := eval% splitWord true false piece0_0aaaaa
theorem eq0_0aaaaaa : splitWord true false piece0_0aaaaa = piece0_0aaaaaa := by decide +kernel
@[expose] def piece0_0aaaaaaa : ℕ := eval% splitWord true false piece0_0aaaaaa
theorem eq0_0aaaaaaa : splitWord true false piece0_0aaaaaa = piece0_0aaaaaaa := by decide +kernel
@[expose] def piece0_0aaaaaaaa : ℕ := eval% splitWord true false piece0_0aaaaaaa
theorem eq0_0aaaaaaaa : splitWord true false piece0_0aaaaaaa = piece0_0aaaaaaaa := by decide +kernel
@[expose] def piece0_0aaaaaaaaa : ℕ := eval% splitWord true false piece0_0aaaaaaaa
theorem eq0_0aaaaaaaaa : splitWord true false piece0_0aaaaaaaa = piece0_0aaaaaaaaa := by decide +kernel
@[expose] def plan0_0aaaaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true .tail (.branch true (.branch true .tail (.pay 46253264259190)) (.curve 3310))) (.curve 3200)) (.curve 3068)) (.curve 2883))
theorem leaf0_0aaaaaaaaa : check false plan0_0aaaaaaaaa ⟨0,71538049024,0,69861376⟩ piece0_0aaaaaaaaa = true :=
  by decide +kernel

@[expose] def piece0_0aaaaaaaab : ℕ := eval% splitWord true true piece0_0aaaaaaaa
theorem eq0_0aaaaaaaab : splitWord true true piece0_0aaaaaaaa = piece0_0aaaaaaaab := by decide +kernel
@[expose] def plan0_0aaaaaaaab : Plan := (.curve 2709)
theorem leaf0_0aaaaaaaab : check false plan0_0aaaaaaaab ⟨0,71538049024,69861376,139722752⟩ piece0_0aaaaaaaab = true :=
  by decide +kernel

@[expose] def plan0_0aaaaaaaa : Plan := .branch true plan0_0aaaaaaaaa plan0_0aaaaaaaab
theorem leaf0_0aaaaaaaa : check false plan0_0aaaaaaaa ⟨0,71538049024,0,139722752⟩ piece0_0aaaaaaaa = true :=
  fork_pass (by decide +kernel) eq0_0aaaaaaaaa eq0_0aaaaaaaab leaf0_0aaaaaaaaa leaf0_0aaaaaaaab

@[expose] def piece0_0aaaaaaab : ℕ := eval% splitWord true true piece0_0aaaaaaa
theorem eq0_0aaaaaaab : splitWord true true piece0_0aaaaaaa = piece0_0aaaaaaab := by decide +kernel
@[expose] def plan0_0aaaaaaab : Plan := (.branch true (.curve 2639) (.curve 2714))
theorem leaf0_0aaaaaaab : check false plan0_0aaaaaaab ⟨0,71538049024,139722752,279445504⟩ piece0_0aaaaaaab = true :=
  by decide +kernel

@[expose] def plan0_0aaaaaaa : Plan := .branch true plan0_0aaaaaaaa plan0_0aaaaaaab
theorem leaf0_0aaaaaaa : check false plan0_0aaaaaaa ⟨0,71538049024,0,279445504⟩ piece0_0aaaaaaa = true :=
  fork_pass (by decide +kernel) eq0_0aaaaaaaa eq0_0aaaaaaab leaf0_0aaaaaaaa leaf0_0aaaaaaab

@[expose] def piece0_0aaaaaab : ℕ := eval% splitWord true true piece0_0aaaaaa
theorem eq0_0aaaaaab : splitWord true true piece0_0aaaaaa = piece0_0aaaaaab := by decide +kernel
@[expose] def plan0_0aaaaaab : Plan := (.curve 2212)
theorem leaf0_0aaaaaab : check false plan0_0aaaaaab ⟨0,71538049024,279445504,558891008⟩ piece0_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan0_0aaaaaa : Plan := .branch true plan0_0aaaaaaa plan0_0aaaaaab
theorem leaf0_0aaaaaa : check false plan0_0aaaaaa ⟨0,71538049024,0,558891008⟩ piece0_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq0_0aaaaaaa eq0_0aaaaaab leaf0_0aaaaaaa leaf0_0aaaaaab

@[expose] def piece0_0aaaaab : ℕ := eval% splitWord true true piece0_0aaaaa
theorem eq0_0aaaaab : splitWord true true piece0_0aaaaa = piece0_0aaaaab := by decide +kernel
@[expose] def plan0_0aaaaab : Plan := (.branch true (.branch true (.curve 2426) (.curve 2484)) (.branch true (.curve 2428) (.curve 2486)))
theorem leaf0_0aaaaab : check false plan0_0aaaaab ⟨0,71538049024,558891008,1117782016⟩ piece0_0aaaaab = true :=
  by decide +kernel

@[expose] def plan0_0aaaaa : Plan := .branch true plan0_0aaaaaa plan0_0aaaaab
theorem leaf0_0aaaaa : check false plan0_0aaaaa ⟨0,71538049024,0,1117782016⟩ piece0_0aaaaa = true :=
  fork_pass (by decide +kernel) eq0_0aaaaaa eq0_0aaaaab leaf0_0aaaaaa leaf0_0aaaaab

@[expose] def piece0_0aaaab : ℕ := eval% splitWord true true piece0_0aaaa
theorem eq0_0aaaab : splitWord true true piece0_0aaaa = piece0_0aaaab := by decide +kernel
@[expose] def plan0_0aaaab : Plan := (.branch true (.branch true (.branch true (.curve 2425) (.curve 2483)) (.curve 2220)) (.branch true (.curve 2139) (.branch true (.branch true (.curve 2638) (.curve 2713)) (.curve 2488))))
theorem leaf0_0aaaab : check false plan0_0aaaab ⟨0,71538049024,1117782016,2235564032⟩ piece0_0aaaab = true :=
  by decide +kernel

@[expose] def plan0_0aaaa : Plan := .branch true plan0_0aaaaa plan0_0aaaab
theorem leaf0_0aaaa : check false plan0_0aaaa ⟨0,71538049024,0,2235564032⟩ piece0_0aaaa = true :=
  fork_pass (by decide +kernel) eq0_0aaaaa eq0_0aaaab leaf0_0aaaaa leaf0_0aaaab

@[expose] def piece0_0aaab : ℕ := eval% splitWord true true piece0_0aaa
theorem eq0_0aaab : splitWord true true piece0_0aaa = piece0_0aaab := by decide +kernel
@[expose] def piece0_0aaaba : ℕ := eval% splitWord true false piece0_0aaab
theorem eq0_0aaaba : splitWord true false piece0_0aaab = piece0_0aaaba := by decide +kernel
@[expose] def piece0_0aaabaa : ℕ := eval% splitWord true false piece0_0aaaba
theorem eq0_0aaabaa : splitWord true false piece0_0aaaba = piece0_0aaabaa := by decide +kernel
@[expose] def plan0_0aaabaa : Plan := (.branch true (.curve 2137) (.branch true (.branch false (.branch true (.curve 2843) (.curve 2868)) (.curve 2550)) (.curve 2485)))
theorem leaf0_0aaabaa : check false plan0_0aaabaa ⟨0,71538049024,2235564032,2794455040⟩ piece0_0aaabaa = true :=
  by decide +kernel

@[expose] def piece0_0aaabab : ℕ := eval% splitWord true true piece0_0aaaba
theorem eq0_0aaabab : splitWord true true piece0_0aaaba = piece0_0aaabab := by decide +kernel
@[expose] def plan0_0aaabab : Plan := (.branch true (.curve 2138) (.branch true (.curve 2429) (.curve 2487)))
theorem leaf0_0aaabab : check false plan0_0aaabab ⟨0,71538049024,2794455040,3353346048⟩ piece0_0aaabab = true :=
  by decide +kernel

@[expose] def plan0_0aaaba : Plan := .branch true plan0_0aaabaa plan0_0aaabab
theorem leaf0_0aaaba : check false plan0_0aaaba ⟨0,71538049024,2235564032,3353346048⟩ piece0_0aaaba = true :=
  fork_pass (by decide +kernel) eq0_0aaabaa eq0_0aaabab leaf0_0aaabaa leaf0_0aaabab

@[expose] def piece0_0aaabb : ℕ := eval% splitWord true true piece0_0aaab
theorem eq0_0aaabb : splitWord true true piece0_0aaab = piece0_0aaabb := by decide +kernel
@[expose] def plan0_0aaabb : Plan := (.branch true (.curve 1799) (.branch true (.branch true (.curve 2427) (.branch false (.curve 2526) (.curve 2570))) (.curve 2222)))
theorem leaf0_0aaabb : check false plan0_0aaabb ⟨0,71538049024,3353346048,4471128064⟩ piece0_0aaabb = true :=
  by decide +kernel

@[expose] def plan0_0aaab : Plan := .branch true plan0_0aaaba plan0_0aaabb
theorem leaf0_0aaab : check false plan0_0aaab ⟨0,71538049024,2235564032,4471128064⟩ piece0_0aaab = true :=
  fork_pass (by decide +kernel) eq0_0aaaba eq0_0aaabb leaf0_0aaaba leaf0_0aaabb

@[expose] def plan0_0aaa : Plan := .branch true plan0_0aaaa plan0_0aaab
theorem leaf0_0aaa : check false plan0_0aaa ⟨0,71538049024,0,4471128064⟩ piece0_0aaa = true :=
  fork_pass (by decide +kernel) eq0_0aaaa eq0_0aaab leaf0_0aaaa leaf0_0aaab

@[expose] def piece0_0aab : ℕ := eval% splitWord true true piece0_0aa
theorem eq0_0aab : splitWord true true piece0_0aa = piece0_0aab := by decide +kernel
@[expose] def piece0_0aaba : ℕ := eval% splitWord true false piece0_0aab
theorem eq0_0aaba : splitWord true false piece0_0aab = piece0_0aaba := by decide +kernel
@[expose] def piece0_0aabaa : ℕ := eval% splitWord true false piece0_0aaba
theorem eq0_0aabaa : splitWord true false piece0_0aaba = piece0_0aabaa := by decide +kernel
@[expose] def piece0_0aabaaa : ℕ := eval% splitWord true false piece0_0aabaa
theorem eq0_0aabaaa : splitWord true false piece0_0aabaa = piece0_0aabaaa := by decide +kernel
@[expose] def plan0_0aabaaa : Plan := (.branch true (.curve 2136) (.branch false (.branch true (.curve 2614) (.branch false (.branch true (.curve 2949) (.curve 3024)) (.curve 2818))) (.curve 2374)))
theorem leaf0_0aabaaa : check false plan0_0aabaaa ⟨0,71538049024,4471128064,5030019072⟩ piece0_0aabaaa = true :=
  by decide +kernel

@[expose] def piece0_0aabaab : ℕ := eval% splitWord true true piece0_0aabaa
theorem eq0_0aabaab : splitWord true true piece0_0aabaa = piece0_0aabaab := by decide +kernel
@[expose] def piece0_0aabaaba : ℕ := eval% splitWord true false piece0_0aabaab
theorem eq0_0aabaaba : splitWord true false piece0_0aabaab = piece0_0aabaaba := by decide +kernel
@[expose] def plan0_0aabaaba : Plan := (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 3080) (.curve 3136)) (.curve 2998)) (.curve 2777)) (.curve 2665)) (.curve 2336))
theorem leaf0_0aabaaba : check false plan0_0aabaaba ⟨0,71538049024,5030019072,5309464576⟩ piece0_0aabaaba = true :=
  by decide +kernel

@[expose] def piece0_0aabaabb : ℕ := eval% splitWord true true piece0_0aabaab
theorem eq0_0aabaabb : splitWord true true piece0_0aabaab = piece0_0aabaabb := by decide +kernel
@[expose] def plan0_0aabaabb : Plan := (.branch false (.branch true (.curve 2615) (.branch false (.curve 2758) (.curve 2819))) (.curve 2375))
theorem leaf0_0aabaabb : check false plan0_0aabaabb ⟨0,71538049024,5309464576,5588910080⟩ piece0_0aabaabb = true :=
  by decide +kernel

@[expose] def plan0_0aabaab : Plan := .branch true plan0_0aabaaba plan0_0aabaabb
theorem leaf0_0aabaab : check false plan0_0aabaab ⟨0,71538049024,5030019072,5588910080⟩ piece0_0aabaab = true :=
  fork_pass (by decide +kernel) eq0_0aabaaba eq0_0aabaabb leaf0_0aabaaba leaf0_0aabaabb

@[expose] def plan0_0aabaa : Plan := .branch true plan0_0aabaaa plan0_0aabaab
theorem leaf0_0aabaa : check false plan0_0aabaa ⟨0,71538049024,4471128064,5588910080⟩ piece0_0aabaa = true :=
  fork_pass (by decide +kernel) eq0_0aabaaa eq0_0aabaab leaf0_0aabaaa leaf0_0aabaab

@[expose] def piece0_0aabab : ℕ := eval% splitWord true true piece0_0aaba
theorem eq0_0aabab : splitWord true true piece0_0aaba = piece0_0aabab := by decide +kernel
@[expose] def plan0_0aabab : Plan := (.branch true (.branch true (.branch false (.curve 2254) (.curve 2335)) (.curve 2221)) (.branch true (.curve 2140) (.branch false (.curve 2287) (.curve 2376))))
theorem leaf0_0aabab : check false plan0_0aabab ⟨0,71538049024,5588910080,6706692096⟩ piece0_0aabab = true :=
  by decide +kernel

@[expose] def plan0_0aaba : Plan := .branch true plan0_0aabaa plan0_0aabab
theorem leaf0_0aaba : check false plan0_0aaba ⟨0,71538049024,4471128064,6706692096⟩ piece0_0aaba = true :=
  fork_pass (by decide +kernel) eq0_0aabaa eq0_0aabab leaf0_0aabaa leaf0_0aabab

@[expose] def piece0_0aabb : ℕ := eval% splitWord true true piece0_0aab
theorem eq0_0aabb : splitWord true true piece0_0aab = piece0_0aabb := by decide +kernel
@[expose] def plan0_0aabb : Plan := (.branch true (.branch true (.curve 1797) (.curve 1905)) (.branch true (.curve 1800) (.branch false (.branch true (.curve 2405) (.curve 2465)) (.curve 2068))))
theorem leaf0_0aabb : check false plan0_0aabb ⟨0,71538049024,6706692096,8942256128⟩ piece0_0aabb = true :=
  by decide +kernel

@[expose] def plan0_0aab : Plan := .branch true plan0_0aaba plan0_0aabb
theorem leaf0_0aab : check false plan0_0aab ⟨0,71538049024,4471128064,8942256128⟩ piece0_0aab = true :=
  fork_pass (by decide +kernel) eq0_0aaba eq0_0aabb leaf0_0aaba leaf0_0aabb

@[expose] def plan0_0aa : Plan := .branch true plan0_0aaa plan0_0aab
theorem leaf0_0aa : check false plan0_0aa ⟨0,71538049024,0,8942256128⟩ piece0_0aa = true :=
  fork_pass (by decide +kernel) eq0_0aaa eq0_0aab leaf0_0aaa leaf0_0aab

@[expose] def piece0_0ab : ℕ := eval% splitWord true true piece0_0a
theorem eq0_0ab : splitWord true true piece0_0a = piece0_0ab := by decide +kernel
@[expose] def piece0_0aba : ℕ := eval% splitWord true false piece0_0ab
theorem eq0_0aba : splitWord true false piece0_0ab = piece0_0aba := by decide +kernel
@[expose] def piece0_0abaa : ℕ := eval% splitWord true false piece0_0aba
theorem eq0_0abaa : splitWord true false piece0_0aba = piece0_0abaa := by decide +kernel
@[expose] def piece0_0abaaa : ℕ := eval% splitWord true false piece0_0abaa
theorem eq0_0abaaa : splitWord true false piece0_0abaa = piece0_0abaaa := by decide +kernel
@[expose] def plan0_0abaaa : Plan := (.branch true (.branch false (.curve 1945) (.curve 2022)) (.branch false (.branch true (.curve 2404) (.curve 2464)) (.curve 2065)))
theorem leaf0_0abaaa : check false plan0_0abaaa ⟨0,71538049024,8942256128,10060038144⟩ piece0_0abaaa = true :=
  by decide +kernel

@[expose] def piece0_0abaab : ℕ := eval% splitWord true true piece0_0abaa
theorem eq0_0abaab : splitWord true true piece0_0abaa = piece0_0abaab := by decide +kernel
@[expose] def plan0_0abaab : Plan := (.branch true (.branch false (.curve 1946) (.curve 2024)) (.branch false (.curve 1977) (.curve 2067)))
theorem leaf0_0abaab : check false plan0_0abaab ⟨0,71538049024,10060038144,11177820160⟩ piece0_0abaab = true :=
  by decide +kernel

@[expose] def plan0_0abaa : Plan := .branch true plan0_0abaaa plan0_0abaab
theorem leaf0_0abaa : check false plan0_0abaa ⟨0,71538049024,8942256128,11177820160⟩ piece0_0abaa = true :=
  fork_pass (by decide +kernel) eq0_0abaaa eq0_0abaab leaf0_0abaaa leaf0_0abaab

@[expose] def piece0_0abab : ℕ := eval% splitWord true true piece0_0aba
theorem eq0_0abab : splitWord true true piece0_0aba = piece0_0abab := by decide +kernel
@[expose] def piece0_0ababa : ℕ := eval% splitWord true false piece0_0abab
theorem eq0_0ababa : splitWord true false piece0_0abab = piece0_0ababa := by decide +kernel
@[expose] def piece0_0ababaa : ℕ := eval% splitWord true false piece0_0ababa
theorem eq0_0ababaa : splitWord true false piece0_0ababa = piece0_0ababaa := by decide +kernel
@[expose] def piece0_0ababaaa : ℕ := eval% splitWord false false piece0_0ababaa
theorem eq0_0ababaaa : splitWord false false piece0_0ababaa = piece0_0ababaaa := by decide +kernel
@[expose] def plan0_0ababaaa : Plan := (.branch true (.branch false (.branch true (.curve 2839) (.branch false (.curve 2900) (.curve 2914))) (.curve 2535)) (.branch false (.branch true (.curve 2844) (.curve 2870)) (.curve 2554)))
theorem leaf0_0ababaaa : check false plan0_0ababaaa ⟨0,35769024512,11177820160,11736711168⟩ piece0_0ababaaa = true :=
  by decide +kernel

@[expose] def piece0_0ababaab : ℕ := eval% splitWord false true piece0_0ababaa
theorem eq0_0ababaab : splitWord false true piece0_0ababaa = piece0_0ababaab := by decide +kernel
@[expose] def plan0_0ababaab : Plan := (.curve 2023)
theorem leaf0_0ababaab : check false plan0_0ababaab ⟨35769024512,71538049024,11177820160,11736711168⟩ piece0_0ababaab = true :=
  by decide +kernel

@[expose] def plan0_0ababaa : Plan := .branch false plan0_0ababaaa plan0_0ababaab
theorem leaf0_0ababaa : check false plan0_0ababaa ⟨0,71538049024,11177820160,11736711168⟩ piece0_0ababaa = true :=
  fork_pass (by decide +kernel) eq0_0ababaaa eq0_0ababaab leaf0_0ababaaa leaf0_0ababaab

@[expose] def piece0_0ababab : ℕ := eval% splitWord true true piece0_0ababa
theorem eq0_0ababab : splitWord true true piece0_0ababa = piece0_0ababab := by decide +kernel
@[expose] def plan0_0ababab : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2841) (.curve 2865)) (.curve 2542)) (.branch false (.branch true (.curve 2846) (.curve 2872)) (.curve 2560))) (.curve 2066))
theorem leaf0_0ababab : check false plan0_0ababab ⟨0,71538049024,11736711168,12295602176⟩ piece0_0ababab = true :=
  by decide +kernel

@[expose] def plan0_0ababa : Plan := .branch true plan0_0ababaa plan0_0ababab
theorem leaf0_0ababa : check false plan0_0ababa ⟨0,71538049024,11177820160,12295602176⟩ piece0_0ababa = true :=
  fork_pass (by decide +kernel) eq0_0ababaa eq0_0ababab leaf0_0ababaa leaf0_0ababab

@[expose] def piece0_0ababb : ℕ := eval% splitWord true true piece0_0abab
theorem eq0_0ababb : splitWord true true piece0_0abab = piece0_0ababb := by decide +kernel
@[expose] def plan0_0ababb : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 2494) (.curve 2536)) (.curve 2446)) (.curve 2025)) (.curve 1907))
theorem leaf0_0ababb : check false plan0_0ababb ⟨0,71538049024,12295602176,13413384192⟩ piece0_0ababb = true :=
  by decide +kernel

@[expose] def plan0_0abab : Plan := .branch true plan0_0ababa plan0_0ababb
theorem leaf0_0abab : check false plan0_0abab ⟨0,71538049024,11177820160,13413384192⟩ piece0_0abab = true :=
  fork_pass (by decide +kernel) eq0_0ababa eq0_0ababb leaf0_0ababa leaf0_0ababb

@[expose] def plan0_0aba : Plan := .branch true plan0_0abaa plan0_0abab
theorem leaf0_0aba : check false plan0_0aba ⟨0,71538049024,8942256128,13413384192⟩ piece0_0aba = true :=
  fork_pass (by decide +kernel) eq0_0abaa eq0_0abab leaf0_0abaa leaf0_0abab

@[expose] def piece0_0abb : ℕ := eval% splitWord true true piece0_0ab
theorem eq0_0abb : splitWord true true piece0_0ab = piece0_0abb := by decide +kernel
@[expose] def plan0_0abb : Plan := (.branch true (.branch true (.curve 1492) (.branch true (.curve 1798) (.curve 1906))) (.branch true (.curve 1494) (.curve 1572)))
theorem leaf0_0abb : check false plan0_0abb ⟨0,71538049024,13413384192,17884512256⟩ piece0_0abb = true :=
  by decide +kernel

@[expose] def plan0_0ab : Plan := .branch true plan0_0aba plan0_0abb
theorem leaf0_0ab : check false plan0_0ab ⟨0,71538049024,8942256128,17884512256⟩ piece0_0ab = true :=
  fork_pass (by decide +kernel) eq0_0aba eq0_0abb leaf0_0aba leaf0_0abb

@[expose] def plan0_0a : Plan := .branch true plan0_0aa plan0_0ab
theorem leaf0_0a : check false plan0_0a ⟨0,71538049024,0,17884512256⟩ piece0_0a = true :=
  fork_pass (by decide +kernel) eq0_0aa eq0_0ab leaf0_0aa leaf0_0ab

@[expose] def piece0_0b : ℕ := eval% splitWord true true base0_0
theorem eq0_0b : splitWord true true base0_0 = piece0_0b := by decide +kernel
@[expose] def piece0_0ba : ℕ := eval% splitWord true false piece0_0b
theorem eq0_0ba : splitWord true false piece0_0b = piece0_0ba := by decide +kernel
@[expose] def piece0_0baa : ℕ := eval% splitWord true false piece0_0ba
theorem eq0_0baa : splitWord true false piece0_0ba = piece0_0baa := by decide +kernel
@[expose] def piece0_0baaa : ℕ := eval% splitWord true false piece0_0baa
theorem eq0_0baaa : splitWord true false piece0_0baa = piece0_0baaa := by decide +kernel
@[expose] def piece0_0baaaa : ℕ := eval% splitWord true false piece0_0baaa
theorem eq0_0baaaa : splitWord true false piece0_0baaa = piece0_0baaaa := by decide +kernel
@[expose] def plan0_0baaaa : Plan := (.curve 1489)
theorem leaf0_0baaaa : check false plan0_0baaaa ⟨0,71538049024,17884512256,19002294272⟩ piece0_0baaaa = true :=
  by decide +kernel

@[expose] def piece0_0baaab : ℕ := eval% splitWord true true piece0_0baaa
theorem eq0_0baaab : splitWord true true piece0_0baaa = piece0_0baaab := by decide +kernel
@[expose] def piece0_0baaaba : ℕ := eval% splitWord false false piece0_0baaab
theorem eq0_0baaaba : splitWord false false piece0_0baaab = piece0_0baaaba := by decide +kernel
@[expose] def piece0_0baaabaa : ℕ := eval% splitWord true false piece0_0baaaba
theorem eq0_0baaabaa : splitWord true false piece0_0baaaba = piece0_0baaabaa := by decide +kernel
@[expose] def plan0_0baaabaa : Plan := (.branch false (.branch true (.curve 2582) (.branch false (.branch true (.curve 2940) (.branch false (.branch true (.curve 3220) (.curve 3253)) (.curve 3174))) (.curve 2808))) (.curve 2312))
theorem leaf0_0baaabaa : check false plan0_0baaabaa ⟨0,35769024512,19002294272,19561185280⟩ piece0_0baaabaa = true :=
  by decide +kernel

@[expose] def piece0_0baaabab : ℕ := eval% splitWord true true piece0_0baaaba
theorem eq0_0baaabab : splitWord true true piece0_0baaaba = piece0_0baaabab := by decide +kernel
@[expose] def plan0_0baaabab : Plan := (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 3081) (.curve 3137)) (.curve 3000)) (.curve 2781)) (.branch false (.curve 2753) (.curve 2814))) (.curve 2358))
theorem leaf0_0baaabab : check false plan0_0baaabab ⟨0,35769024512,19561185280,20120076288⟩ piece0_0baaabab = true :=
  by decide +kernel

@[expose] def plan0_0baaaba : Plan := .branch true plan0_0baaabaa plan0_0baaabab
theorem leaf0_0baaaba : check false plan0_0baaaba ⟨0,35769024512,19002294272,20120076288⟩ piece0_0baaaba = true :=
  fork_pass (by decide +kernel) eq0_0baaabaa eq0_0baaabab leaf0_0baaabaa leaf0_0baaabab

@[expose] def piece0_0baaabb : ℕ := eval% splitWord false true piece0_0baaab
theorem eq0_0baaabb : splitWord false true piece0_0baaab = piece0_0baaabb := by decide +kernel
@[expose] def plan0_0baaabb : Plan := (.curve 1706)
theorem leaf0_0baaabb : check false plan0_0baaabb ⟨35769024512,71538049024,19002294272,20120076288⟩ piece0_0baaabb = true :=
  by decide +kernel

@[expose] def plan0_0baaab : Plan := .branch false plan0_0baaaba plan0_0baaabb
theorem leaf0_0baaab : check false plan0_0baaab ⟨0,71538049024,19002294272,20120076288⟩ piece0_0baaab = true :=
  fork_pass (by decide +kernel) eq0_0baaaba eq0_0baaabb leaf0_0baaaba leaf0_0baaabb

@[expose] def plan0_0baaa : Plan := .branch true plan0_0baaaa plan0_0baaab
theorem leaf0_0baaa : check false plan0_0baaa ⟨0,71538049024,17884512256,20120076288⟩ piece0_0baaa = true :=
  fork_pass (by decide +kernel) eq0_0baaaa eq0_0baaab leaf0_0baaaa leaf0_0baaab

@[expose] def piece0_0baab : ℕ := eval% splitWord true true piece0_0baa
theorem eq0_0baab : splitWord true true piece0_0baa = piece0_0baab := by decide +kernel
@[expose] def piece0_0baaba : ℕ := eval% splitWord true false piece0_0baab
theorem eq0_0baaba : splitWord true false piece0_0baab = piece0_0baaba := by decide +kernel
@[expose] def plan0_0baaba : Plan := (.branch false (.branch true (.branch false (.branch true (.branch false (.branch true (.curve 2922) (.curve 2991)) (.curve 2769)) (.curve 2648)) (.curve 2301)) (.curve 2160)) (.curve 1671))
theorem leaf0_0baaba : check false plan0_0baaba ⟨0,71538049024,20120076288,21237858304⟩ piece0_0baaba = true :=
  by decide +kernel

@[expose] def piece0_0baabb : ℕ := eval% splitWord true true piece0_0baab
theorem eq0_0baabb : splitWord true true piece0_0baab = piece0_0baabb := by decide +kernel
@[expose] def plan0_0baabb : Plan := (.curve 1568)
theorem leaf0_0baabb : check false plan0_0baabb ⟨0,71538049024,21237858304,22355640320⟩ piece0_0baabb = true :=
  by decide +kernel

@[expose] def plan0_0baab : Plan := .branch true plan0_0baaba plan0_0baabb
theorem leaf0_0baab : check false plan0_0baab ⟨0,71538049024,20120076288,22355640320⟩ piece0_0baab = true :=
  fork_pass (by decide +kernel) eq0_0baaba eq0_0baabb leaf0_0baaba leaf0_0baabb

@[expose] def plan0_0baa : Plan := .branch true plan0_0baaa plan0_0baab
theorem leaf0_0baa : check false plan0_0baa ⟨0,71538049024,17884512256,22355640320⟩ piece0_0baa = true :=
  fork_pass (by decide +kernel) eq0_0baaa eq0_0baab leaf0_0baaa leaf0_0baab

@[expose] def piece0_0bab : ℕ := eval% splitWord true true piece0_0ba
theorem eq0_0bab : splitWord true true piece0_0ba = piece0_0bab := by decide +kernel
@[expose] def plan0_0bab : Plan := (.branch true (.branch true (.curve 1490) (.branch false (.curve 1635) (.curve 1707))) (.branch true (.curve 1493) (.curve 1569)))
theorem leaf0_0bab : check false plan0_0bab ⟨0,71538049024,22355640320,26826768384⟩ piece0_0bab = true :=
  by decide +kernel

@[expose] def plan0_0ba : Plan := .branch true plan0_0baa plan0_0bab
theorem leaf0_0ba : check false plan0_0ba ⟨0,71538049024,17884512256,26826768384⟩ piece0_0ba = true :=
  fork_pass (by decide +kernel) eq0_0baa eq0_0bab leaf0_0baa leaf0_0bab

@[expose] def piece0_0bb : ℕ := eval% splitWord true true piece0_0b
theorem eq0_0bb : splitWord true true piece0_0b = piece0_0bb := by decide +kernel
@[expose] def plan0_0bb : Plan := (.branch true (.branch true (.curve 1055) (.curve 1169)) (.branch true (.curve 1066) (.curve 1176)))
theorem leaf0_0bb : check false plan0_0bb ⟨0,71538049024,26826768384,35769024512⟩ piece0_0bb = true :=
  by decide +kernel

@[expose] def plan0_0b : Plan := .branch true plan0_0ba plan0_0bb
theorem leaf0_0b : check false plan0_0b ⟨0,71538049024,17884512256,35769024512⟩ piece0_0b = true :=
  fork_pass (by decide +kernel) eq0_0ba eq0_0bb leaf0_0ba leaf0_0bb

@[expose] def plan0_0 : Plan := .branch true plan0_0a plan0_0b
theorem leaf0_0 : check false plan0_0 ⟨0,71538049024,0,35769024512⟩ base0_0 = true :=
  fork_pass (by decide +kernel) eq0_0a eq0_0b leaf0_0a leaf0_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
