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

@[expose] def piece0_1a : ℕ := eval% splitWord true false base0_1
theorem eq0_1a : splitWord true false base0_1 = piece0_1a := by decide +kernel
@[expose] def piece0_1aa : ℕ := eval% splitWord true false piece0_1a
theorem eq0_1aa : splitWord true false piece0_1a = piece0_1aa := by decide +kernel
@[expose] def piece0_1aaa : ℕ := eval% splitWord true false piece0_1aa
theorem eq0_1aaa : splitWord true false piece0_1aa = piece0_1aaa := by decide +kernel
@[expose] def piece0_1aaaa : ℕ := eval% splitWord true false piece0_1aaa
theorem eq0_1aaaa : splitWord true false piece0_1aaa = piece0_1aaaa := by decide +kernel
@[expose] def plan0_1aaaa : Plan := (.curve 1049)
theorem leaf0_1aaaa : check false plan0_1aaaa ⟨0,71538049024,35769024512,38008782848⟩ piece0_1aaaa = true :=
  by decide +kernel

@[expose] def piece0_1aaab : ℕ := eval% splitWord true true piece0_1aaa
theorem eq0_1aaab : splitWord true true piece0_1aaa = piece0_1aaab := by decide +kernel
@[expose] def piece0_1aaaba : ℕ := eval% splitWord false false piece0_1aaab
theorem eq0_1aaaba : splitWord false false piece0_1aaab = piece0_1aaaba := by decide +kernel
@[expose] def plan0_1aaaba : Plan := (.branch true (.curve 1747) (.branch false (.curve 1958) (.curve 2043)))
theorem leaf0_1aaaba : check false plan0_1aaaba ⟨0,35769024512,38008782848,40248541184⟩ piece0_1aaaba = true :=
  by decide +kernel

@[expose] def piece0_1aaabb : ℕ := eval% splitWord false true piece0_1aaab
theorem eq0_1aaabb : splitWord false true piece0_1aaab = piece0_1aaabb := by decide +kernel
@[expose] def piece0_1aaabba : ℕ := eval% splitWord true false piece0_1aaabb
theorem eq0_1aaabba : splitWord true false piece0_1aaabb = piece0_1aaabba := by decide +kernel
@[expose] def plan0_1aaabba : Plan := (.branch false (.curve 1941) (.branch true (.curve 2413) (.branch false (.branch true (.curve 2848) (.curve 2874)) (.curve 2565))))
theorem leaf0_1aaabba : check false plan0_1aaabba ⟨35769024512,71538049024,38008782848,39128662016⟩ piece0_1aaabba = true :=
  by decide +kernel

@[expose] def piece0_1aaabbb : ℕ := eval% splitWord true true piece0_1aaabb
theorem eq0_1aaabbb : splitWord true true piece0_1aaabb = piece0_1aaabbb := by decide +kernel
@[expose] def plan0_1aaabbb : Plan := (.branch false (.branch true (.branch false (.curve 2499) (.curve 2541)) (.curve 2462)) (.curve 2063))
theorem leaf0_1aaabbb : check false plan0_1aaabbb ⟨35769024512,71538049024,39128662016,40248541184⟩ piece0_1aaabbb = true :=
  by decide +kernel

@[expose] def plan0_1aaabb : Plan := .branch true plan0_1aaabba plan0_1aaabbb
theorem leaf0_1aaabb : check false plan0_1aaabb ⟨35769024512,71538049024,38008782848,40248541184⟩ piece0_1aaabb = true :=
  fork_pass (by decide +kernel) eq0_1aaabba eq0_1aaabbb leaf0_1aaabba leaf0_1aaabbb

@[expose] def plan0_1aaab : Plan := .branch false plan0_1aaaba plan0_1aaabb
theorem leaf0_1aaab : check false plan0_1aaab ⟨0,71538049024,38008782848,40248541184⟩ piece0_1aaab = true :=
  fork_pass (by decide +kernel) eq0_1aaaba eq0_1aaabb leaf0_1aaaba leaf0_1aaabb

@[expose] def plan0_1aaa : Plan := .branch true plan0_1aaaa plan0_1aaab
theorem leaf0_1aaa : check false plan0_1aaa ⟨0,71538049024,35769024512,40248541184⟩ piece0_1aaa = true :=
  fork_pass (by decide +kernel) eq0_1aaaa eq0_1aaab leaf0_1aaaa leaf0_1aaab

@[expose] def piece0_1aab : ℕ := eval% splitWord true true piece0_1aa
theorem eq0_1aab : splitWord true true piece0_1aa = piece0_1aab := by decide +kernel
@[expose] def piece0_1aaba : ℕ := eval% splitWord true false piece0_1aab
theorem eq0_1aaba : splitWord true false piece0_1aab = piece0_1aaba := by decide +kernel
@[expose] def piece0_1aabaa : ℕ := eval% splitWord false false piece0_1aaba
theorem eq0_1aabaa : splitWord false false piece0_1aaba = piece0_1aabaa := by decide +kernel
@[expose] def plan0_1aabaa : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 2490) (.curve 2528)) (.curve 2431)) (.curve 1985)) (.branch false (.curve 1952) (.curve 2035)))
theorem leaf0_1aabaa : check false plan0_1aabaa ⟨0,35769024512,40248541184,42488299520⟩ piece0_1aabaa = true :=
  by decide +kernel

@[expose] def piece0_1aabab : ℕ := eval% splitWord false true piece0_1aaba
theorem eq0_1aabab : splitWord false true piece0_1aaba = piece0_1aabab := by decide +kernel
@[expose] def plan0_1aabab : Plan := (.branch true (.curve 1772) (.branch false (.branch true (.curve 2398) (.curve 2458)) (.curve 2055)))
theorem leaf0_1aabab : check false plan0_1aabab ⟨35769024512,71538049024,40248541184,42488299520⟩ piece0_1aabab = true :=
  by decide +kernel

@[expose] def plan0_1aaba : Plan := .branch false plan0_1aabaa plan0_1aabab
theorem leaf0_1aaba : check false plan0_1aaba ⟨0,71538049024,40248541184,42488299520⟩ piece0_1aaba = true :=
  fork_pass (by decide +kernel) eq0_1aabaa eq0_1aabab leaf0_1aabaa leaf0_1aabab

@[expose] def piece0_1aabb : ℕ := eval% splitWord true true piece0_1aab
theorem eq0_1aabb : splitWord true true piece0_1aab = piece0_1aabb := by decide +kernel
@[expose] def plan0_1aabb : Plan := (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 2491) (.curve 2530)) (.curve 2436)) (.curve 1994)) (.branch false (.curve 1961) (.curve 2045))) (.curve 1406))
theorem leaf0_1aabb : check false plan0_1aabb ⟨0,71538049024,42488299520,44728057856⟩ piece0_1aabb = true :=
  by decide +kernel

@[expose] def plan0_1aab : Plan := .branch true plan0_1aaba plan0_1aabb
theorem leaf0_1aab : check false plan0_1aab ⟨0,71538049024,40248541184,44728057856⟩ piece0_1aab = true :=
  fork_pass (by decide +kernel) eq0_1aaba eq0_1aabb leaf0_1aaba leaf0_1aabb

@[expose] def plan0_1aa : Plan := .branch true plan0_1aaa plan0_1aab
theorem leaf0_1aa : check false plan0_1aa ⟨0,71538049024,35769024512,44728057856⟩ piece0_1aa = true :=
  fork_pass (by decide +kernel) eq0_1aaa eq0_1aab leaf0_1aaa leaf0_1aab

@[expose] def piece0_1ab : ℕ := eval% splitWord true true piece0_1a
theorem eq0_1ab : splitWord true true piece0_1a = piece0_1ab := by decide +kernel
@[expose] def piece0_1aba : ℕ := eval% splitWord true false piece0_1ab
theorem eq0_1aba : splitWord true false piece0_1ab = piece0_1aba := by decide +kernel
@[expose] def plan0_1aba : Plan := (.branch true (.branch false (.curve 1230) (.branch true (.curve 1770) (.curve 1872))) (.branch false (.curve 1288) (.curve 1402)))
theorem leaf0_1aba : check false plan0_1aba ⟨0,71538049024,44728057856,49207574528⟩ piece0_1aba = true :=
  by decide +kernel

@[expose] def piece0_1abb : ℕ := eval% splitWord true true piece0_1ab
theorem eq0_1abb : splitWord true true piece0_1ab = piece0_1abb := by decide +kernel
@[expose] def plan0_1abb : Plan := (.branch true (.branch false (.curve 1234) (.curve 1350)) (.branch false (.curve 1296) (.curve 1411)))
theorem leaf0_1abb : check false plan0_1abb ⟨0,71538049024,49207574528,53687091200⟩ piece0_1abb = true :=
  by decide +kernel

@[expose] def plan0_1ab : Plan := .branch true plan0_1aba plan0_1abb
theorem leaf0_1ab : check false plan0_1ab ⟨0,71538049024,44728057856,53687091200⟩ piece0_1ab = true :=
  fork_pass (by decide +kernel) eq0_1aba eq0_1abb leaf0_1aba leaf0_1abb

@[expose] def plan0_1a : Plan := .branch true plan0_1aa plan0_1ab
theorem leaf0_1a : check false plan0_1a ⟨0,71538049024,35769024512,53687091200⟩ piece0_1a = true :=
  fork_pass (by decide +kernel) eq0_1aa eq0_1ab leaf0_1aa leaf0_1ab

@[expose] def piece0_1b : ℕ := eval% splitWord true true base0_1
theorem eq0_1b : splitWord true true base0_1 = piece0_1b := by decide +kernel
@[expose] def piece0_1ba : ℕ := eval% splitWord true false piece0_1b
theorem eq0_1ba : splitWord true false piece0_1b = piece0_1ba := by decide +kernel
@[expose] def piece0_1baa : ℕ := eval% splitWord true false piece0_1ba
theorem eq0_1baa : splitWord true false piece0_1ba = piece0_1baa := by decide +kernel
@[expose] def piece0_1baaa : ℕ := eval% splitWord true false piece0_1baa
theorem eq0_1baaa : splitWord true false piece0_1baa = piece0_1baaa := by decide +kernel
@[expose] def piece0_1baaaa : ℕ := eval% splitWord false false piece0_1baaa
theorem eq0_1baaaa : splitWord false false piece0_1baaa = piece0_1baaaa := by decide +kernel
@[expose] def plan0_1baaaa : Plan := (.branch true (.branch false (.curve 1916) (.curve 1984)) (.branch false (.branch true (.curve 2389) (.branch false (.curve 2511) (.curve 2555))) (.curve 2034)))
theorem leaf0_1baaaa : check false plan0_1baaaa ⟨0,35769024512,53687091200,55926849536⟩ piece0_1baaaa = true :=
  by decide +kernel

@[expose] def piece0_1baaab : ℕ := eval% splitWord false true piece0_1baaa
theorem eq0_1baaab : splitWord false true piece0_1baaa = piece0_1baaab := by decide +kernel
@[expose] def plan0_1baaab : Plan := (.branch true (.branch false (.curve 1931) (.curve 2009)) (.curve 1871))
theorem leaf0_1baaab : check false plan0_1baaab ⟨35769024512,71538049024,53687091200,55926849536⟩ piece0_1baaab = true :=
  by decide +kernel

@[expose] def plan0_1baaa : Plan := .branch false plan0_1baaaa plan0_1baaab
theorem leaf0_1baaa : check false plan0_1baaa ⟨0,71538049024,53687091200,55926849536⟩ piece0_1baaa = true :=
  fork_pass (by decide +kernel) eq0_1baaaa eq0_1baaab leaf0_1baaaa leaf0_1baaab

@[expose] def piece0_1baab : ℕ := eval% splitWord true true piece0_1baa
theorem eq0_1baab : splitWord true true piece0_1baa = piece0_1baab := by decide +kernel
@[expose] def piece0_1baaba : ℕ := eval% splitWord false false piece0_1baab
theorem eq0_1baaba : splitWord false false piece0_1baab = piece0_1baaba := by decide +kernel
@[expose] def plan0_1baaba : Plan := (.branch true (.branch false (.branch true (.curve 2380) (.curve 2435)) (.curve 1993)) (.branch false (.curve 1960) (.branch true (.curve 2416) (.curve 2473))))
theorem leaf0_1baaba : check false plan0_1baaba ⟨0,35769024512,55926849536,58166607872⟩ piece0_1baaba = true :=
  by decide +kernel

@[expose] def piece0_1baabb : ℕ := eval% splitWord false true piece0_1baab
theorem eq0_1baabb : splitWord false true piece0_1baab = piece0_1baabb := by decide +kernel
@[expose] def plan0_1baabb : Plan := (.branch true (.curve 1793) (.branch false (.curve 1976) (.curve 2064)))
theorem leaf0_1baabb : check false plan0_1baabb ⟨35769024512,71538049024,55926849536,58166607872⟩ piece0_1baabb = true :=
  by decide +kernel

@[expose] def plan0_1baab : Plan := .branch false plan0_1baaba plan0_1baabb
theorem leaf0_1baab : check false plan0_1baab ⟨0,71538049024,55926849536,58166607872⟩ piece0_1baab = true :=
  fork_pass (by decide +kernel) eq0_1baaba eq0_1baabb leaf0_1baaba leaf0_1baabb

@[expose] def plan0_1baa : Plan := .branch true plan0_1baaa plan0_1baab
theorem leaf0_1baa : check false plan0_1baa ⟨0,71538049024,53687091200,58166607872⟩ piece0_1baa = true :=
  fork_pass (by decide +kernel) eq0_1baaa eq0_1baab leaf0_1baaa leaf0_1baab

@[expose] def piece0_1bab : ℕ := eval% splitWord true true piece0_1ba
theorem eq0_1bab : splitWord true true piece0_1ba = piece0_1bab := by decide +kernel
@[expose] def piece0_1baba : ℕ := eval% splitWord true false piece0_1bab
theorem eq0_1baba : splitWord true false piece0_1bab = piece0_1baba := by decide +kernel
@[expose] def piece0_1babaa : ℕ := eval% splitWord false false piece0_1baba
theorem eq0_1babaa : splitWord false false piece0_1baba = piece0_1babaa := by decide +kernel
@[expose] def piece0_1babaaa : ℕ := eval% splitWord true false piece0_1babaa
theorem eq0_1babaaa : splitWord true false piece0_1babaa = piece0_1babaaa := by decide +kernel
@[expose] def plan0_1babaaa : Plan := (.curve 1725)
theorem leaf0_1babaaa : check false plan0_1babaaa ⟨0,35769024512,58166607872,59286487040⟩ piece0_1babaaa = true :=
  by decide +kernel

@[expose] def piece0_1babaab : ℕ := eval% splitWord true true piece0_1babaa
theorem eq0_1babaab : splitWord true true piece0_1babaa = piece0_1babaab := by decide +kernel
@[expose] def plan0_1babaab : Plan := (.branch false (.curve 1953) (.branch true (.branch false (.curve 2505) (.branch true (.curve 2854) (.curve 2877))) (.branch false (.branch true (.curve 2849) (.curve 2875)) (.curve 2566))))
theorem leaf0_1babaab : check false plan0_1babaab ⟨0,35769024512,59286487040,60406366208⟩ piece0_1babaab = true :=
  by decide +kernel

@[expose] def plan0_1babaa : Plan := .branch true plan0_1babaaa plan0_1babaab
theorem leaf0_1babaa : check false plan0_1babaa ⟨0,35769024512,58166607872,60406366208⟩ piece0_1babaa = true :=
  fork_pass (by decide +kernel) eq0_1babaaa eq0_1babaab leaf0_1babaaa leaf0_1babaab

@[expose] def piece0_1babab : ℕ := eval% splitWord false true piece0_1baba
theorem eq0_1babab : splitWord false true piece0_1baba = piece0_1babab := by decide +kernel
@[expose] def plan0_1babab : Plan := (.branch true (.branch false (.branch true (.curve 2385) (.branch false (.curve 2510) (.curve 2553))) (.curve 2011)) (.curve 1873))
theorem leaf0_1babab : check false plan0_1babab ⟨35769024512,71538049024,58166607872,60406366208⟩ piece0_1babab = true :=
  by decide +kernel

@[expose] def plan0_1baba : Plan := .branch false plan0_1babaa plan0_1babab
theorem leaf0_1baba : check false plan0_1baba ⟨0,71538049024,58166607872,60406366208⟩ piece0_1baba = true :=
  fork_pass (by decide +kernel) eq0_1babaa eq0_1babab leaf0_1babaa leaf0_1babab

@[expose] def piece0_1babb : ℕ := eval% splitWord true true piece0_1bab
theorem eq0_1babb : splitWord true true piece0_1bab = piece0_1babb := by decide +kernel
@[expose] def piece0_1babba : ℕ := eval% splitWord false false piece0_1babb
theorem eq0_1babba : splitWord false false piece0_1babb = piece0_1babba := by decide +kernel
@[expose] def plan0_1babba : Plan := (.branch true (.branch false (.branch true (.curve 2381) (.branch false (.curve 2508) (.curve 2552))) (.curve 1995)) (.branch false (.branch true (.curve 2392) (.curve 2455)) (.curve 2046)))
theorem leaf0_1babba : check false plan0_1babba ⟨0,35769024512,60406366208,62646124544⟩ piece0_1babba = true :=
  by decide +kernel

@[expose] def piece0_1babbb : ℕ := eval% splitWord false true piece0_1babb
theorem eq0_1babbb : splitWord false true piece0_1babb = piece0_1babbb := by decide +kernel
@[expose] def plan0_1babbb : Plan := (.curve 1408)
theorem leaf0_1babbb : check false plan0_1babbb ⟨35769024512,71538049024,60406366208,62646124544⟩ piece0_1babbb = true :=
  by decide +kernel

@[expose] def plan0_1babb : Plan := .branch false plan0_1babba plan0_1babbb
theorem leaf0_1babb : check false plan0_1babb ⟨0,71538049024,60406366208,62646124544⟩ piece0_1babb = true :=
  fork_pass (by decide +kernel) eq0_1babba eq0_1babbb leaf0_1babba leaf0_1babbb

@[expose] def plan0_1bab : Plan := .branch true plan0_1baba plan0_1babb
theorem leaf0_1bab : check false plan0_1bab ⟨0,71538049024,58166607872,62646124544⟩ piece0_1bab = true :=
  fork_pass (by decide +kernel) eq0_1baba eq0_1babb leaf0_1baba leaf0_1babb

@[expose] def plan0_1ba : Plan := .branch true plan0_1baa plan0_1bab
theorem leaf0_1ba : check false plan0_1ba ⟨0,71538049024,53687091200,62646124544⟩ piece0_1ba = true :=
  fork_pass (by decide +kernel) eq0_1baa eq0_1bab leaf0_1baa leaf0_1bab

@[expose] def piece0_1bb : ℕ := eval% splitWord true true piece0_1b
theorem eq0_1bb : splitWord true true piece0_1b = piece0_1bb := by decide +kernel
@[expose] def piece0_1bba : ℕ := eval% splitWord true false piece0_1bb
theorem eq0_1bba : splitWord true false piece0_1bb = piece0_1bba := by decide +kernel
@[expose] def piece0_1bbaa : ℕ := eval% splitWord true false piece0_1bba
theorem eq0_1bbaa : splitWord true false piece0_1bba = piece0_1bbaa := by decide +kernel
@[expose] def piece0_1bbaaa : ℕ := eval% splitWord false false piece0_1bbaa
theorem eq0_1bbaaa : splitWord false false piece0_1bbaa = piece0_1bbaaa := by decide +kernel
@[expose] def plan0_1bbaaa : Plan := (.branch true (.branch false (.curve 1917) (.branch true (.branch false (.curve 2502) (.curve 2545)) (.curve 2468))) (.curve 1819))
theorem leaf0_1bbaaa : check false plan0_1bbaaa ⟨0,35769024512,62646124544,64885882880⟩ piece0_1bbaaa = true :=
  by decide +kernel

@[expose] def piece0_1bbaab : ℕ := eval% splitWord false true piece0_1bbaa
theorem eq0_1bbaab : splitWord false true piece0_1bbaa = piece0_1bbaab := by decide +kernel
@[expose] def plan0_1bbaab : Plan := (.branch true (.curve 1771) (.branch false (.branch true (.curve 2397) (.curve 2457)) (.curve 2054)))
theorem leaf0_1bbaab : check false plan0_1bbaab ⟨35769024512,71538049024,62646124544,64885882880⟩ piece0_1bbaab = true :=
  by decide +kernel

@[expose] def plan0_1bbaa : Plan := .branch false plan0_1bbaaa plan0_1bbaab
theorem leaf0_1bbaa : check false plan0_1bbaa ⟨0,71538049024,62646124544,64885882880⟩ piece0_1bbaa = true :=
  fork_pass (by decide +kernel) eq0_1bbaaa eq0_1bbaab leaf0_1bbaaa leaf0_1bbaab

@[expose] def piece0_1bbab : ℕ := eval% splitWord true true piece0_1bba
theorem eq0_1bbab : splitWord true true piece0_1bba = piece0_1bbab := by decide +kernel
@[expose] def plan0_1bbab : Plan := (.branch false (.curve 1291) (.branch false (.curve 1573) (.branch true (.curve 2105) (.curve 2179))))
theorem leaf0_1bbab : check false plan0_1bbab ⟨0,71538049024,64885882880,67125641216⟩ piece0_1bbab = true :=
  by decide +kernel

@[expose] def plan0_1bba : Plan := .branch true plan0_1bbaa plan0_1bbab
theorem leaf0_1bba : check false plan0_1bba ⟨0,71538049024,62646124544,67125641216⟩ piece0_1bba = true :=
  fork_pass (by decide +kernel) eq0_1bbaa eq0_1bbab leaf0_1bbaa leaf0_1bbab

@[expose] def piece0_1bbb : ℕ := eval% splitWord true true piece0_1bb
theorem eq0_1bbb : splitWord true true piece0_1bb = piece0_1bbb := by decide +kernel
@[expose] def plan0_1bbb : Plan := (.branch false (.curve 884) (.branch true (.curve 1481) (.branch false (.branch true (.curve 2103) (.curve 2177)) (.curve 1701))))
theorem leaf0_1bbb : check false plan0_1bbb ⟨0,71538049024,67125641216,71605157888⟩ piece0_1bbb = true :=
  by decide +kernel

@[expose] def plan0_1bb : Plan := .branch true plan0_1bba plan0_1bbb
theorem leaf0_1bb : check false plan0_1bb ⟨0,71538049024,62646124544,71605157888⟩ piece0_1bb = true :=
  fork_pass (by decide +kernel) eq0_1bba eq0_1bbb leaf0_1bba leaf0_1bbb

@[expose] def plan0_1b : Plan := .branch true plan0_1ba plan0_1bb
theorem leaf0_1b : check false plan0_1b ⟨0,71538049024,53687091200,71605157888⟩ piece0_1b = true :=
  fork_pass (by decide +kernel) eq0_1ba eq0_1bb leaf0_1ba leaf0_1bb

@[expose] def plan0_1 : Plan := .branch true plan0_1a plan0_1b
theorem leaf0_1 : check false plan0_1 ⟨0,71538049024,35769024512,71605157888⟩ base0_1 = true :=
  fork_pass (by decide +kernel) eq0_1a eq0_1b leaf0_1a leaf0_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
