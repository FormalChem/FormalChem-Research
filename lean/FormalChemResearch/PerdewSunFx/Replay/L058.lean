module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F033
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F033
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece4_1a : ℕ := eval% splitWord true false base4_1
theorem eq4_1a : splitWord true false base4_1 = piece4_1a := by decide +kernel
@[expose] def piece4_1aa : ℕ := eval% splitWord true false piece4_1a
theorem eq4_1aa : splitWord true false piece4_1a = piece4_1aa := by decide +kernel
@[expose] def piece4_1aaa : ℕ := eval% splitWord true false piece4_1aa
theorem eq4_1aaa : splitWord true false piece4_1aa = piece4_1aaa := by decide +kernel
@[expose] def plan4_1aaa : Plan := (.curve 733)
theorem leaf4_1aaa : check false plan4_1aaa ⟨283065188352,351583338496,35769024512,40248541184⟩ piece4_1aaa = true :=
  by decide +kernel

@[expose] def piece4_1aab : ℕ := eval% splitWord true true piece4_1aa
theorem eq4_1aab : splitWord true true piece4_1aa = piece4_1aab := by decide +kernel
@[expose] def piece4_1aaba : ℕ := eval% splitWord true false piece4_1aab
theorem eq4_1aaba : splitWord true false piece4_1aab = piece4_1aaba := by decide +kernel
@[expose] def piece4_1aabaa : ℕ := eval% splitWord false false piece4_1aaba
theorem eq4_1aabaa : splitWord false false piece4_1aaba = piece4_1aabaa := by decide +kernel
@[expose] def plan4_1aabaa : Plan := (.branch true (.curve 1724) (.curve 1821))
theorem leaf4_1aabaa : check false plan4_1aabaa ⟨283065188352,317324263424,40248541184,42488299520⟩ piece4_1aabaa = true :=
  by decide +kernel

@[expose] def piece4_1aabab : ℕ := eval% splitWord false true piece4_1aaba
theorem eq4_1aabab : splitWord false true piece4_1aaba = piece4_1aabab := by decide +kernel
@[expose] def plan4_1aabab : Plan := (.branch true (.curve 1773) (.branch false (.curve 1968) (.branch true (.curve 2419) (.branch false (.curve 2523) (.branch true (.curve 2858) (.curve 2882))))))
theorem leaf4_1aabab : check false plan4_1aabab ⟨317324263424,351583338496,40248541184,42488299520⟩ piece4_1aabab = true :=
  by decide +kernel

@[expose] def plan4_1aaba : Plan := .branch false plan4_1aabaa plan4_1aabab
theorem leaf4_1aaba : check false plan4_1aaba ⟨283065188352,351583338496,40248541184,42488299520⟩ piece4_1aaba = true :=
  fork_pass (by decide +kernel) eq4_1aabaa eq4_1aabab leaf4_1aabaa leaf4_1aabab

@[expose] def piece4_1aabb : ℕ := eval% splitWord true true piece4_1aab
theorem eq4_1aabb : splitWord true true piece4_1aab = piece4_1aabb := by decide +kernel
@[expose] def plan4_1aabb : Plan := (.branch false (.branch true (.curve 1750) (.curve 1846)) (.branch true (.branch false (.curve 1944) (.curve 2021)) (.curve 1898)))
theorem leaf4_1aabb : check false plan4_1aabb ⟨283065188352,351583338496,42488299520,44728057856⟩ piece4_1aabb = true :=
  by decide +kernel

@[expose] def plan4_1aab : Plan := .branch true plan4_1aaba plan4_1aabb
theorem leaf4_1aab : check false plan4_1aab ⟨283065188352,351583338496,40248541184,44728057856⟩ piece4_1aab = true :=
  fork_pass (by decide +kernel) eq4_1aaba eq4_1aabb leaf4_1aaba leaf4_1aabb

@[expose] def plan4_1aa : Plan := .branch true plan4_1aaa plan4_1aab
theorem leaf4_1aa : check false plan4_1aa ⟨283065188352,351583338496,35769024512,44728057856⟩ piece4_1aa = true :=
  fork_pass (by decide +kernel) eq4_1aaa eq4_1aab leaf4_1aaa leaf4_1aab

@[expose] def piece4_1ab : ℕ := eval% splitWord true true piece4_1a
theorem eq4_1ab : splitWord true true piece4_1a = piece4_1ab := by decide +kernel
@[expose] def plan4_1ab : Plan := (.branch true (.curve 744) (.curve 810))
theorem leaf4_1ab : check false plan4_1ab ⟨283065188352,351583338496,44728057856,53687091200⟩ piece4_1ab = true :=
  by decide +kernel

@[expose] def plan4_1a : Plan := .branch true plan4_1aa plan4_1ab
theorem leaf4_1a : check false plan4_1a ⟨283065188352,351583338496,35769024512,53687091200⟩ piece4_1a = true :=
  fork_pass (by decide +kernel) eq4_1aa eq4_1ab leaf4_1aa leaf4_1ab

@[expose] def piece4_1b : ℕ := eval% splitWord true true base4_1
theorem eq4_1b : splitWord true true base4_1 = piece4_1b := by decide +kernel
@[expose] def piece4_1ba : ℕ := eval% splitWord true false piece4_1b
theorem eq4_1ba : splitWord true false piece4_1b = piece4_1ba := by decide +kernel
@[expose] def piece4_1baa : ℕ := eval% splitWord true false piece4_1ba
theorem eq4_1baa : splitWord true false piece4_1ba = piece4_1baa := by decide +kernel
@[expose] def plan4_1baa : Plan := (.branch false (.branch true (.curve 1427) (.curve 1508)) (.curve 913))
theorem leaf4_1baa : check false plan4_1baa ⟨283065188352,351583338496,53687091200,58166607872⟩ piece4_1baa = true :=
  by decide +kernel

@[expose] def piece4_1bab : ℕ := eval% splitWord true true piece4_1ba
theorem eq4_1bab : splitWord true true piece4_1ba = piece4_1bab := by decide +kernel
@[expose] def piece4_1baba : ℕ := eval% splitWord false false piece4_1bab
theorem eq4_1baba : splitWord false false piece4_1bab = piece4_1baba := by decide +kernel
@[expose] def piece4_1babaa : ℕ := eval% splitWord true false piece4_1baba
theorem eq4_1babaa : splitWord true false piece4_1baba = piece4_1babaa := by decide +kernel
@[expose] def piece4_1babaaa : ℕ := eval% splitWord false false piece4_1babaa
theorem eq4_1babaaa : splitWord false false piece4_1babaa = piece4_1babaaa := by decide +kernel
@[expose] def plan4_1babaaa : Plan := (.branch true (.curve 2074) (.branch false (.curve 2256) (.branch true (.curve 2631) (.curve 2695))))
theorem leaf4_1babaaa : check false plan4_1babaaa ⟨283065188352,300194725888,58166607872,60406366208⟩ piece4_1babaaa = true :=
  by decide +kernel

@[expose] def piece4_1babaab : ℕ := eval% splitWord false true piece4_1babaa
theorem eq4_1babaab : splitWord false true piece4_1babaa = piece4_1babaab := by decide +kernel
@[expose] def plan4_1babaab : Plan := (.branch true (.branch false (.curve 2239) (.branch true (.curve 2624) (.curve 2689))) (.curve 2183))
theorem leaf4_1babaab : check false plan4_1babaab ⟨300194725888,317324263424,58166607872,60406366208⟩ piece4_1babaab = true :=
  by decide +kernel

@[expose] def plan4_1babaa : Plan := .branch false plan4_1babaaa plan4_1babaab
theorem leaf4_1babaa : check false plan4_1babaa ⟨283065188352,317324263424,58166607872,60406366208⟩ piece4_1babaa = true :=
  fork_pass (by decide +kernel) eq4_1babaaa eq4_1babaab leaf4_1babaaa leaf4_1babaab

@[expose] def piece4_1babab : ℕ := eval% splitWord true true piece4_1baba
theorem eq4_1babab : splitWord true true piece4_1baba = piece4_1babab := by decide +kernel
@[expose] def plan4_1babab : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2579) (.curve 2649)) (.curve 2304)) (.curve 2166)) (.curve 1682))
theorem leaf4_1babab : check false plan4_1babab ⟨283065188352,317324263424,60406366208,62646124544⟩ piece4_1babab = true :=
  by decide +kernel

@[expose] def plan4_1baba : Plan := .branch true plan4_1babaa plan4_1babab
theorem leaf4_1baba : check false plan4_1baba ⟨283065188352,317324263424,58166607872,62646124544⟩ piece4_1baba = true :=
  fork_pass (by decide +kernel) eq4_1babaa eq4_1babab leaf4_1babaa leaf4_1babab

@[expose] def piece4_1babb : ℕ := eval% splitWord false true piece4_1bab
theorem eq4_1babb : splitWord false true piece4_1bab = piece4_1babb := by decide +kernel
@[expose] def plan4_1babb : Plan := (.curve 948)
theorem leaf4_1babb : check false plan4_1babb ⟨317324263424,351583338496,58166607872,62646124544⟩ piece4_1babb = true :=
  by decide +kernel

@[expose] def plan4_1bab : Plan := .branch false plan4_1baba plan4_1babb
theorem leaf4_1bab : check false plan4_1bab ⟨283065188352,351583338496,58166607872,62646124544⟩ piece4_1bab = true :=
  fork_pass (by decide +kernel) eq4_1baba eq4_1babb leaf4_1baba leaf4_1babb

@[expose] def plan4_1ba : Plan := .branch true plan4_1baa plan4_1bab
theorem leaf4_1ba : check false plan4_1ba ⟨283065188352,351583338496,53687091200,62646124544⟩ piece4_1ba = true :=
  fork_pass (by decide +kernel) eq4_1baa eq4_1bab leaf4_1baa leaf4_1bab

@[expose] def piece4_1bb : ℕ := eval% splitWord true true piece4_1b
theorem eq4_1bb : splitWord true true piece4_1b = piece4_1bb := by decide +kernel
@[expose] def plan4_1bb : Plan := (.curve 599)
theorem leaf4_1bb : check false plan4_1bb ⟨283065188352,351583338496,62646124544,71605157888⟩ piece4_1bb = true :=
  by decide +kernel

@[expose] def plan4_1b : Plan := .branch true plan4_1ba plan4_1bb
theorem leaf4_1b : check false plan4_1b ⟨283065188352,351583338496,53687091200,71605157888⟩ piece4_1b = true :=
  fork_pass (by decide +kernel) eq4_1ba eq4_1bb leaf4_1ba leaf4_1bb

@[expose] def plan4_1 : Plan := .branch true plan4_1a plan4_1b
theorem leaf4_1 : check false plan4_1 ⟨283065188352,351583338496,35769024512,71605157888⟩ base4_1 = true :=
  fork_pass (by decide +kernel) eq4_1a eq4_1b leaf4_1a leaf4_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
