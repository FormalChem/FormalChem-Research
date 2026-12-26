module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F009
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F009
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece1_3a : ℕ := eval% splitWord true false base1_3
theorem eq1_3a : splitWord true false base1_3 = piece1_3a := by decide +kernel
@[expose] def piece1_3aa : ℕ := eval% splitWord true false piece1_3a
theorem eq1_3aa : splitWord true false piece1_3a = piece1_3aa := by decide +kernel
@[expose] def piece1_3aaa : ℕ := eval% splitWord true false piece1_3aa
theorem eq1_3aaa : splitWord true false piece1_3aa = piece1_3aaa := by decide +kernel
@[expose] def piece1_3aaaa : ℕ := eval% splitWord false false piece1_3aaa
theorem eq1_3aaaa : splitWord false false piece1_3aaa = piece1_3aaaa := by decide +kernel
@[expose] def piece1_3aaaaa : ℕ := eval% splitWord true false piece1_3aaaa
theorem eq1_3aaaaa : splitWord true false piece1_3aaaa = piece1_3aaaaa := by decide +kernel
@[expose] def piece1_3aaaaaa : ℕ := eval% splitWord false false piece1_3aaaaa
theorem eq1_3aaaaaa : splitWord false false piece1_3aaaaa = piece1_3aaaaaa := by decide +kernel
@[expose] def plan1_3aaaaaa : Plan := (.curve 1574)
theorem leaf1_3aaaaaa : check false plan1_3aaaaaa ⟨71538049024,89338675200,107575508992,109840433152⟩ piece1_3aaaaaa = true :=
  by decide +kernel

@[expose] def piece1_3aaaaab : ℕ := eval% splitWord false true piece1_3aaaaa
theorem eq1_3aaaaab : splitWord false true piece1_3aaaaa = piece1_3aaaaab := by decide +kernel
@[expose] def plan1_3aaaaab : Plan := (.branch true (.curve 2106) (.branch false (.curve 2267) (.branch true (.curve 2633) (.branch false (.curve 2762) (.branch true (.curve 2985) (.branch false (.curve 3131) (.curve 3194)))))))
theorem leaf1_3aaaaab : check false plan1_3aaaaab ⟨89338675200,107139301376,107575508992,109840433152⟩ piece1_3aaaaab = true :=
  by decide +kernel

@[expose] def plan1_3aaaaa : Plan := .branch false plan1_3aaaaaa plan1_3aaaaab
theorem leaf1_3aaaaa : check false plan1_3aaaaa ⟨71538049024,107139301376,107575508992,109840433152⟩ piece1_3aaaaa = true :=
  fork_pass (by decide +kernel) eq1_3aaaaaa eq1_3aaaaab leaf1_3aaaaaa leaf1_3aaaaab

@[expose] def piece1_3aaaab : ℕ := eval% splitWord true true piece1_3aaaa
theorem eq1_3aaaab : splitWord true true piece1_3aaaa = piece1_3aaaab := by decide +kernel
@[expose] def piece1_3aaaaba : ℕ := eval% splitWord false false piece1_3aaaab
theorem eq1_3aaaaba : splitWord false false piece1_3aaaab = piece1_3aaaaba := by decide +kernel
@[expose] def plan1_3aaaaba : Plan := (.branch true (.curve 2084) (.branch false (.curve 2259) (.curve 2344)))
theorem leaf1_3aaaaba : check false plan1_3aaaaba ⟨71538049024,89338675200,109840433152,112105357312⟩ piece1_3aaaaba = true :=
  by decide +kernel

@[expose] def piece1_3aaaabb : ℕ := eval% splitWord false true piece1_3aaaab
theorem eq1_3aaaabb : splitWord false true piece1_3aaaab = piece1_3aaaabb := by decide +kernel
@[expose] def piece1_3aaaabba : ℕ := eval% splitWord true false piece1_3aaaabb
theorem eq1_3aaaabba : splitWord true false piece1_3aaaabb = piece1_3aaaabba := by decide +kernel
@[expose] def piece1_3aaaabbaa : ℕ := eval% splitWord false false piece1_3aaaabba
theorem eq1_3aaaabbaa : splitWord false false piece1_3aaaabba = piece1_3aaaabbaa := by decide +kernel
@[expose] def plan1_3aaaabbaa : Plan := (.curve 2246)
theorem leaf1_3aaaabbaa : check false plan1_3aaaabbaa ⟨89338675200,98238988288,109840433152,110972895232⟩ piece1_3aaaabbaa = true :=
  by decide +kernel

@[expose] def piece1_3aaaabbab : ℕ := eval% splitWord false true piece1_3aaaabba
theorem eq1_3aaaabbab : splitWord false true piece1_3aaaabba = piece1_3aaaabbab := by decide +kernel
@[expose] def plan1_3aaaabbab : Plan := (.branch true (.branch false (.branch true (.curve 2928) (.curve 3004)) (.branch true (.curve 2968) (.curve 3045))) (.branch false (.branch true (.curve 2952) (.curve 3027)) (.curve 2823)))
theorem leaf1_3aaaabbab : check false plan1_3aaaabbab ⟨98238988288,107139301376,109840433152,110972895232⟩ piece1_3aaaabbab = true :=
  by decide +kernel

@[expose] def plan1_3aaaabba : Plan := .branch false plan1_3aaaabbaa plan1_3aaaabbab
theorem leaf1_3aaaabba : check false plan1_3aaaabba ⟨89338675200,107139301376,109840433152,110972895232⟩ piece1_3aaaabba = true :=
  fork_pass (by decide +kernel) eq1_3aaaabbaa eq1_3aaaabbab leaf1_3aaaabbaa leaf1_3aaaabbab

@[expose] def piece1_3aaaabbb : ℕ := eval% splitWord true true piece1_3aaaabb
theorem eq1_3aaaabbb : splitWord true true piece1_3aaaabb = piece1_3aaaabbb := by decide +kernel
@[expose] def plan1_3aaaabbb : Plan := (.branch false (.curve 2275) (.curve 2367))
theorem leaf1_3aaaabbb : check false plan1_3aaaabbb ⟨89338675200,107139301376,110972895232,112105357312⟩ piece1_3aaaabbb = true :=
  by decide +kernel

@[expose] def plan1_3aaaabb : Plan := .branch true plan1_3aaaabba plan1_3aaaabbb
theorem leaf1_3aaaabb : check false plan1_3aaaabb ⟨89338675200,107139301376,109840433152,112105357312⟩ piece1_3aaaabb = true :=
  fork_pass (by decide +kernel) eq1_3aaaabba eq1_3aaaabbb leaf1_3aaaabba leaf1_3aaaabbb

@[expose] def plan1_3aaaab : Plan := .branch false plan1_3aaaaba plan1_3aaaabb
theorem leaf1_3aaaab : check false plan1_3aaaab ⟨71538049024,107139301376,109840433152,112105357312⟩ piece1_3aaaab = true :=
  fork_pass (by decide +kernel) eq1_3aaaaba eq1_3aaaabb leaf1_3aaaaba leaf1_3aaaabb

@[expose] def plan1_3aaaa : Plan := .branch true plan1_3aaaaa plan1_3aaaab
theorem leaf1_3aaaa : check false plan1_3aaaa ⟨71538049024,107139301376,107575508992,112105357312⟩ piece1_3aaaa = true :=
  fork_pass (by decide +kernel) eq1_3aaaaa eq1_3aaaab leaf1_3aaaaa leaf1_3aaaab

@[expose] def piece1_3aaab : ℕ := eval% splitWord false true piece1_3aaa
theorem eq1_3aaab : splitWord false true piece1_3aaa = piece1_3aaab := by decide +kernel
@[expose] def piece1_3aaaba : ℕ := eval% splitWord true false piece1_3aaab
theorem eq1_3aaaba : splitWord true false piece1_3aaab = piece1_3aaaba := by decide +kernel
@[expose] def piece1_3aaabaa : ℕ := eval% splitWord false false piece1_3aaaba
theorem eq1_3aaabaa : splitWord false false piece1_3aaaba = piece1_3aaabaa := by decide +kernel
@[expose] def piece1_3aaabaaa : ℕ := eval% splitWord true false piece1_3aaabaa
theorem eq1_3aaabaaa : splitWord true false piece1_3aaabaa = piece1_3aaabaaa := by decide +kernel
@[expose] def plan1_3aaabaaa : Plan := (.branch false (.branch true (.curve 2576) (.branch false (.curve 2742) (.curve 2803))) (.curve 2296))
theorem leaf1_3aaabaaa : check false plan1_3aaabaaa ⟨107139301376,124939927552,107575508992,108707971072⟩ piece1_3aaabaaa = true :=
  by decide +kernel

@[expose] def piece1_3aaabaab : ℕ := eval% splitWord true true piece1_3aaabaa
theorem eq1_3aaabaab : splitWord true true piece1_3aaabaa = piece1_3aaabaab := by decide +kernel
@[expose] def piece1_3aaabaaba : ℕ := eval% splitWord false false piece1_3aaabaab
theorem eq1_3aaabaaba : splitWord false false piece1_3aaabaab = piece1_3aaabaaba := by decide +kernel
@[expose] def plan1_3aaabaaba : Plan := (.branch true (.branch false (.branch true (.curve 2925) (.curve 2999)) (.curve 2778)) (.branch false (.branch true (.branch false (.curve 3089) (.curve 3145)) (.curve 3019)) (.curve 2810)))
theorem leaf1_3aaabaaba : check false plan1_3aaabaaba ⟨107139301376,116039614464,108707971072,109840433152⟩ piece1_3aaabaaba = true :=
  by decide +kernel

@[expose] def piece1_3aaabaabb : ℕ := eval% splitWord false true piece1_3aaabaab
theorem eq1_3aaabaabb : splitWord false true piece1_3aaabaab = piece1_3aaabaabb := by decide +kernel
@[expose] def plan1_3aaabaabb : Plan := (.curve 2342)
theorem leaf1_3aaabaabb : check false plan1_3aaabaabb ⟨116039614464,124939927552,108707971072,109840433152⟩ piece1_3aaabaabb = true :=
  by decide +kernel

@[expose] def plan1_3aaabaab : Plan := .branch false plan1_3aaabaaba plan1_3aaabaabb
theorem leaf1_3aaabaab : check false plan1_3aaabaab ⟨107139301376,124939927552,108707971072,109840433152⟩ piece1_3aaabaab = true :=
  fork_pass (by decide +kernel) eq1_3aaabaaba eq1_3aaabaabb leaf1_3aaabaaba leaf1_3aaabaabb

@[expose] def plan1_3aaabaa : Plan := .branch true plan1_3aaabaaa plan1_3aaabaab
theorem leaf1_3aaabaa : check false plan1_3aaabaa ⟨107139301376,124939927552,107575508992,109840433152⟩ piece1_3aaabaa = true :=
  fork_pass (by decide +kernel) eq1_3aaabaaa eq1_3aaabaab leaf1_3aaabaaa leaf1_3aaabaab

@[expose] def piece1_3aaabab : ℕ := eval% splitWord false true piece1_3aaaba
theorem eq1_3aaabab : splitWord false true piece1_3aaaba = piece1_3aaabab := by decide +kernel
@[expose] def plan1_3aaabab : Plan := (.curve 1659)
theorem leaf1_3aaabab : check false plan1_3aaabab ⟨124939927552,142740553728,107575508992,109840433152⟩ piece1_3aaabab = true :=
  by decide +kernel

@[expose] def plan1_3aaaba : Plan := .branch false plan1_3aaabaa plan1_3aaabab
theorem leaf1_3aaaba : check false plan1_3aaaba ⟨107139301376,142740553728,107575508992,109840433152⟩ piece1_3aaaba = true :=
  fork_pass (by decide +kernel) eq1_3aaabaa eq1_3aaabab leaf1_3aaabaa leaf1_3aaabab

@[expose] def piece1_3aaabb : ℕ := eval% splitWord true true piece1_3aaab
theorem eq1_3aaabb : splitWord true true piece1_3aaab = piece1_3aaabb := by decide +kernel
@[expose] def plan1_3aaabb : Plan := (.curve 1535)
theorem leaf1_3aaabb : check false plan1_3aaabb ⟨107139301376,142740553728,109840433152,112105357312⟩ piece1_3aaabb = true :=
  by decide +kernel

@[expose] def plan1_3aaab : Plan := .branch true plan1_3aaaba plan1_3aaabb
theorem leaf1_3aaab : check false plan1_3aaab ⟨107139301376,142740553728,107575508992,112105357312⟩ piece1_3aaab = true :=
  fork_pass (by decide +kernel) eq1_3aaaba eq1_3aaabb leaf1_3aaaba leaf1_3aaabb

@[expose] def plan1_3aaa : Plan := .branch false plan1_3aaaa plan1_3aaab
theorem leaf1_3aaa : check false plan1_3aaa ⟨71538049024,142740553728,107575508992,112105357312⟩ piece1_3aaa = true :=
  fork_pass (by decide +kernel) eq1_3aaaa eq1_3aaab leaf1_3aaaa leaf1_3aaab

@[expose] def piece1_3aab : ℕ := eval% splitWord true true piece1_3aa
theorem eq1_3aab : splitWord true true piece1_3aa = piece1_3aab := by decide +kernel
@[expose] def piece1_3aaba : ℕ := eval% splitWord false false piece1_3aab
theorem eq1_3aaba : splitWord false false piece1_3aab = piece1_3aaba := by decide +kernel
@[expose] def piece1_3aabaa : ℕ := eval% splitWord true false piece1_3aaba
theorem eq1_3aabaa : splitWord true false piece1_3aaba = piece1_3aabaa := by decide +kernel
@[expose] def plan1_3aabaa : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2573) (.curve 2646)) (.curve 2291)) (.branch false (.branch true (.curve 2592) (.curve 2668)) (.curve 2339))) (.curve 1650))
theorem leaf1_3aabaa : check false plan1_3aabaa ⟨71538049024,107139301376,112105357312,114370281472⟩ piece1_3aabaa = true :=
  by decide +kernel

@[expose] def piece1_3aabab : ℕ := eval% splitWord true true piece1_3aaba
theorem eq1_3aabab : splitWord true true piece1_3aaba = piece1_3aabab := by decide +kernel
@[expose] def plan1_3aabab : Plan := (.curve 1523)
theorem leaf1_3aabab : check false plan1_3aabab ⟨71538049024,107139301376,114370281472,116635205632⟩ piece1_3aabab = true :=
  by decide +kernel

@[expose] def plan1_3aaba : Plan := .branch true plan1_3aabaa plan1_3aabab
theorem leaf1_3aaba : check false plan1_3aaba ⟨71538049024,107139301376,112105357312,116635205632⟩ piece1_3aaba = true :=
  fork_pass (by decide +kernel) eq1_3aabaa eq1_3aabab leaf1_3aabaa leaf1_3aabab

@[expose] def piece1_3aabb : ℕ := eval% splitWord false true piece1_3aab
theorem eq1_3aabb : splitWord false true piece1_3aab = piece1_3aabb := by decide +kernel
@[expose] def plan1_3aabb : Plan := (.curve 946)
theorem leaf1_3aabb : check false plan1_3aabb ⟨107139301376,142740553728,112105357312,116635205632⟩ piece1_3aabb = true :=
  by decide +kernel

@[expose] def plan1_3aab : Plan := .branch false plan1_3aaba plan1_3aabb
theorem leaf1_3aab : check false plan1_3aab ⟨71538049024,142740553728,112105357312,116635205632⟩ piece1_3aab = true :=
  fork_pass (by decide +kernel) eq1_3aaba eq1_3aabb leaf1_3aaba leaf1_3aabb

@[expose] def plan1_3aa : Plan := .branch true plan1_3aaa plan1_3aab
theorem leaf1_3aa : check false plan1_3aa ⟨71538049024,142740553728,107575508992,116635205632⟩ piece1_3aa = true :=
  fork_pass (by decide +kernel) eq1_3aaa eq1_3aab leaf1_3aaa leaf1_3aab

@[expose] def piece1_3ab : ℕ := eval% splitWord true true piece1_3a
theorem eq1_3ab : splitWord true true piece1_3a = piece1_3ab := by decide +kernel
@[expose] def plan1_3ab : Plan := (.branch true (.branch false (.curve 849) (.curve 922)) (.branch false (.curve 878) (.curve 950)))
theorem leaf1_3ab : check false plan1_3ab ⟨71538049024,142740553728,116635205632,125694902272⟩ piece1_3ab = true :=
  by decide +kernel

@[expose] def plan1_3a : Plan := .branch true plan1_3aa plan1_3ab
theorem leaf1_3a : check false plan1_3a ⟨71538049024,142740553728,107575508992,125694902272⟩ piece1_3a = true :=
  fork_pass (by decide +kernel) eq1_3aa eq1_3ab leaf1_3aa leaf1_3ab

@[expose] def piece1_3b : ℕ := eval% splitWord true true base1_3
theorem eq1_3b : splitWord true true base1_3 = piece1_3b := by decide +kernel
@[expose] def piece1_3ba : ℕ := eval% splitWord true false piece1_3b
theorem eq1_3ba : splitWord true false piece1_3b = piece1_3ba := by decide +kernel
@[expose] def piece1_3baa : ℕ := eval% splitWord false false piece1_3ba
theorem eq1_3baa : splitWord false false piece1_3ba = piece1_3baa := by decide +kernel
@[expose] def piece1_3baaa : ℕ := eval% splitWord true false piece1_3baa
theorem eq1_3baaa : splitWord true false piece1_3baa = piece1_3baaa := by decide +kernel
@[expose] def plan1_3baaa : Plan := (.branch true (.curve 1488) (.branch false (.branch true (.curve 2104) (.branch false (.branch true (.curve 2603) (.branch false (.curve 2752) (.curve 2813))) (.curve 2356))) (.curve 1704)))
theorem leaf1_3baaa : check false plan1_3baaa ⟨71538049024,107139301376,125694902272,130224750592⟩ piece1_3baaa = true :=
  by decide +kernel

@[expose] def piece1_3baab : ℕ := eval% splitWord true true piece1_3baa
theorem eq1_3baab : splitWord true true piece1_3baa = piece1_3baab := by decide +kernel
@[expose] def piece1_3baaba : ℕ := eval% splitWord false false piece1_3baab
theorem eq1_3baaba : splitWord false false piece1_3baab = piece1_3baaba := by decide +kernel
@[expose] def piece1_3baabaa : ℕ := eval% splitWord true false piece1_3baaba
theorem eq1_3baabaa : splitWord true false piece1_3baaba = piece1_3baabaa := by decide +kernel
@[expose] def piece1_3baabaaa : ℕ := eval% splitWord false false piece1_3baabaa
theorem eq1_3baabaaa : splitWord false false piece1_3baabaa = piece1_3baabaaa := by decide +kernel
@[expose] def plan1_3baabaaa : Plan := (.branch true (.curve 2378) (.curve 2432))
theorem leaf1_3baabaaa : check false plan1_3baabaaa ⟨71538049024,80438362112,130224750592,132489674752⟩ piece1_3baabaaa = true :=
  by decide +kernel

@[expose] def piece1_3baabaab : ℕ := eval% splitWord false true piece1_3baabaa
theorem eq1_3baabaab : splitWord false true piece1_3baabaa = piece1_3baabaab := by decide +kernel
@[expose] def piece1_3baabaaba : ℕ := eval% splitWord true false piece1_3baabaab
theorem eq1_3baabaaba : splitWord true false piece1_3baabaab = piece1_3baabaaba := by decide +kernel
@[expose] def plan1_3baabaaba : Plan := (.branch false (.branch true (.curve 2842) (.curve 2866)) (.branch true (.curve 2853) (.branch false (.curve 2903) (.branch true (.curve 3197) (.branch false (.curve 3208) (.curve 3209))))))
theorem leaf1_3baabaaba : check false plan1_3baabaaba ⟨80438362112,89338675200,130224750592,131357212672⟩ piece1_3baabaaba = true :=
  by decide +kernel

@[expose] def piece1_3baabaabb : ℕ := eval% splitWord true true piece1_3baabaab
theorem eq1_3baabaabb : splitWord true true piece1_3baabaab = piece1_3baabaabb := by decide +kernel
@[expose] def plan1_3baabaabb : Plan := (.branch false (.curve 2518) (.branch true (.branch false (.curve 2897) (.curve 2911)) (.curve 2881)))
theorem leaf1_3baabaabb : check false plan1_3baabaabb ⟨80438362112,89338675200,131357212672,132489674752⟩ piece1_3baabaabb = true :=
  by decide +kernel

@[expose] def plan1_3baabaab : Plan := .branch true plan1_3baabaaba plan1_3baabaabb
theorem leaf1_3baabaab : check false plan1_3baabaab ⟨80438362112,89338675200,130224750592,132489674752⟩ piece1_3baabaab = true :=
  fork_pass (by decide +kernel) eq1_3baabaaba eq1_3baabaabb leaf1_3baabaaba leaf1_3baabaabb

@[expose] def plan1_3baabaa : Plan := .branch false plan1_3baabaaa plan1_3baabaab
theorem leaf1_3baabaa : check false plan1_3baabaa ⟨71538049024,89338675200,130224750592,132489674752⟩ piece1_3baabaa = true :=
  fork_pass (by decide +kernel) eq1_3baabaaa eq1_3baabaab leaf1_3baabaaa leaf1_3baabaab

@[expose] def piece1_3baabab : ℕ := eval% splitWord true true piece1_3baaba
theorem eq1_3baabab : splitWord true true piece1_3baaba = piece1_3baabab := by decide +kernel
@[expose] def plan1_3baabab : Plan := (.curve 1825)
theorem leaf1_3baabab : check false plan1_3baabab ⟨71538049024,89338675200,132489674752,134754598912⟩ piece1_3baabab = true :=
  by decide +kernel

@[expose] def plan1_3baaba : Plan := .branch true plan1_3baabaa plan1_3baabab
theorem leaf1_3baaba : check false plan1_3baaba ⟨71538049024,89338675200,130224750592,134754598912⟩ piece1_3baaba = true :=
  fork_pass (by decide +kernel) eq1_3baabaa eq1_3baabab leaf1_3baabaa leaf1_3baabab

@[expose] def piece1_3baabb : ℕ := eval% splitWord false true piece1_3baab
theorem eq1_3baabb : splitWord false true piece1_3baab = piece1_3baabb := by decide +kernel
@[expose] def piece1_3baabba : ℕ := eval% splitWord true false piece1_3baabb
theorem eq1_3baabba : splitWord true false piece1_3baabb = piece1_3baabba := by decide +kernel
@[expose] def piece1_3baabbaa : ℕ := eval% splitWord false false piece1_3baabba
theorem eq1_3baabbaa : splitWord false false piece1_3baabba = piece1_3baabbaa := by decide +kernel
@[expose] def piece1_3baabbaaa : ℕ := eval% splitWord true false piece1_3baabbaa
theorem eq1_3baabbaaa : splitWord true false piece1_3baabbaa = piece1_3baabbaaa := by decide +kernel
@[expose] def plan1_3baabbaaa : Plan := (.branch false (.branch true (.curve 2837) (.branch false (.curve 2899) (.curve 2913))) (.curve 2533))
theorem leaf1_3baabbaaa : check false plan1_3baabbaaa ⟨89338675200,98238988288,130224750592,131357212672⟩ piece1_3baabbaaa = true :=
  by decide +kernel

@[expose] def piece1_3baabbaab : ℕ := eval% splitWord true true piece1_3baabbaa
theorem eq1_3baabbaab : splitWord true true piece1_3baabbaa = piece1_3baabbaab := by decide +kernel
@[expose] def plan1_3baabbaab : Plan := (.branch false (.branch true (.branch false (.curve 2894) (.branch true (.curve 3195) (.curve 3198))) (.curve 2869)) (.branch true (.curve 2855) (.branch false (.curve 2904) (.curve 2916))))
theorem leaf1_3baabbaab : check false plan1_3baabbaab ⟨89338675200,98238988288,131357212672,132489674752⟩ piece1_3baabbaab = true :=
  by decide +kernel

@[expose] def plan1_3baabbaa : Plan := .branch true plan1_3baabbaaa plan1_3baabbaab
theorem leaf1_3baabbaa : check false plan1_3baabbaa ⟨89338675200,98238988288,130224750592,132489674752⟩ piece1_3baabbaa = true :=
  fork_pass (by decide +kernel) eq1_3baabbaaa eq1_3baabbaab leaf1_3baabbaaa leaf1_3baabbaab

@[expose] def piece1_3baabbab : ℕ := eval% splitWord false true piece1_3baabba
theorem eq1_3baabbab : splitWord false true piece1_3baabba = piece1_3baabbab := by decide +kernel
@[expose] def plan1_3baabbab : Plan := (.branch true (.curve 2411) (.curve 2470))
theorem leaf1_3baabbab : check false plan1_3baabbab ⟨98238988288,107139301376,130224750592,132489674752⟩ piece1_3baabbab = true :=
  by decide +kernel

@[expose] def plan1_3baabba : Plan := .branch false plan1_3baabbaa plan1_3baabbab
theorem leaf1_3baabba : check false plan1_3baabba ⟨89338675200,107139301376,130224750592,132489674752⟩ piece1_3baabba = true :=
  fork_pass (by decide +kernel) eq1_3baabbaa eq1_3baabbab leaf1_3baabbaa leaf1_3baabbab

@[expose] def piece1_3baabbb : ℕ := eval% splitWord true true piece1_3baabb
theorem eq1_3baabbb : splitWord true true piece1_3baabb = piece1_3baabbb := by decide +kernel
@[expose] def plan1_3baabbb : Plan := (.branch false (.curve 1971) (.branch true (.curve 2420) (.curve 2478)))
theorem leaf1_3baabbb : check false plan1_3baabbb ⟨89338675200,107139301376,132489674752,134754598912⟩ piece1_3baabbb = true :=
  by decide +kernel

@[expose] def plan1_3baabb : Plan := .branch true plan1_3baabba plan1_3baabbb
theorem leaf1_3baabb : check false plan1_3baabb ⟨89338675200,107139301376,130224750592,134754598912⟩ piece1_3baabb = true :=
  fork_pass (by decide +kernel) eq1_3baabba eq1_3baabbb leaf1_3baabba leaf1_3baabbb

@[expose] def plan1_3baab : Plan := .branch false plan1_3baaba plan1_3baabb
theorem leaf1_3baab : check false plan1_3baab ⟨71538049024,107139301376,130224750592,134754598912⟩ piece1_3baab = true :=
  fork_pass (by decide +kernel) eq1_3baaba eq1_3baabb leaf1_3baaba leaf1_3baabb

@[expose] def plan1_3baa : Plan := .branch true plan1_3baaa plan1_3baab
theorem leaf1_3baa : check false plan1_3baa ⟨71538049024,107139301376,125694902272,134754598912⟩ piece1_3baa = true :=
  fork_pass (by decide +kernel) eq1_3baaa eq1_3baab leaf1_3baaa leaf1_3baab

@[expose] def piece1_3bab : ℕ := eval% splitWord false true piece1_3ba
theorem eq1_3bab : splitWord false true piece1_3ba = piece1_3bab := by decide +kernel
@[expose] def plan1_3bab : Plan := (.branch true (.curve 1014) (.branch false (.curve 1265) (.curve 1378)))
theorem leaf1_3bab : check false plan1_3bab ⟨107139301376,142740553728,125694902272,134754598912⟩ piece1_3bab = true :=
  by decide +kernel

@[expose] def plan1_3ba : Plan := .branch false plan1_3baa plan1_3bab
theorem leaf1_3ba : check false plan1_3ba ⟨71538049024,142740553728,125694902272,134754598912⟩ piece1_3ba = true :=
  fork_pass (by decide +kernel) eq1_3baa eq1_3bab leaf1_3baa leaf1_3bab

@[expose] def piece1_3bb : ℕ := eval% splitWord true true piece1_3b
theorem eq1_3bb : splitWord true true piece1_3b = piece1_3bb := by decide +kernel
@[expose] def piece1_3bba : ℕ := eval% splitWord false false piece1_3bb
theorem eq1_3bba : splitWord false false piece1_3bb = piece1_3bba := by decide +kernel
@[expose] def plan1_3bba : Plan := (.branch true (.curve 992) (.branch false (.curve 1252) (.branch true (.curve 1783) (.branch false (.curve 1974) (.branch true (.curve 2422) (.branch false (.curve 2525) (.curve 2569)))))))
theorem leaf1_3bba : check false plan1_3bba ⟨71538049024,107139301376,134754598912,143814295552⟩ piece1_3bba = true :=
  by decide +kernel

@[expose] def piece1_3bbb : ℕ := eval% splitWord false true piece1_3bb
theorem eq1_3bbb : splitWord false true piece1_3bb = piece1_3bbb := by decide +kernel
@[expose] def piece1_3bbba : ℕ := eval% splitWord true false piece1_3bbb
theorem eq1_3bbba : splitWord true false piece1_3bbb = piece1_3bbba := by decide +kernel
@[expose] def piece1_3bbbaa : ℕ := eval% splitWord false false piece1_3bbba
theorem eq1_3bbbaa : splitWord false false piece1_3bbba = piece1_3bbbaa := by decide +kernel
@[expose] def plan1_3bbbaa : Plan := (.branch true (.branch false (.curve 1914) (.branch true (.branch false (.curve 2501) (.curve 2544)) (.curve 2467))) (.curve 1817))
theorem leaf1_3bbbaa : check false plan1_3bbbaa ⟨107139301376,124939927552,134754598912,139284447232⟩ piece1_3bbbaa = true :=
  by decide +kernel

@[expose] def piece1_3bbbab : ℕ := eval% splitWord false true piece1_3bbba
theorem eq1_3bbbab : splitWord false true piece1_3bbba = piece1_3bbbab := by decide +kernel
@[expose] def piece1_3bbbaba : ℕ := eval% splitWord true false piece1_3bbbab
theorem eq1_3bbbaba : splitWord true false piece1_3bbbab = piece1_3bbbaba := by decide +kernel
@[expose] def piece1_3bbbabaa : ℕ := eval% splitWord false false piece1_3bbbaba
theorem eq1_3bbbabaa : splitWord false false piece1_3bbbaba = piece1_3bbbabaa := by decide +kernel
@[expose] def piece1_3bbbabaaa : ℕ := eval% splitWord true false piece1_3bbbabaa
theorem eq1_3bbbabaaa : splitWord true false piece1_3bbbabaa = piece1_3bbbabaaa := by decide +kernel
@[expose] def plan1_3bbbabaaa : Plan := (.branch false (.branch true (.curve 2836) (.branch false (.curve 2898) (.curve 2912))) (.curve 2531))
theorem leaf1_3bbbabaaa : check false plan1_3bbbabaaa ⟨124939927552,133840240640,134754598912,135887060992⟩ piece1_3bbbabaaa = true :=
  by decide +kernel

@[expose] def piece1_3bbbabaab : ℕ := eval% splitWord true true piece1_3bbbabaa
theorem eq1_3bbbabaab : splitWord true true piece1_3bbbabaa = piece1_3bbbabaab := by decide +kernel
@[expose] def plan1_3bbbabaab : Plan := (.branch false (.curve 2509) (.branch true (.branch false (.curve 2895) (.curve 2909)) (.curve 2878)))
theorem leaf1_3bbbabaab : check false plan1_3bbbabaab ⟨124939927552,133840240640,135887060992,137019523072⟩ piece1_3bbbabaab = true :=
  by decide +kernel

@[expose] def plan1_3bbbabaa : Plan := .branch true plan1_3bbbabaaa plan1_3bbbabaab
theorem leaf1_3bbbabaa : check false plan1_3bbbabaa ⟨124939927552,133840240640,134754598912,137019523072⟩ piece1_3bbbabaa = true :=
  fork_pass (by decide +kernel) eq1_3bbbabaaa eq1_3bbbabaab leaf1_3bbbabaaa leaf1_3bbbabaab

@[expose] def piece1_3bbbabab : ℕ := eval% splitWord false true piece1_3bbbaba
theorem eq1_3bbbabab : splitWord false true piece1_3bbbaba = piece1_3bbbabab := by decide +kernel
@[expose] def plan1_3bbbabab : Plan := (.branch true (.curve 2409) (.branch false (.branch true (.curve 2847) (.curve 2873)) (.curve 2562)))
theorem leaf1_3bbbabab : check false plan1_3bbbabab ⟨133840240640,142740553728,134754598912,137019523072⟩ piece1_3bbbabab = true :=
  by decide +kernel

@[expose] def plan1_3bbbaba : Plan := .branch false plan1_3bbbabaa plan1_3bbbabab
theorem leaf1_3bbbaba : check false plan1_3bbbaba ⟨124939927552,142740553728,134754598912,137019523072⟩ piece1_3bbbaba = true :=
  fork_pass (by decide +kernel) eq1_3bbbabaa eq1_3bbbabab leaf1_3bbbabaa leaf1_3bbbabab

@[expose] def piece1_3bbbabb : ℕ := eval% splitWord true true piece1_3bbbab
theorem eq1_3bbbabb : splitWord true true piece1_3bbbab = piece1_3bbbabb := by decide +kernel
@[expose] def plan1_3bbbabb : Plan := (.branch false (.branch true (.curve 2396) (.curve 2456)) (.branch true (.curve 2418) (.curve 2476)))
theorem leaf1_3bbbabb : check false plan1_3bbbabb ⟨124939927552,142740553728,137019523072,139284447232⟩ piece1_3bbbabb = true :=
  by decide +kernel

@[expose] def plan1_3bbbab : Plan := .branch true plan1_3bbbaba plan1_3bbbabb
theorem leaf1_3bbbab : check false plan1_3bbbab ⟨124939927552,142740553728,134754598912,139284447232⟩ piece1_3bbbab = true :=
  fork_pass (by decide +kernel) eq1_3bbbaba eq1_3bbbabb leaf1_3bbbaba leaf1_3bbbabb

@[expose] def plan1_3bbba : Plan := .branch false plan1_3bbbaa plan1_3bbbab
theorem leaf1_3bbba : check false plan1_3bbba ⟨107139301376,142740553728,134754598912,139284447232⟩ piece1_3bbba = true :=
  fork_pass (by decide +kernel) eq1_3bbbaa eq1_3bbbab leaf1_3bbbaa leaf1_3bbbab

@[expose] def piece1_3bbbb : ℕ := eval% splitWord true true piece1_3bbb
theorem eq1_3bbbb : splitWord true true piece1_3bbb = piece1_3bbbb := by decide +kernel
@[expose] def plan1_3bbbb : Plan := (.curve 1152)
theorem leaf1_3bbbb : check false plan1_3bbbb ⟨107139301376,142740553728,139284447232,143814295552⟩ piece1_3bbbb = true :=
  by decide +kernel

@[expose] def plan1_3bbb : Plan := .branch true plan1_3bbba plan1_3bbbb
theorem leaf1_3bbb : check false plan1_3bbb ⟨107139301376,142740553728,134754598912,143814295552⟩ piece1_3bbb = true :=
  fork_pass (by decide +kernel) eq1_3bbba eq1_3bbbb leaf1_3bbba leaf1_3bbbb

@[expose] def plan1_3bb : Plan := .branch false plan1_3bba plan1_3bbb
theorem leaf1_3bb : check false plan1_3bb ⟨71538049024,142740553728,134754598912,143814295552⟩ piece1_3bb = true :=
  fork_pass (by decide +kernel) eq1_3bba eq1_3bbb leaf1_3bba leaf1_3bbb

@[expose] def plan1_3b : Plan := .branch true plan1_3ba plan1_3bb
theorem leaf1_3b : check false plan1_3b ⟨71538049024,142740553728,125694902272,143814295552⟩ piece1_3b = true :=
  fork_pass (by decide +kernel) eq1_3ba eq1_3bb leaf1_3ba leaf1_3bb

@[expose] def plan1_3 : Plan := .branch true plan1_3a plan1_3b
theorem leaf1_3 : check false plan1_3 ⟨71538049024,142740553728,107575508992,143814295552⟩ base1_3 = true :=
  fork_pass (by decide +kernel) eq1_3a eq1_3b leaf1_3a leaf1_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
