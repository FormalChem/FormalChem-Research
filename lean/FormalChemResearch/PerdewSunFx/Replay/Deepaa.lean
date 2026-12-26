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

@[expose] def piece0_3aa : ℕ := eval% splitWord true false piece0_3a
theorem eq0_3aa : splitWord true false piece0_3a = piece0_3aa := by decide +kernel
@[expose] def piece0_3aaa : ℕ := eval% splitWord true false piece0_3aa
theorem eq0_3aaa : splitWord true false piece0_3aa = piece0_3aaa := by decide +kernel
@[expose] def plan0_3aaa : Plan := (.curve 731)
theorem leaf0_3aaa : check false plan0_3aaa ⟨0,71538049024,107575508992,112105357312⟩ piece0_3aaa = true :=
  by decide +kernel

@[expose] def piece0_3aab : ℕ := eval% splitWord true true piece0_3aa
theorem eq0_3aab : splitWord true true piece0_3aa = piece0_3aab := by decide +kernel
@[expose] def piece0_3aaba : ℕ := eval% splitWord false false piece0_3aab
theorem eq0_3aaba : splitWord false false piece0_3aab = piece0_3aaba := by decide +kernel
@[expose] def plan0_3aaba : Plan := (.curve 869)
theorem leaf0_3aaba : check false plan0_3aaba ⟨0,35769024512,112105357312,116635205632⟩ piece0_3aaba = true :=
  by decide +kernel

@[expose] def piece0_3aabb : ℕ := eval% splitWord false true piece0_3aab
theorem eq0_3aabb : splitWord false true piece0_3aab = piece0_3aabb := by decide +kernel
@[expose] def piece0_3aabba : ℕ := eval% splitWord true false piece0_3aabb
theorem eq0_3aabba : splitWord true false piece0_3aabb = piece0_3aabba := by decide +kernel
@[expose] def piece0_3aabbaa : ℕ := eval% splitWord false false piece0_3aabba
theorem eq0_3aabbaa : splitWord false false piece0_3aabba = piece0_3aabbaa := by decide +kernel
@[expose] def plan0_3aabbaa : Plan := (.curve 1599)
theorem leaf0_3aabbaa : check false plan0_3aabbaa ⟨35769024512,53653536768,112105357312,114370281472⟩ piece0_3aabbaa = true :=
  by decide +kernel

@[expose] def piece0_3aabbab : ℕ := eval% splitWord false true piece0_3aabba
theorem eq0_3aabbab : splitWord false true piece0_3aabba = piece0_3aabbab := by decide +kernel
@[expose] def plan0_3aabbab : Plan := (.branch true (.curve 2116) (.branch false (.curve 2273) (.branch true (.branch false (.curve 2735) (.curve 2793)) (.branch false (.curve 2764) (.branch true (.curve 2986) (.curve 3064))))))
theorem leaf0_3aabbab : check false plan0_3aabbab ⟨53653536768,71538049024,112105357312,114370281472⟩ piece0_3aabbab = true :=
  by decide +kernel

@[expose] def plan0_3aabba : Plan := .branch false plan0_3aabbaa plan0_3aabbab
theorem leaf0_3aabba : check false plan0_3aabba ⟨35769024512,71538049024,112105357312,114370281472⟩ piece0_3aabba = true :=
  fork_pass (by decide +kernel) eq0_3aabbaa eq0_3aabbab leaf0_3aabbaa leaf0_3aabbab

@[expose] def piece0_3aabbb : ℕ := eval% splitWord true true piece0_3aabb
theorem eq0_3aabbb : splitWord true true piece0_3aabb = piece0_3aabbb := by decide +kernel
@[expose] def piece0_3aabbba : ℕ := eval% splitWord false false piece0_3aabbb
theorem eq0_3aabbba : splitWord false false piece0_3aabbb = piece0_3aabbba := by decide +kernel
@[expose] def piece0_3aabbbaa : ℕ := eval% splitWord true false piece0_3aabbba
theorem eq0_3aabbbaa : splitWord true false piece0_3aabbba = piece0_3aabbbaa := by decide +kernel
@[expose] def plan0_3aabbbaa : Plan := (.branch false (.curve 2234) (.curve 2308))
theorem leaf0_3aabbbaa : check false plan0_3aabbbaa ⟨35769024512,53653536768,114370281472,115502743552⟩ piece0_3aabbbaa = true :=
  by decide +kernel

@[expose] def piece0_3aabbbab : ℕ := eval% splitWord true true piece0_3aabbba
theorem eq0_3aabbbab : splitWord true true piece0_3aabbba = piece0_3aabbbab := by decide +kernel
@[expose] def piece0_3aabbbaba : ℕ := eval% splitWord false false piece0_3aabbbab
theorem eq0_3aabbbaba : splitWord false false piece0_3aabbbab = piece0_3aabbbaba := by decide +kernel
@[expose] def plan0_3aabbbaba : Plan := (.branch true (.curve 2601) (.branch false (.curve 2751) (.curve 2811)))
theorem leaf0_3aabbbaba : check false plan0_3aabbbaba ⟨35769024512,44711280640,115502743552,116635205632⟩ piece0_3aabbbaba = true :=
  by decide +kernel

@[expose] def piece0_3aabbbabb : ℕ := eval% splitWord false true piece0_3aabbbab
theorem eq0_3aabbbabb : splitWord false true piece0_3aabbbab = piece0_3aabbbabb := by decide +kernel
@[expose] def plan0_3aabbbabb : Plan := (.branch true (.branch false (.curve 2733) (.branch true (.curve 2971) (.curve 3048))) (.branch false (.branch true (.curve 2956) (.curve 3032)) (.curve 2830)))
theorem leaf0_3aabbbabb : check false plan0_3aabbbabb ⟨44711280640,53653536768,115502743552,116635205632⟩ piece0_3aabbbabb = true :=
  by decide +kernel

@[expose] def plan0_3aabbbab : Plan := .branch false plan0_3aabbbaba plan0_3aabbbabb
theorem leaf0_3aabbbab : check false plan0_3aabbbab ⟨35769024512,53653536768,115502743552,116635205632⟩ piece0_3aabbbab = true :=
  fork_pass (by decide +kernel) eq0_3aabbbaba eq0_3aabbbabb leaf0_3aabbbaba leaf0_3aabbbabb

@[expose] def plan0_3aabbba : Plan := .branch true plan0_3aabbbaa plan0_3aabbbab
theorem leaf0_3aabbba : check false plan0_3aabbba ⟨35769024512,53653536768,114370281472,116635205632⟩ piece0_3aabbba = true :=
  fork_pass (by decide +kernel) eq0_3aabbbaa eq0_3aabbbab leaf0_3aabbbaa leaf0_3aabbbab

@[expose] def piece0_3aabbbb : ℕ := eval% splitWord false true piece0_3aabbb
theorem eq0_3aabbbb : splitWord false true piece0_3aabbb = piece0_3aabbbb := by decide +kernel
@[expose] def piece0_3aabbbba : ℕ := eval% splitWord true false piece0_3aabbbb
theorem eq0_3aabbbba : splitWord true false piece0_3aabbbb = piece0_3aabbbba := by decide +kernel
@[expose] def piece0_3aabbbbaa : ℕ := eval% splitWord false false piece0_3aabbbba
theorem eq0_3aabbbbaa : splitWord false false piece0_3aabbbba = piece0_3aabbbbaa := by decide +kernel
@[expose] def piece0_3aabbbbaaa : ℕ := eval% splitWord true false piece0_3aabbbbaa
theorem eq0_3aabbbbaaa : splitWord true false piece0_3aabbbbaa = piece0_3aabbbbaaa := by decide +kernel
@[expose] def plan0_3aabbbbaaa : Plan := (.branch false (.curve 2722) (.branch true (.curve 2963) (.curve 3042)))
theorem leaf0_3aabbbbaaa : check false plan0_3aabbbbaaa ⟨53653536768,62595792896,114370281472,114936512512⟩ piece0_3aabbbbaaa = true :=
  by decide +kernel

@[expose] def piece0_3aabbbbaab : ℕ := eval% splitWord true true piece0_3aabbbbaa
theorem eq0_3aabbbbaab : splitWord true true piece0_3aabbbbaa = piece0_3aabbbbaab := by decide +kernel
@[expose] def plan0_3aabbbbaab : Plan := (.branch false (.branch true (.branch false (.curve 3088) (.curve 3144)) (.branch false (.curve 3117) (.curve 3175))) (.branch true (.curve 2977) (.curve 3055)))
theorem leaf0_3aabbbbaab : check false plan0_3aabbbbaab ⟨53653536768,62595792896,114936512512,115502743552⟩ piece0_3aabbbbaab = true :=
  by decide +kernel

@[expose] def plan0_3aabbbbaa : Plan := .branch true plan0_3aabbbbaaa plan0_3aabbbbaab
theorem leaf0_3aabbbbaa : check false plan0_3aabbbbaa ⟨53653536768,62595792896,114370281472,115502743552⟩ piece0_3aabbbbaa = true :=
  fork_pass (by decide +kernel) eq0_3aabbbbaaa eq0_3aabbbbaab leaf0_3aabbbbaaa leaf0_3aabbbbaab

@[expose] def piece0_3aabbbbab : ℕ := eval% splitWord false true piece0_3aabbbba
theorem eq0_3aabbbbab : splitWord false true piece0_3aabbbba = piece0_3aabbbbab := by decide +kernel
@[expose] def plan0_3aabbbbab : Plan := (.branch true (.branch false (.branch true (.curve 2929) (.curve 3005)) (.curve 2787)) (.curve 2694))
theorem leaf0_3aabbbbab : check false plan0_3aabbbbab ⟨62595792896,71538049024,114370281472,115502743552⟩ piece0_3aabbbbab = true :=
  by decide +kernel

@[expose] def plan0_3aabbbba : Plan := .branch false plan0_3aabbbbaa plan0_3aabbbbab
theorem leaf0_3aabbbba : check false plan0_3aabbbba ⟨53653536768,71538049024,114370281472,115502743552⟩ piece0_3aabbbba = true :=
  fork_pass (by decide +kernel) eq0_3aabbbbaa eq0_3aabbbbab leaf0_3aabbbbaa leaf0_3aabbbbab

@[expose] def piece0_3aabbbbb : ℕ := eval% splitWord true true piece0_3aabbbb
theorem eq0_3aabbbbb : splitWord true true piece0_3aabbbb = piece0_3aabbbbb := by decide +kernel
@[expose] def plan0_3aabbbbb : Plan := (.curve 2205)
theorem leaf0_3aabbbbb : check false plan0_3aabbbbb ⟨53653536768,71538049024,115502743552,116635205632⟩ piece0_3aabbbbb = true :=
  by decide +kernel

@[expose] def plan0_3aabbbb : Plan := .branch true plan0_3aabbbba plan0_3aabbbbb
theorem leaf0_3aabbbb : check false plan0_3aabbbb ⟨53653536768,71538049024,114370281472,116635205632⟩ piece0_3aabbbb = true :=
  fork_pass (by decide +kernel) eq0_3aabbbba eq0_3aabbbbb leaf0_3aabbbba leaf0_3aabbbbb

@[expose] def plan0_3aabbb : Plan := .branch false plan0_3aabbba plan0_3aabbbb
theorem leaf0_3aabbb : check false plan0_3aabbb ⟨35769024512,71538049024,114370281472,116635205632⟩ piece0_3aabbb = true :=
  fork_pass (by decide +kernel) eq0_3aabbba eq0_3aabbbb leaf0_3aabbba leaf0_3aabbbb

@[expose] def plan0_3aabb : Plan := .branch true plan0_3aabba plan0_3aabbb
theorem leaf0_3aabb : check false plan0_3aabb ⟨35769024512,71538049024,112105357312,116635205632⟩ piece0_3aabb = true :=
  fork_pass (by decide +kernel) eq0_3aabba eq0_3aabbb leaf0_3aabba leaf0_3aabbb

@[expose] def plan0_3aab : Plan := .branch false plan0_3aaba plan0_3aabb
theorem leaf0_3aab : check false plan0_3aab ⟨0,71538049024,112105357312,116635205632⟩ piece0_3aab = true :=
  fork_pass (by decide +kernel) eq0_3aaba eq0_3aabb leaf0_3aaba leaf0_3aabb

@[expose] def plan0_3aa : Plan := .branch true plan0_3aaa plan0_3aab
theorem leaf0_3aa : check false plan0_3aa ⟨0,71538049024,107575508992,116635205632⟩ piece0_3aa = true :=
  fork_pass (by decide +kernel) eq0_3aaa eq0_3aab leaf0_3aaa leaf0_3aab

end FormalChemResearch.PerdewSunFx.D128.Replay
