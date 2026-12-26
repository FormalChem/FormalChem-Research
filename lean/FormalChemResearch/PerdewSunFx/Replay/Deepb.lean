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

@[expose] def piece0_3b : ℕ := eval% splitWord true true base0_3
theorem eq0_3b : splitWord true true base0_3 = piece0_3b := by decide +kernel
@[expose] def piece0_3ba : ℕ := eval% splitWord true false piece0_3b
theorem eq0_3ba : splitWord true false piece0_3b = piece0_3ba := by decide +kernel
@[expose] def piece0_3baa : ℕ := eval% splitWord true false piece0_3ba
theorem eq0_3baa : splitWord true false piece0_3ba = piece0_3baa := by decide +kernel
@[expose] def piece0_3baaa : ℕ := eval% splitWord false false piece0_3baa
theorem eq0_3baaa : splitWord false false piece0_3baa = piece0_3baaa := by decide +kernel
@[expose] def plan0_3baaa : Plan := (.curve 840)
theorem leaf0_3baaa : check false plan0_3baaa ⟨0,35769024512,125694902272,130224750592⟩ piece0_3baaa = true :=
  by decide +kernel

@[expose] def piece0_3baab : ℕ := eval% splitWord false true piece0_3baa
theorem eq0_3baab : splitWord false true piece0_3baa = piece0_3baab := by decide +kernel
@[expose] def piece0_3baaba : ℕ := eval% splitWord true false piece0_3baab
theorem eq0_3baaba : splitWord true false piece0_3baab = piece0_3baaba := by decide +kernel
@[expose] def piece0_3baabaa : ℕ := eval% splitWord false false piece0_3baaba
theorem eq0_3baabaa : splitWord false false piece0_3baaba = piece0_3baabaa := by decide +kernel
@[expose] def piece0_3baabaaa : ℕ := eval% splitWord true false piece0_3baabaa
theorem eq0_3baabaaa : splitWord true false piece0_3baabaa = piece0_3baabaaa := by decide +kernel
@[expose] def piece0_3baabaaaa : ℕ := eval% splitWord false false piece0_3baabaaa
theorem eq0_3baabaaaa : splitWord false false piece0_3baabaaa = piece0_3baabaaaa := by decide +kernel
@[expose] def piece0_3baabaaaaa : ℕ := eval% splitWord true false piece0_3baabaaaa
theorem eq0_3baabaaaaa : splitWord true false piece0_3baabaaaa = piece0_3baabaaaaa := by decide +kernel
@[expose] def plan0_3baabaaaaa : Plan := (.branch false (.branch true (.curve 2920) (.curve 2989)) (.branch true (.branch false (.curve 3097) (.curve 3153)) (.branch false (.curve 3120) (.curve 3182))))
theorem leaf0_3baabaaaaa : check false plan0_3baabaaaaa ⟨35769024512,44711280640,125694902272,126261133312⟩ piece0_3baabaaaaa = true :=
  by decide +kernel

@[expose] def piece0_3baabaaaab : ℕ := eval% splitWord true true piece0_3baabaaaa
theorem eq0_3baabaaaab : splitWord true true piece0_3baabaaaa = piece0_3baabaaaab := by decide +kernel
@[expose] def plan0_3baabaaaab : Plan := (.branch false (.curve 2743) (.branch true (.curve 2975) (.curve 3051)))
theorem leaf0_3baabaaaab : check false plan0_3baabaaaab ⟨35769024512,44711280640,126261133312,126827364352⟩ piece0_3baabaaaab = true :=
  by decide +kernel

@[expose] def plan0_3baabaaaa : Plan := .branch true plan0_3baabaaaaa plan0_3baabaaaab
theorem leaf0_3baabaaaa : check false plan0_3baabaaaa ⟨35769024512,44711280640,125694902272,126827364352⟩ piece0_3baabaaaa = true :=
  fork_pass (by decide +kernel) eq0_3baabaaaaa eq0_3baabaaaab leaf0_3baabaaaaa leaf0_3baabaaaab

@[expose] def piece0_3baabaaab : ℕ := eval% splitWord false true piece0_3baabaaa
theorem eq0_3baabaaab : splitWord false true piece0_3baabaaa = piece0_3baabaaab := by decide +kernel
@[expose] def plan0_3baabaaab : Plan := (.branch true (.curve 2617) (.branch false (.branch true (.branch false (.curve 3090) (.curve 3146)) (.branch false (.curve 3119) (.curve 3178))) (.curve 2821)))
theorem leaf0_3baabaaab : check false plan0_3baabaaab ⟨44711280640,53653536768,125694902272,126827364352⟩ piece0_3baabaaab = true :=
  by decide +kernel

@[expose] def plan0_3baabaaa : Plan := .branch false plan0_3baabaaaa plan0_3baabaaab
theorem leaf0_3baabaaa : check false plan0_3baabaaa ⟨35769024512,53653536768,125694902272,126827364352⟩ piece0_3baabaaa = true :=
  fork_pass (by decide +kernel) eq0_3baabaaaa eq0_3baabaaab leaf0_3baabaaaa leaf0_3baabaaab

@[expose] def piece0_3baabaab : ℕ := eval% splitWord true true piece0_3baabaa
theorem eq0_3baabaab : splitWord true true piece0_3baabaa = piece0_3baabaab := by decide +kernel
@[expose] def plan0_3baabaab : Plan := (.branch false (.curve 2258) (.branch true (.branch false (.branch true (.curve 2930) (.curve 3006)) (.branch true (.curve 2969) (.curve 3046))) (.curve 2696)))
theorem leaf0_3baabaab : check false plan0_3baabaab ⟨35769024512,53653536768,126827364352,127959826432⟩ piece0_3baabaab = true :=
  by decide +kernel

@[expose] def plan0_3baabaa : Plan := .branch true plan0_3baabaaa plan0_3baabaab
theorem leaf0_3baabaa : check false plan0_3baabaa ⟨35769024512,53653536768,125694902272,127959826432⟩ piece0_3baabaa = true :=
  fork_pass (by decide +kernel) eq0_3baabaaa eq0_3baabaab leaf0_3baabaaa leaf0_3baabaab

@[expose] def piece0_3baabab : ℕ := eval% splitWord false true piece0_3baaba
theorem eq0_3baabab : splitWord false true piece0_3baaba = piece0_3baabab := by decide +kernel
@[expose] def plan0_3baabab : Plan := (.branch true (.curve 2114) (.branch false (.branch true (.curve 2607) (.branch false (.branch true (.curve 2947) (.curve 3022)) (.curve 2816))) (.curve 2363)))
theorem leaf0_3baabab : check false plan0_3baabab ⟨53653536768,71538049024,125694902272,127959826432⟩ piece0_3baabab = true :=
  by decide +kernel

@[expose] def plan0_3baaba : Plan := .branch false plan0_3baabaa plan0_3baabab
theorem leaf0_3baaba : check false plan0_3baaba ⟨35769024512,71538049024,125694902272,127959826432⟩ piece0_3baaba = true :=
  fork_pass (by decide +kernel) eq0_3baabaa eq0_3baabab leaf0_3baabaa leaf0_3baabab

@[expose] def piece0_3baabb : ℕ := eval% splitWord true true piece0_3baab
theorem eq0_3baabb : splitWord true true piece0_3baab = piece0_3baabb := by decide +kernel
@[expose] def piece0_3baabba : ℕ := eval% splitWord false false piece0_3baabb
theorem eq0_3baabba : splitWord false false piece0_3baabb = piece0_3baabba := by decide +kernel
@[expose] def plan0_3baabba : Plan := (.curve 1623)
theorem leaf0_3baabba : check false plan0_3baabba ⟨35769024512,53653536768,127959826432,130224750592⟩ piece0_3baabba = true :=
  by decide +kernel

@[expose] def piece0_3baabbb : ℕ := eval% splitWord false true piece0_3baabb
theorem eq0_3baabbb : splitWord false true piece0_3baabb = piece0_3baabbb := by decide +kernel
@[expose] def piece0_3baabbba : ℕ := eval% splitWord true false piece0_3baabbb
theorem eq0_3baabbba : splitWord true false piece0_3baabbb = piece0_3baabbba := by decide +kernel
@[expose] def piece0_3baabbbaa : ℕ := eval% splitWord false false piece0_3baabbba
theorem eq0_3baabbbaa : splitWord false false piece0_3baabbba = piece0_3baabbbaa := by decide +kernel
@[expose] def plan0_3baabbbaa : Plan := (.branch true (.branch false (.curve 2719) (.branch true (.curve 2962) (.curve 3041))) (.curve 2659))
theorem leaf0_3baabbbaa : check false plan0_3baabbbaa ⟨53653536768,62595792896,127959826432,129092288512⟩ piece0_3baabbbaa = true :=
  by decide +kernel

@[expose] def piece0_3baabbbab : ℕ := eval% splitWord false true piece0_3baabbba
theorem eq0_3baabbbab : splitWord false true piece0_3baabbba = piece0_3baabbbab := by decide +kernel
@[expose] def plan0_3baabbbab : Plan := (.branch true (.curve 2628) (.branch false (.branch true (.curve 2954) (.curve 3028)) (.curve 2825)))
theorem leaf0_3baabbbab : check false plan0_3baabbbab ⟨62595792896,71538049024,127959826432,129092288512⟩ piece0_3baabbbab = true :=
  by decide +kernel

@[expose] def plan0_3baabbba : Plan := .branch false plan0_3baabbbaa plan0_3baabbbab
theorem leaf0_3baabbba : check false plan0_3baabbba ⟨53653536768,71538049024,127959826432,129092288512⟩ piece0_3baabbba = true :=
  fork_pass (by decide +kernel) eq0_3baabbbaa eq0_3baabbbab leaf0_3baabbbaa leaf0_3baabbbab

@[expose] def piece0_3baabbbb : ℕ := eval% splitWord true true piece0_3baabbb
theorem eq0_3baabbbb : splitWord true true piece0_3baabbb = piece0_3baabbbb := by decide +kernel
@[expose] def plan0_3baabbbb : Plan := (.branch false (.curve 2284) (.branch true (.curve 2637) (.curve 2705)))
theorem leaf0_3baabbbb : check false plan0_3baabbbb ⟨53653536768,71538049024,129092288512,130224750592⟩ piece0_3baabbbb = true :=
  by decide +kernel

@[expose] def plan0_3baabbb : Plan := .branch true plan0_3baabbba plan0_3baabbbb
theorem leaf0_3baabbb : check false plan0_3baabbb ⟨53653536768,71538049024,127959826432,130224750592⟩ piece0_3baabbb = true :=
  fork_pass (by decide +kernel) eq0_3baabbba eq0_3baabbbb leaf0_3baabbba leaf0_3baabbbb

@[expose] def plan0_3baabb : Plan := .branch false plan0_3baabba plan0_3baabbb
theorem leaf0_3baabb : check false plan0_3baabb ⟨35769024512,71538049024,127959826432,130224750592⟩ piece0_3baabb = true :=
  fork_pass (by decide +kernel) eq0_3baabba eq0_3baabbb leaf0_3baabba leaf0_3baabbb

@[expose] def plan0_3baab : Plan := .branch true plan0_3baaba plan0_3baabb
theorem leaf0_3baab : check false plan0_3baab ⟨35769024512,71538049024,125694902272,130224750592⟩ piece0_3baab = true :=
  fork_pass (by decide +kernel) eq0_3baaba eq0_3baabb leaf0_3baaba leaf0_3baabb

@[expose] def plan0_3baa : Plan := .branch false plan0_3baaa plan0_3baab
theorem leaf0_3baa : check false plan0_3baa ⟨0,71538049024,125694902272,130224750592⟩ piece0_3baa = true :=
  fork_pass (by decide +kernel) eq0_3baaa eq0_3baab leaf0_3baaa leaf0_3baab

@[expose] def piece0_3bab : ℕ := eval% splitWord true true piece0_3ba
theorem eq0_3bab : splitWord true true piece0_3ba = piece0_3bab := by decide +kernel
@[expose] def plan0_3bab : Plan := (.curve 800)
theorem leaf0_3bab : check false plan0_3bab ⟨0,71538049024,130224750592,134754598912⟩ piece0_3bab = true :=
  by decide +kernel

@[expose] def plan0_3ba : Plan := .branch true plan0_3baa plan0_3bab
theorem leaf0_3ba : check false plan0_3ba ⟨0,71538049024,125694902272,134754598912⟩ piece0_3ba = true :=
  fork_pass (by decide +kernel) eq0_3baa eq0_3bab leaf0_3baa leaf0_3bab

@[expose] def piece0_3bb : ℕ := eval% splitWord true true piece0_3b
theorem eq0_3bb : splitWord true true piece0_3b = piece0_3bb := by decide +kernel
@[expose] def plan0_3bb : Plan := (.branch false (.branch true (.curve 991) (.curve 1101)) (.curve 687))
theorem leaf0_3bb : check false plan0_3bb ⟨0,71538049024,134754598912,143814295552⟩ piece0_3bb = true :=
  by decide +kernel

@[expose] def plan0_3b : Plan := .branch true plan0_3ba plan0_3bb
theorem leaf0_3b : check false plan0_3b ⟨0,71538049024,125694902272,143814295552⟩ piece0_3b = true :=
  fork_pass (by decide +kernel) eq0_3ba eq0_3bb leaf0_3ba leaf0_3bb

end FormalChemResearch.PerdewSunFx.D128.Replay
