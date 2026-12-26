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

@[expose] def piece0_3abba : ℕ := eval% splitWord false false piece0_3abb
theorem eq0_3abba : splitWord false false piece0_3abb = piece0_3abba := by decide +kernel
@[expose] def piece0_3abbaa : ℕ := eval% splitWord true false piece0_3abba
theorem eq0_3abbaa : splitWord true false piece0_3abba = piece0_3abbaa := by decide +kernel
@[expose] def piece0_3abbaaa : ℕ := eval% splitWord false false piece0_3abbaa
theorem eq0_3abbaaa : splitWord false false piece0_3abbaa = piece0_3abbaaa := by decide +kernel
@[expose] def piece0_3abbaaaa : ℕ := eval% splitWord true false piece0_3abbaaa
theorem eq0_3abbaaaa : splitWord true false piece0_3abbaaa = piece0_3abbaaaa := by decide +kernel
@[expose] def piece0_3abbaaaaa : ℕ := eval% splitWord false false piece0_3abbaaaa
theorem eq0_3abbaaaaa : splitWord false false piece0_3abbaaaa = piece0_3abbaaaaa := by decide +kernel
@[expose] def piece0_3abbaaaaaa : ℕ := eval% splitWord true false piece0_3abbaaaaa
theorem eq0_3abbaaaaaa : splitWord true false piece0_3abbaaaaa = piece0_3abbaaaaaa := by decide +kernel
@[expose] def plan0_3abbaaaaaa : Plan := (.branch false (.branch true (.curve 2919) (.branch false (.branch true (.branch false (.curve 3280) (.curve 3297)) (.curve 3251)) (.curve 3169))) (.curve 2768))
theorem leaf0_3abbaaaaaa : check false plan0_3abbaaaaaa ⟨0,8942256128,121165053952,121731284992⟩ piece0_3abbaaaaaa = true :=
  by decide +kernel

@[expose] def piece0_3abbaaaaab : ℕ := eval% splitWord true true piece0_3abbaaaaa
theorem eq0_3abbaaaaab : splitWord true true piece0_3abbaaaaa = piece0_3abbaaaaab := by decide +kernel
@[expose] def piece0_3abbaaaaaba : ℕ := eval% splitWord false false piece0_3abbaaaaab
theorem eq0_3abbaaaaaba : splitWord false false piece0_3abbaaaaab = piece0_3abbaaaaaba := by decide +kernel
@[expose] def plan0_3abbaaaaaba : Plan := (.branch true (.curve 2938) (.branch false (.curve 3115) (.curve 3173)))
theorem leaf0_3abbaaaaaba : check false plan0_3abbaaaaaba ⟨0,4471128064,121731284992,122297516032⟩ piece0_3abbaaaaaba = true :=
  by decide +kernel

@[expose] def piece0_3abbaaaaabb : ℕ := eval% splitWord false true piece0_3abbaaaaab
theorem eq0_3abbaaaaabb : splitWord false true piece0_3abbaaaaab = piece0_3abbaaaaabb := by decide +kernel
@[expose] def plan0_3abbaaaaabb : Plan := (.branch true (.branch false (.curve 3103) (.curve 3159)) (.branch false (.branch true (.branch false (.curve 3282) (.curve 3299)) (.curve 3260)) (.branch true (.curve 3241) (.curve 3273))))
theorem leaf0_3abbaaaaabb : check false plan0_3abbaaaaabb ⟨4471128064,8942256128,121731284992,122297516032⟩ piece0_3abbaaaaabb = true :=
  by decide +kernel

@[expose] def plan0_3abbaaaaab : Plan := .branch false plan0_3abbaaaaaba plan0_3abbaaaaabb
theorem leaf0_3abbaaaaab : check false plan0_3abbaaaaab ⟨0,8942256128,121731284992,122297516032⟩ piece0_3abbaaaaab = true :=
  fork_pass (by decide +kernel) eq0_3abbaaaaaba eq0_3abbaaaaabb leaf0_3abbaaaaaba leaf0_3abbaaaaabb

@[expose] def plan0_3abbaaaaa : Plan := .branch true plan0_3abbaaaaaa plan0_3abbaaaaab
theorem leaf0_3abbaaaaa : check false plan0_3abbaaaaa ⟨0,8942256128,121165053952,122297516032⟩ piece0_3abbaaaaa = true :=
  fork_pass (by decide +kernel) eq0_3abbaaaaaa eq0_3abbaaaaab leaf0_3abbaaaaaa leaf0_3abbaaaaab

@[expose] def piece0_3abbaaaab : ℕ := eval% splitWord false true piece0_3abbaaaa
theorem eq0_3abbaaaab : splitWord false true piece0_3abbaaaa = piece0_3abbaaaab := by decide +kernel
@[expose] def plan0_3abbaaaab : Plan := (.curve 2293)
theorem leaf0_3abbaaaab : check false plan0_3abbaaaab ⟨8942256128,17884512256,121165053952,122297516032⟩ piece0_3abbaaaab = true :=
  by decide +kernel

@[expose] def plan0_3abbaaaa : Plan := .branch false plan0_3abbaaaaa plan0_3abbaaaab
theorem leaf0_3abbaaaa : check false plan0_3abbaaaa ⟨0,17884512256,121165053952,122297516032⟩ piece0_3abbaaaa = true :=
  fork_pass (by decide +kernel) eq0_3abbaaaaa eq0_3abbaaaab leaf0_3abbaaaaa leaf0_3abbaaaab

@[expose] def piece0_3abbaaab : ℕ := eval% splitWord true true piece0_3abbaaa
theorem eq0_3abbaaab : splitWord true true piece0_3abbaaa = piece0_3abbaaab := by decide +kernel
@[expose] def piece0_3abbaaaba : ℕ := eval% splitWord false false piece0_3abbaaab
theorem eq0_3abbaaaba : splitWord false false piece0_3abbaaab = piece0_3abbaaaba := by decide +kernel
@[expose] def plan0_3abbaaaba : Plan := (.branch true (.branch false (.curve 2724) (.branch true (.curve 2964) (.curve 3043))) (.curve 2669))
theorem leaf0_3abbaaaba : check false plan0_3abbaaaba ⟨0,8942256128,122297516032,123429978112⟩ piece0_3abbaaaba = true :=
  by decide +kernel

@[expose] def piece0_3abbaaabb : ℕ := eval% splitWord false true piece0_3abbaaab
theorem eq0_3abbaaabb : splitWord false true piece0_3abbaaab = piece0_3abbaaabb := by decide +kernel
@[expose] def piece0_3abbaaabba : ℕ := eval% splitWord true false piece0_3abbaaabb
theorem eq0_3abbaaabba : splitWord true false piece0_3abbaaabb = piece0_3abbaaabba := by decide +kernel
@[expose] def piece0_3abbaaabbaa : ℕ := eval% splitWord false false piece0_3abbaaabba
theorem eq0_3abbaaabbaa : splitWord false false piece0_3abbaaabba = piece0_3abbaaabbaa := by decide +kernel
@[expose] def piece0_3abbaaabbaaa : ℕ := eval% splitWord true false piece0_3abbaaabbaa
theorem eq0_3abbaaabbaaa : splitWord true false piece0_3abbaaabbaa = piece0_3abbaaabbaaa := by decide +kernel
@[expose] def plan0_3abbaaabbaaa : Plan := (.branch false (.branch true (.curve 3212) (.branch false (.curve 3287) (.curve 3303))) (.curve 3140))
theorem leaf0_3abbaaabbaaa : check false plan0_3abbaaabbaaa ⟨8942256128,13413384192,122297516032,122580631552⟩ piece0_3abbaaabbaaa = true :=
  by decide +kernel

@[expose] def piece0_3abbaaabbaab : ℕ := eval% splitWord true true piece0_3abbaaabbaa
theorem eq0_3abbaaabbaab : splitWord true true piece0_3abbaaabbaa = piece0_3abbaaabbaab := by decide +kernel
@[expose] def plan0_3abbaaabbaab : Plan := (.branch false (.curve 3112) (.branch true (.curve 3236) (.branch false (.curve 3293) (.curve 3306))))
theorem leaf0_3abbaaabbaab : check false plan0_3abbaaabbaab ⟨8942256128,13413384192,122580631552,122863747072⟩ piece0_3abbaaabbaab = true :=
  by decide +kernel

@[expose] def plan0_3abbaaabbaa : Plan := .branch true plan0_3abbaaabbaaa plan0_3abbaaabbaab
theorem leaf0_3abbaaabbaa : check false plan0_3abbaaabbaa ⟨8942256128,13413384192,122297516032,122863747072⟩ piece0_3abbaaabbaa = true :=
  fork_pass (by decide +kernel) eq0_3abbaaabbaaa eq0_3abbaaabbaab leaf0_3abbaaabbaaa leaf0_3abbaaabbaab

@[expose] def piece0_3abbaaabbab : ℕ := eval% splitWord false true piece0_3abbaaabba
theorem eq0_3abbaaabbab : splitWord false true piece0_3abbaaabba = piece0_3abbaaabbab := by decide +kernel
@[expose] def plan0_3abbaaabbab : Plan := (.curve 2788)
theorem leaf0_3abbaaabbab : check false plan0_3abbaaabbab ⟨13413384192,17884512256,122297516032,122863747072⟩ piece0_3abbaaabbab = true :=
  by decide +kernel

@[expose] def plan0_3abbaaabba : Plan := .branch false plan0_3abbaaabbaa plan0_3abbaaabbab
theorem leaf0_3abbaaabba : check false plan0_3abbaaabba ⟨8942256128,17884512256,122297516032,122863747072⟩ piece0_3abbaaabba = true :=
  fork_pass (by decide +kernel) eq0_3abbaaabbaa eq0_3abbaaabbab leaf0_3abbaaabbaa leaf0_3abbaaabbab

@[expose] def piece0_3abbaaabbb : ℕ := eval% splitWord true true piece0_3abbaaabb
theorem eq0_3abbaaabbb : splitWord true true piece0_3abbaaabb = piece0_3abbaaabbb := by decide +kernel
@[expose] def plan0_3abbaaabbb : Plan := (.branch false (.branch true (.curve 2955) (.curve 3029)) (.branch true (.branch false (.branch true (.curve 3217) (.curve 3248)) (.curve 3165)) (.curve 3063)))
theorem leaf0_3abbaaabbb : check false plan0_3abbaaabbb ⟨8942256128,17884512256,122863747072,123429978112⟩ piece0_3abbaaabbb = true :=
  by decide +kernel

@[expose] def plan0_3abbaaabb : Plan := .branch true plan0_3abbaaabba plan0_3abbaaabbb
theorem leaf0_3abbaaabb : check false plan0_3abbaaabb ⟨8942256128,17884512256,122297516032,123429978112⟩ piece0_3abbaaabb = true :=
  fork_pass (by decide +kernel) eq0_3abbaaabba eq0_3abbaaabbb leaf0_3abbaaabba leaf0_3abbaaabbb

@[expose] def plan0_3abbaaab : Plan := .branch false plan0_3abbaaaba plan0_3abbaaabb
theorem leaf0_3abbaaab : check false plan0_3abbaaab ⟨0,17884512256,122297516032,123429978112⟩ piece0_3abbaaab = true :=
  fork_pass (by decide +kernel) eq0_3abbaaaba eq0_3abbaaabb leaf0_3abbaaaba leaf0_3abbaaabb

@[expose] def plan0_3abbaaa : Plan := .branch true plan0_3abbaaaa plan0_3abbaaab
theorem leaf0_3abbaaa : check false plan0_3abbaaa ⟨0,17884512256,121165053952,123429978112⟩ piece0_3abbaaa = true :=
  fork_pass (by decide +kernel) eq0_3abbaaaa eq0_3abbaaab leaf0_3abbaaaa leaf0_3abbaaab

@[expose] def piece0_3abbaab : ℕ := eval% splitWord false true piece0_3abbaa
theorem eq0_3abbaab : splitWord false true piece0_3abbaa = piece0_3abbaab := by decide +kernel
@[expose] def plan0_3abbaab : Plan := (.branch true (.curve 2110) (.branch false (.branch true (.curve 2605) (.branch false (.branch true (.curve 2946) (.curve 3021)) (.curve 2815))) (.curve 2360)))
theorem leaf0_3abbaab : check false plan0_3abbaab ⟨17884512256,35769024512,121165053952,123429978112⟩ piece0_3abbaab = true :=
  by decide +kernel

@[expose] def plan0_3abbaa : Plan := .branch false plan0_3abbaaa plan0_3abbaab
theorem leaf0_3abbaa : check false plan0_3abbaa ⟨0,35769024512,121165053952,123429978112⟩ piece0_3abbaa = true :=
  fork_pass (by decide +kernel) eq0_3abbaaa eq0_3abbaab leaf0_3abbaaa leaf0_3abbaab

@[expose] def piece0_3abbab : ℕ := eval% splitWord true true piece0_3abba
theorem eq0_3abbab : splitWord true true piece0_3abba = piece0_3abbab := by decide +kernel
@[expose] def piece0_3abbaba : ℕ := eval% splitWord false false piece0_3abbab
theorem eq0_3abbaba : splitWord false false piece0_3abbab = piece0_3abbaba := by decide +kernel
@[expose] def plan0_3abbaba : Plan := (.branch true (.branch false (.curve 2230) (.branch true (.branch false (.curve 2729) (.branch true (.curve 2967) (.curve 3044))) (.curve 2684))) (.curve 2167))
theorem leaf0_3abbaba : check false plan0_3abbaba ⟨0,17884512256,123429978112,125694902272⟩ piece0_3abbaba = true :=
  by decide +kernel

@[expose] def piece0_3abbabb : ℕ := eval% splitWord false true piece0_3abbab
theorem eq0_3abbabb : splitWord false true piece0_3abbab = piece0_3abbabb := by decide +kernel
@[expose] def piece0_3abbabba : ℕ := eval% splitWord true false piece0_3abbabb
theorem eq0_3abbabba : splitWord true false piece0_3abbabb = piece0_3abbabba := by decide +kernel
@[expose] def piece0_3abbabbaa : ℕ := eval% splitWord false false piece0_3abbabba
theorem eq0_3abbabbaa : splitWord false false piece0_3abbabba = piece0_3abbabbaa := by decide +kernel
@[expose] def piece0_3abbabbaaa : ℕ := eval% splitWord true false piece0_3abbabbaa
theorem eq0_3abbabbaaa : splitWord true false piece0_3abbabbaa = piece0_3abbabbaaa := by decide +kernel
@[expose] def piece0_3abbabbaaaa : ℕ := eval% splitWord false false piece0_3abbabbaaa
theorem eq0_3abbabbaaaa : splitWord false false piece0_3abbabbaaa = piece0_3abbabbaaaa := by decide +kernel
@[expose] def plan0_3abbabbaaaa : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 3278) (.curve 3295)) (.curve 3242)) (.curve 3135)) (.curve 2997))
theorem leaf0_3abbabbaaaa : check false plan0_3abbabbaaaa ⟨17884512256,22355640320,123429978112,123996209152⟩ piece0_3abbabbaaaa = true :=
  by decide +kernel

@[expose] def piece0_3abbabbaaab : ℕ := eval% splitWord false true piece0_3abbabbaaa
theorem eq0_3abbabbaaab : splitWord false true piece0_3abbabbaaa = piece0_3abbabbaaab := by decide +kernel
@[expose] def plan0_3abbabbaaab : Plan := (.branch true (.curve 2961) (.branch false (.curve 3122) (.curve 3184)))
theorem leaf0_3abbabbaaab : check false plan0_3abbabbaaab ⟨22355640320,26826768384,123429978112,123996209152⟩ piece0_3abbabbaaab = true :=
  by decide +kernel

@[expose] def plan0_3abbabbaaa : Plan := .branch false plan0_3abbabbaaaa plan0_3abbabbaaab
theorem leaf0_3abbabbaaa : check false plan0_3abbabbaaa ⟨17884512256,26826768384,123429978112,123996209152⟩ piece0_3abbabbaaa = true :=
  fork_pass (by decide +kernel) eq0_3abbabbaaaa eq0_3abbabbaaab leaf0_3abbabbaaaa leaf0_3abbabbaaab

@[expose] def piece0_3abbabbaab : ℕ := eval% splitWord true true piece0_3abbabbaa
theorem eq0_3abbabbaab : splitWord true true piece0_3abbabbaa = piece0_3abbabbaab := by decide +kernel
@[expose] def plan0_3abbabbaab : Plan := (.branch false (.curve 2747) (.branch true (.branch false (.curve 3105) (.branch true (.curve 3234) (.curve 3267))) (.curve 3053)))
theorem leaf0_3abbabbaab : check false plan0_3abbabbaab ⟨17884512256,26826768384,123996209152,124562440192⟩ piece0_3abbabbaab = true :=
  by decide +kernel

@[expose] def plan0_3abbabbaa : Plan := .branch true plan0_3abbabbaaa plan0_3abbabbaab
theorem leaf0_3abbabbaa : check false plan0_3abbabbaa ⟨17884512256,26826768384,123429978112,124562440192⟩ piece0_3abbabbaa = true :=
  fork_pass (by decide +kernel) eq0_3abbabbaaa eq0_3abbabbaab leaf0_3abbabbaaa leaf0_3abbabbaab

@[expose] def piece0_3abbabbab : ℕ := eval% splitWord false true piece0_3abbabba
theorem eq0_3abbabbab : splitWord false true piece0_3abbabba = piece0_3abbabbab := by decide +kernel
@[expose] def plan0_3abbabbab : Plan := (.branch true (.curve 2627) (.branch false (.branch true (.curve 2953) (.branch false (.branch true (.curve 3222) (.curve 3255)) (.curve 3179))) (.curve 2824)))
theorem leaf0_3abbabbab : check false plan0_3abbabbab ⟨26826768384,35769024512,123429978112,124562440192⟩ piece0_3abbabbab = true :=
  by decide +kernel

@[expose] def plan0_3abbabba : Plan := .branch false plan0_3abbabbaa plan0_3abbabbab
theorem leaf0_3abbabba : check false plan0_3abbabba ⟨17884512256,35769024512,123429978112,124562440192⟩ piece0_3abbabba = true :=
  fork_pass (by decide +kernel) eq0_3abbabbaa eq0_3abbabbab leaf0_3abbabbaa leaf0_3abbabbab

@[expose] def piece0_3abbabbb : ℕ := eval% splitWord true true piece0_3abbabb
theorem eq0_3abbabbb : splitWord true true piece0_3abbabb = piece0_3abbabbb := by decide +kernel
@[expose] def piece0_3abbabbba : ℕ := eval% splitWord false false piece0_3abbabbb
theorem eq0_3abbabbba : splitWord false false piece0_3abbabbb = piece0_3abbabbba := by decide +kernel
@[expose] def plan0_3abbabbba : Plan := (.curve 2281)
theorem leaf0_3abbabbba : check false plan0_3abbabbba ⟨17884512256,26826768384,124562440192,125694902272⟩ piece0_3abbabbba = true :=
  by decide +kernel

@[expose] def piece0_3abbabbbb : ℕ := eval% splitWord false true piece0_3abbabbb
theorem eq0_3abbabbbb : splitWord false true piece0_3abbabbb = piece0_3abbabbbb := by decide +kernel
@[expose] def piece0_3abbabbbba : ℕ := eval% splitWord true false piece0_3abbabbbb
theorem eq0_3abbabbbba : splitWord true false piece0_3abbabbbb = piece0_3abbabbbba := by decide +kernel
@[expose] def piece0_3abbabbbbaa : ℕ := eval% splitWord false false piece0_3abbabbbba
theorem eq0_3abbabbbbaa : splitWord false false piece0_3abbabbbba = piece0_3abbabbbbaa := by decide +kernel
@[expose] def plan0_3abbabbbbaa : Plan := (.branch true (.branch false (.curve 3085) (.branch true (.curve 3231) (.curve 3264))) (.curve 3012))
theorem leaf0_3abbabbbbaa : check false plan0_3abbabbbbaa ⟨26826768384,31297896448,124562440192,125128671232⟩ piece0_3abbabbbbaa = true :=
  by decide +kernel

@[expose] def piece0_3abbabbbbab : ℕ := eval% splitWord false true piece0_3abbabbbba
theorem eq0_3abbabbbbab : splitWord false true piece0_3abbabbbba = piece0_3abbabbbbab := by decide +kernel
@[expose] def plan0_3abbabbbbab : Plan := (.branch true (.curve 2973) (.branch false (.branch true (.curve 3227) (.curve 3259)) (.curve 3189)))
theorem leaf0_3abbabbbbab : check false plan0_3abbabbbbab ⟨31297896448,35769024512,124562440192,125128671232⟩ piece0_3abbabbbbab = true :=
  by decide +kernel

@[expose] def plan0_3abbabbbba : Plan := .branch false plan0_3abbabbbbaa plan0_3abbabbbbab
theorem leaf0_3abbabbbba : check false plan0_3abbabbbba ⟨26826768384,35769024512,124562440192,125128671232⟩ piece0_3abbabbbba = true :=
  fork_pass (by decide +kernel) eq0_3abbabbbbaa eq0_3abbabbbbab leaf0_3abbabbbbaa leaf0_3abbabbbbab

@[expose] def piece0_3abbabbbbb : ℕ := eval% splitWord true true piece0_3abbabbbb
theorem eq0_3abbabbbbb : splitWord true true piece0_3abbabbbb = piece0_3abbabbbbb := by decide +kernel
@[expose] def plan0_3abbabbbbb : Plan := (.branch false (.curve 2766) (.branch true (.curve 2987) (.curve 3065)))
theorem leaf0_3abbabbbbb : check false plan0_3abbabbbbb ⟨26826768384,35769024512,125128671232,125694902272⟩ piece0_3abbabbbbb = true :=
  by decide +kernel

@[expose] def plan0_3abbabbbb : Plan := .branch true plan0_3abbabbbba plan0_3abbabbbbb
theorem leaf0_3abbabbbb : check false plan0_3abbabbbb ⟨26826768384,35769024512,124562440192,125694902272⟩ piece0_3abbabbbb = true :=
  fork_pass (by decide +kernel) eq0_3abbabbbba eq0_3abbabbbbb leaf0_3abbabbbba leaf0_3abbabbbbb

@[expose] def plan0_3abbabbb : Plan := .branch false plan0_3abbabbba plan0_3abbabbbb
theorem leaf0_3abbabbb : check false plan0_3abbabbb ⟨17884512256,35769024512,124562440192,125694902272⟩ piece0_3abbabbb = true :=
  fork_pass (by decide +kernel) eq0_3abbabbba eq0_3abbabbbb leaf0_3abbabbba leaf0_3abbabbbb

@[expose] def plan0_3abbabb : Plan := .branch true plan0_3abbabba plan0_3abbabbb
theorem leaf0_3abbabb : check false plan0_3abbabb ⟨17884512256,35769024512,123429978112,125694902272⟩ piece0_3abbabb = true :=
  fork_pass (by decide +kernel) eq0_3abbabba eq0_3abbabbb leaf0_3abbabba leaf0_3abbabbb

@[expose] def plan0_3abbab : Plan := .branch false plan0_3abbaba plan0_3abbabb
theorem leaf0_3abbab : check false plan0_3abbab ⟨0,35769024512,123429978112,125694902272⟩ piece0_3abbab = true :=
  fork_pass (by decide +kernel) eq0_3abbaba eq0_3abbabb leaf0_3abbaba leaf0_3abbabb

@[expose] def plan0_3abba : Plan := .branch true plan0_3abbaa plan0_3abbab
theorem leaf0_3abba : check false plan0_3abba ⟨0,35769024512,121165053952,125694902272⟩ piece0_3abba = true :=
  fork_pass (by decide +kernel) eq0_3abbaa eq0_3abbab leaf0_3abbaa leaf0_3abbab

end FormalChemResearch.PerdewSunFx.D128.Replay
