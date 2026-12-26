module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F115
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F115
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece16_0a : ℕ := eval% splitWord true false base16_0
theorem eq16_0a : splitWord true false base16_0 = piece16_0a := by decide +kernel
@[expose] def piece16_0aa : ℕ := eval% splitWord true false piece16_0a
theorem eq16_0aa : splitWord true false piece16_0a = piece16_0aa := by decide +kernel
@[expose] def piece16_0aaa : ℕ := eval% splitWord true false piece16_0aa
theorem eq16_0aaa : splitWord true false piece16_0aa = piece16_0aaa := by decide +kernel
@[expose] def piece16_0aaaa : ℕ := eval% splitWord true false piece16_0aaa
theorem eq16_0aaaa : splitWord true false piece16_0aaa = piece16_0aaaa := by decide +kernel
@[expose] def piece16_0aaaaa : ℕ := eval% splitWord true false piece16_0aaaa
theorem eq16_0aaaaa : splitWord true false piece16_0aaaa = piece16_0aaaaa := by decide +kernel
@[expose] def piece16_0aaaaaa : ℕ := eval% splitWord true false piece16_0aaaaa
theorem eq16_0aaaaaa : splitWord true false piece16_0aaaaa = piece16_0aaaaaa := by decide +kernel
@[expose] def piece16_0aaaaaaa : ℕ := eval% splitWord true false piece16_0aaaaaa
theorem eq16_0aaaaaaa : splitWord true false piece16_0aaaaaa = piece16_0aaaaaaa := by decide +kernel
@[expose] def plan16_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 24224668835507864)) (.pay 32640932681920345)) (.pay 21560775992721063)) (.pay 41635196989708817)) (.pay 52450639169701938)) (.pay 96549579066649818))
theorem leaf16_0aaaaaaa : check false plan16_0aaaaaaa ⟨949187772416,983346184192,0,279445504⟩ piece16_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece16_0aaaaaab : ℕ := eval% splitWord true true piece16_0aaaaaa
theorem eq16_0aaaaaab : splitWord true true piece16_0aaaaaa = piece16_0aaaaaab := by decide +kernel
@[expose] def plan16_0aaaaaab : Plan := (.pay 188228168978945896)
theorem leaf16_0aaaaaab : check false plan16_0aaaaaab ⟨949187772416,983346184192,279445504,558891008⟩ piece16_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan16_0aaaaaa : Plan := .branch true plan16_0aaaaaaa plan16_0aaaaaab
theorem leaf16_0aaaaaa : check false plan16_0aaaaaa ⟨949187772416,983346184192,0,558891008⟩ piece16_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq16_0aaaaaaa eq16_0aaaaaab leaf16_0aaaaaaa leaf16_0aaaaaab

@[expose] def piece16_0aaaaab : ℕ := eval% splitWord true true piece16_0aaaaa
theorem eq16_0aaaaab : splitWord true true piece16_0aaaaa = piece16_0aaaaab := by decide +kernel
@[expose] def plan16_0aaaaab : Plan := (.pay 356000761523530780)
theorem leaf16_0aaaaab : check false plan16_0aaaaab ⟨949187772416,983346184192,558891008,1117782016⟩ piece16_0aaaaab = true :=
  by decide +kernel

@[expose] def plan16_0aaaaa : Plan := .branch true plan16_0aaaaaa plan16_0aaaaab
theorem leaf16_0aaaaa : check false plan16_0aaaaa ⟨949187772416,983346184192,0,1117782016⟩ piece16_0aaaaa = true :=
  fork_pass (by decide +kernel) eq16_0aaaaaa eq16_0aaaaab leaf16_0aaaaaa leaf16_0aaaaab

@[expose] def piece16_0aaaab : ℕ := eval% splitWord true true piece16_0aaaa
theorem eq16_0aaaab : splitWord true true piece16_0aaaa = piece16_0aaaab := by decide +kernel
@[expose] def plan16_0aaaab : Plan := (.pay 574476941899561218)
theorem leaf16_0aaaab : check false plan16_0aaaab ⟨949187772416,983346184192,1117782016,2235564032⟩ piece16_0aaaab = true :=
  by decide +kernel

@[expose] def plan16_0aaaa : Plan := .branch true plan16_0aaaaa plan16_0aaaab
theorem leaf16_0aaaa : check false plan16_0aaaa ⟨949187772416,983346184192,0,2235564032⟩ piece16_0aaaa = true :=
  fork_pass (by decide +kernel) eq16_0aaaaa eq16_0aaaab leaf16_0aaaaa leaf16_0aaaab

@[expose] def piece16_0aaab : ℕ := eval% splitWord true true piece16_0aaa
theorem eq16_0aaab : splitWord true true piece16_0aaa = piece16_0aaab := by decide +kernel
@[expose] def plan16_0aaab : Plan := (.pay 258572226753934631)
theorem leaf16_0aaab : check false plan16_0aaab ⟨949187772416,983346184192,2235564032,4471128064⟩ piece16_0aaab = true :=
  by decide +kernel

@[expose] def plan16_0aaa : Plan := .branch true plan16_0aaaa plan16_0aaab
theorem leaf16_0aaa : check false plan16_0aaa ⟨949187772416,983346184192,0,4471128064⟩ piece16_0aaa = true :=
  fork_pass (by decide +kernel) eq16_0aaaa eq16_0aaab leaf16_0aaaa leaf16_0aaab

@[expose] def piece16_0aab : ℕ := eval% splitWord true true piece16_0aa
theorem eq16_0aab : splitWord true true piece16_0aa = piece16_0aab := by decide +kernel
@[expose] def plan16_0aab : Plan := (.pay 7750362004293658)
theorem leaf16_0aab : check false plan16_0aab ⟨949187772416,983346184192,4471128064,8942256128⟩ piece16_0aab = true :=
  by decide +kernel

@[expose] def plan16_0aa : Plan := .branch true plan16_0aaa plan16_0aab
theorem leaf16_0aa : check false plan16_0aa ⟨949187772416,983346184192,0,8942256128⟩ piece16_0aa = true :=
  fork_pass (by decide +kernel) eq16_0aaa eq16_0aab leaf16_0aaa leaf16_0aab

@[expose] def piece16_0ab : ℕ := eval% splitWord true true piece16_0a
theorem eq16_0ab : splitWord true true piece16_0a = piece16_0ab := by decide +kernel
@[expose] def plan16_0ab : Plan := (.pay 220673719126986)
theorem leaf16_0ab : check false plan16_0ab ⟨949187772416,983346184192,8942256128,17884512256⟩ piece16_0ab = true :=
  by decide +kernel

@[expose] def plan16_0a : Plan := .branch true plan16_0aa plan16_0ab
theorem leaf16_0a : check false plan16_0a ⟨949187772416,983346184192,0,17884512256⟩ piece16_0a = true :=
  fork_pass (by decide +kernel) eq16_0aa eq16_0ab leaf16_0aa leaf16_0ab

@[expose] def piece16_0b : ℕ := eval% splitWord true true base16_0
theorem eq16_0b : splitWord true true base16_0 = piece16_0b := by decide +kernel
@[expose] def piece16_0ba : ℕ := eval% splitWord true false piece16_0b
theorem eq16_0ba : splitWord true false piece16_0b = piece16_0ba := by decide +kernel
@[expose] def plan16_0ba : Plan := (.curve 544)
theorem leaf16_0ba : check false plan16_0ba ⟨949187772416,983346184192,17884512256,26826768384⟩ piece16_0ba = true :=
  by decide +kernel

@[expose] def piece16_0bb : ℕ := eval% splitWord true true piece16_0b
theorem eq16_0bb : splitWord true true piece16_0b = piece16_0bb := by decide +kernel
@[expose] def piece16_0bba : ℕ := eval% splitWord true false piece16_0bb
theorem eq16_0bba : splitWord true false piece16_0bb = piece16_0bba := by decide +kernel
@[expose] def piece16_0bbaa : ℕ := eval% splitWord false false piece16_0bba
theorem eq16_0bbaa : splitWord false false piece16_0bba = piece16_0bbaa := by decide +kernel
@[expose] def plan16_0bbaa : Plan := (.branch true (.branch false (.curve 1580) (.curve 1648)) (.branch false (.curve 1614) (.branch true (.curve 2124) (.branch false (.curve 2279) (.curve 2368)))))
theorem leaf16_0bbaa : check false plan16_0bbaa ⟨949187772416,966266978304,26826768384,31297896448⟩ piece16_0bbaa = true :=
  by decide +kernel

@[expose] def piece16_0bbab : ℕ := eval% splitWord false true piece16_0bba
theorem eq16_0bbab : splitWord false true piece16_0bba = piece16_0bbab := by decide +kernel
@[expose] def piece16_0bbaba : ℕ := eval% splitWord true false piece16_0bbab
theorem eq16_0bbaba : splitWord true false piece16_0bbab = piece16_0bbaba := by decide +kernel
@[expose] def plan16_0bbaba : Plan := (.curve 1463)
theorem leaf16_0bbaba : check false plan16_0bbaba ⟨966266978304,983346184192,26826768384,29062332416⟩ piece16_0bbaba = true :=
  by decide +kernel

@[expose] def piece16_0bbabb : ℕ := eval% splitWord true true piece16_0bbab
theorem eq16_0bbabb : splitWord true true piece16_0bbab = piece16_0bbabb := by decide +kernel
@[expose] def piece16_0bbabba : ℕ := eval% splitWord false false piece16_0bbabb
theorem eq16_0bbabba : splitWord false false piece16_0bbabb = piece16_0bbabba := by decide +kernel
@[expose] def plan16_0bbabba : Plan := (.branch true (.curve 2097) (.branch false (.curve 2262) (.curve 2351)))
theorem leaf16_0bbabba : check false plan16_0bbabba ⟨966266978304,974806581248,29062332416,31297896448⟩ piece16_0bbabba = true :=
  by decide +kernel

@[expose] def piece16_0bbabbb : ℕ := eval% splitWord false true piece16_0bbabb
theorem eq16_0bbabbb : splitWord false true piece16_0bbabb = piece16_0bbabbb := by decide +kernel
@[expose] def piece16_0bbabbba : ℕ := eval% splitWord true false piece16_0bbabbb
theorem eq16_0bbabbba : splitWord true false piece16_0bbabbb = piece16_0bbabbba := by decide +kernel
@[expose] def plan16_0bbabbba : Plan := (.branch false (.curve 2252) (.branch true (.curve 2629) (.curve 2693)))
theorem leaf16_0bbabbba : check false plan16_0bbabbba ⟨974806581248,983346184192,29062332416,30180114432⟩ piece16_0bbabbba = true :=
  by decide +kernel

@[expose] def piece16_0bbabbbb : ℕ := eval% splitWord true true piece16_0bbabbb
theorem eq16_0bbabbbb : splitWord true true piece16_0bbabbb = piece16_0bbabbbb := by decide +kernel
@[expose] def plan16_0bbabbbb : Plan := (.branch false (.branch true (.curve 2612) (.curve 2681)) (.branch true (.branch false (.curve 2738) (.curve 2797)) (.curve 2706)))
theorem leaf16_0bbabbbb : check false plan16_0bbabbbb ⟨974806581248,983346184192,30180114432,31297896448⟩ piece16_0bbabbbb = true :=
  by decide +kernel

@[expose] def plan16_0bbabbb : Plan := .branch true plan16_0bbabbba plan16_0bbabbbb
theorem leaf16_0bbabbb : check false plan16_0bbabbb ⟨974806581248,983346184192,29062332416,31297896448⟩ piece16_0bbabbb = true :=
  fork_pass (by decide +kernel) eq16_0bbabbba eq16_0bbabbbb leaf16_0bbabbba leaf16_0bbabbbb

@[expose] def plan16_0bbabb : Plan := .branch false plan16_0bbabba plan16_0bbabbb
theorem leaf16_0bbabb : check false plan16_0bbabb ⟨966266978304,983346184192,29062332416,31297896448⟩ piece16_0bbabb = true :=
  fork_pass (by decide +kernel) eq16_0bbabba eq16_0bbabbb leaf16_0bbabba leaf16_0bbabbb

@[expose] def plan16_0bbab : Plan := .branch true plan16_0bbaba plan16_0bbabb
theorem leaf16_0bbab : check false plan16_0bbab ⟨966266978304,983346184192,26826768384,31297896448⟩ piece16_0bbab = true :=
  fork_pass (by decide +kernel) eq16_0bbaba eq16_0bbabb leaf16_0bbaba leaf16_0bbabb

@[expose] def plan16_0bba : Plan := .branch false plan16_0bbaa plan16_0bbab
theorem leaf16_0bba : check false plan16_0bba ⟨949187772416,983346184192,26826768384,31297896448⟩ piece16_0bba = true :=
  fork_pass (by decide +kernel) eq16_0bbaa eq16_0bbab leaf16_0bbaa leaf16_0bbab

@[expose] def piece16_0bbb : ℕ := eval% splitWord true true piece16_0bb
theorem eq16_0bbb : splitWord true true piece16_0bb = piece16_0bbb := by decide +kernel
@[expose] def piece16_0bbba : ℕ := eval% splitWord false false piece16_0bbb
theorem eq16_0bbba : splitWord false false piece16_0bbb = piece16_0bbba := by decide +kernel
@[expose] def piece16_0bbbaa : ℕ := eval% splitWord true false piece16_0bbba
theorem eq16_0bbbaa : splitWord true false piece16_0bbba = piece16_0bbbaa := by decide +kernel
@[expose] def plan16_0bbbaa : Plan := (.branch false (.branch true (.curve 2076) (.curve 2151)) (.branch true (.branch false (.curve 2240) (.curve 2315)) (.branch false (.curve 2271) (.curve 2362))))
theorem leaf16_0bbbaa : check false plan16_0bbbaa ⟨949187772416,966266978304,31297896448,33533460480⟩ piece16_0bbbaa = true :=
  by decide +kernel

@[expose] def piece16_0bbbab : ℕ := eval% splitWord true true piece16_0bbba
theorem eq16_0bbbab : splitWord true true piece16_0bbba = piece16_0bbbab := by decide +kernel
@[expose] def plan16_0bbbab : Plan := (.branch false (.branch true (.curve 2092) (.curve 2170)) (.branch true (.curve 2126) (.branch false (.curve 2283) (.curve 2372))))
theorem leaf16_0bbbab : check false plan16_0bbbab ⟨949187772416,966266978304,33533460480,35769024512⟩ piece16_0bbbab = true :=
  by decide +kernel

@[expose] def plan16_0bbba : Plan := .branch true plan16_0bbbaa plan16_0bbbab
theorem leaf16_0bbba : check false plan16_0bbba ⟨949187772416,966266978304,31297896448,35769024512⟩ piece16_0bbba = true :=
  fork_pass (by decide +kernel) eq16_0bbbaa eq16_0bbbab leaf16_0bbbaa leaf16_0bbbab

@[expose] def piece16_0bbbb : ℕ := eval% splitWord false true piece16_0bbb
theorem eq16_0bbbb : splitWord false true piece16_0bbb = piece16_0bbbb := by decide +kernel
@[expose] def piece16_0bbbba : ℕ := eval% splitWord false false piece16_0bbbb
theorem eq16_0bbbba : splitWord false false piece16_0bbbb = piece16_0bbbba := by decide +kernel
@[expose] def piece16_0bbbbaa : ℕ := eval% splitWord true false piece16_0bbbba
theorem eq16_0bbbbaa : splitWord true false piece16_0bbbba = piece16_0bbbbaa := by decide +kernel
@[expose] def piece16_0bbbbaaa : ℕ := eval% splitWord true false piece16_0bbbbaa
theorem eq16_0bbbbaaa : splitWord true false piece16_0bbbbaa = piece16_0bbbbaaa := by decide +kernel
@[expose] def plan16_0bbbbaaa : Plan := (.branch false (.curve 2253) (.branch true (.curve 2630) (.branch false (.curve 2761) (.curve 2826))))
theorem leaf16_0bbbbaaa : check false plan16_0bbbbaaa ⟨966266978304,974806581248,31297896448,32415678464⟩ piece16_0bbbbaaa = true :=
  by decide +kernel

@[expose] def piece16_0bbbbaab : ℕ := eval% splitWord true true piece16_0bbbbaa
theorem eq16_0bbbbaab : splitWord true true piece16_0bbbbaa = piece16_0bbbbaab := by decide +kernel
@[expose] def plan16_0bbbbaab : Plan := (.branch false (.branch true (.curve 2613) (.curve 2682)) (.branch true (.branch false (.branch true (.curve 2937) (.curve 3013)) (.curve 2799)) (.curve 2707)))
theorem leaf16_0bbbbaab : check false plan16_0bbbbaab ⟨966266978304,974806581248,32415678464,33533460480⟩ piece16_0bbbbaab = true :=
  by decide +kernel

@[expose] def plan16_0bbbbaa : Plan := .branch true plan16_0bbbbaaa plan16_0bbbbaab
theorem leaf16_0bbbbaa : check false plan16_0bbbbaa ⟨966266978304,974806581248,31297896448,33533460480⟩ piece16_0bbbbaa = true :=
  fork_pass (by decide +kernel) eq16_0bbbbaaa eq16_0bbbbaab leaf16_0bbbbaaa leaf16_0bbbbaab

@[expose] def piece16_0bbbbab : ℕ := eval% splitWord true true piece16_0bbbba
theorem eq16_0bbbbab : splitWord true true piece16_0bbbba = piece16_0bbbbab := by decide +kernel
@[expose] def plan16_0bbbbab : Plan := (.curve 1801)
theorem leaf16_0bbbbab : check false plan16_0bbbbab ⟨966266978304,974806581248,33533460480,35769024512⟩ piece16_0bbbbab = true :=
  by decide +kernel

@[expose] def plan16_0bbbba : Plan := .branch true plan16_0bbbbaa plan16_0bbbbab
theorem leaf16_0bbbba : check false plan16_0bbbba ⟨966266978304,974806581248,31297896448,35769024512⟩ piece16_0bbbba = true :=
  fork_pass (by decide +kernel) eq16_0bbbbaa eq16_0bbbbab leaf16_0bbbbaa leaf16_0bbbbab

@[expose] def piece16_0bbbbb : ℕ := eval% splitWord false true piece16_0bbbb
theorem eq16_0bbbbb : splitWord false true piece16_0bbbb = piece16_0bbbbb := by decide +kernel
@[expose] def plan16_0bbbbb : Plan := (.branch true (.branch false (.branch true (.branch true (.branch false (.curve 2740) (.curve 2800)) (.curve 2708)) (.curve 2438)) (.curve 1997)) (.branch false (.curve 1963) (.curve 2048)))
theorem leaf16_0bbbbb : check false plan16_0bbbbb ⟨974806581248,983346184192,31297896448,35769024512⟩ piece16_0bbbbb = true :=
  by decide +kernel

@[expose] def plan16_0bbbb : Plan := .branch false plan16_0bbbba plan16_0bbbbb
theorem leaf16_0bbbb : check false plan16_0bbbb ⟨966266978304,983346184192,31297896448,35769024512⟩ piece16_0bbbb = true :=
  fork_pass (by decide +kernel) eq16_0bbbba eq16_0bbbbb leaf16_0bbbba leaf16_0bbbbb

@[expose] def plan16_0bbb : Plan := .branch false plan16_0bbba plan16_0bbbb
theorem leaf16_0bbb : check false plan16_0bbb ⟨949187772416,983346184192,31297896448,35769024512⟩ piece16_0bbb = true :=
  fork_pass (by decide +kernel) eq16_0bbba eq16_0bbbb leaf16_0bbba leaf16_0bbbb

@[expose] def plan16_0bb : Plan := .branch true plan16_0bba plan16_0bbb
theorem leaf16_0bb : check false plan16_0bb ⟨949187772416,983346184192,26826768384,35769024512⟩ piece16_0bb = true :=
  fork_pass (by decide +kernel) eq16_0bba eq16_0bbb leaf16_0bba leaf16_0bbb

@[expose] def plan16_0b : Plan := .branch true plan16_0ba plan16_0bb
theorem leaf16_0b : check false plan16_0b ⟨949187772416,983346184192,17884512256,35769024512⟩ piece16_0b = true :=
  fork_pass (by decide +kernel) eq16_0ba eq16_0bb leaf16_0ba leaf16_0bb

@[expose] def plan16_0 : Plan := .branch true plan16_0a plan16_0b
theorem leaf16_0 : check false plan16_0 ⟨949187772416,983346184192,0,35769024512⟩ base16_0 = true :=
  fork_pass (by decide +kernel) eq16_0a eq16_0b leaf16_0a leaf16_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
