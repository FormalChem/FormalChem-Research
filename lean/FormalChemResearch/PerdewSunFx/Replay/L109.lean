module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F066
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F066
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece8_0a : ℕ := eval% splitWord true false base8_0
theorem eq8_0a : splitWord true false base8_0 = piece8_0a := by decide +kernel
@[expose] def piece8_0aa : ℕ := eval% splitWord true false piece8_0a
theorem eq8_0aa : splitWord true false piece8_0a = piece8_0aa := by decide +kernel
@[expose] def piece8_0aaa : ℕ := eval% splitWord true false piece8_0aa
theorem eq8_0aaa : splitWord true false piece8_0aa = piece8_0aaa := by decide +kernel
@[expose] def piece8_0aaaa : ℕ := eval% splitWord true false piece8_0aaa
theorem eq8_0aaaa : splitWord true false piece8_0aaa = piece8_0aaaa := by decide +kernel
@[expose] def piece8_0aaaaa : ℕ := eval% splitWord true false piece8_0aaaa
theorem eq8_0aaaaa : splitWord true false piece8_0aaaa = piece8_0aaaaa := by decide +kernel
@[expose] def piece8_0aaaaaa : ℕ := eval% splitWord true false piece8_0aaaaa
theorem eq8_0aaaaaa : splitWord true false piece8_0aaaaa = piece8_0aaaaaa := by decide +kernel
@[expose] def piece8_0aaaaaaa : ℕ := eval% splitWord true false piece8_0aaaaaa
theorem eq8_0aaaaaaa : splitWord true false piece8_0aaaaaa = piece8_0aaaaaaa := by decide +kernel
@[expose] def plan8_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 215481870671042)) (.pay 373881802354585)) (.pay 681789293410826)) (.pay 918695157657530)) (.pay 607019437626471)) (.pay 1172026809063005))
theorem leaf8_0aaaaaaa : check false plan8_0aaaaaaa ⟨547071459328,607939198976,0,279445504⟩ piece8_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece8_0aaaaaab : ℕ := eval% splitWord true true piece8_0aaaaaa
theorem eq8_0aaaaaab : splitWord true true piece8_0aaaaaa = piece8_0aaaaaab := by decide +kernel
@[expose] def plan8_0aaaaaab : Plan := (.pay 1928830529361752)
theorem leaf8_0aaaaaab : check false plan8_0aaaaaab ⟨547071459328,607939198976,279445504,558891008⟩ piece8_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan8_0aaaaaa : Plan := .branch true plan8_0aaaaaaa plan8_0aaaaaab
theorem leaf8_0aaaaaa : check false plan8_0aaaaaa ⟨547071459328,607939198976,0,558891008⟩ piece8_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq8_0aaaaaaa eq8_0aaaaaab leaf8_0aaaaaaa leaf8_0aaaaaab

@[expose] def piece8_0aaaaab : ℕ := eval% splitWord true true piece8_0aaaaa
theorem eq8_0aaaaab : splitWord true true piece8_0aaaaa = piece8_0aaaaab := by decide +kernel
@[expose] def plan8_0aaaaab : Plan := (.pay 2717984306911660)
theorem leaf8_0aaaaab : check false plan8_0aaaaab ⟨547071459328,607939198976,558891008,1117782016⟩ piece8_0aaaaab = true :=
  by decide +kernel

@[expose] def plan8_0aaaaa : Plan := .branch true plan8_0aaaaaa plan8_0aaaaab
theorem leaf8_0aaaaa : check false plan8_0aaaaa ⟨547071459328,607939198976,0,1117782016⟩ piece8_0aaaaa = true :=
  fork_pass (by decide +kernel) eq8_0aaaaaa eq8_0aaaaab leaf8_0aaaaaa leaf8_0aaaaab

@[expose] def piece8_0aaaab : ℕ := eval% splitWord true true piece8_0aaaa
theorem eq8_0aaaab : splitWord true true piece8_0aaaa = piece8_0aaaab := by decide +kernel
@[expose] def plan8_0aaaab : Plan := (.pay 5299060212055932)
theorem leaf8_0aaaab : check false plan8_0aaaab ⟨547071459328,607939198976,1117782016,2235564032⟩ piece8_0aaaab = true :=
  by decide +kernel

@[expose] def plan8_0aaaa : Plan := .branch true plan8_0aaaaa plan8_0aaaab
theorem leaf8_0aaaa : check false plan8_0aaaa ⟨547071459328,607939198976,0,2235564032⟩ piece8_0aaaa = true :=
  fork_pass (by decide +kernel) eq8_0aaaaa eq8_0aaaab leaf8_0aaaaa leaf8_0aaaab

@[expose] def piece8_0aaab : ℕ := eval% splitWord true true piece8_0aaa
theorem eq8_0aaab : splitWord true true piece8_0aaa = piece8_0aaab := by decide +kernel
@[expose] def plan8_0aaab : Plan := (.pay 13337693750301512)
theorem leaf8_0aaab : check false plan8_0aaab ⟨547071459328,607939198976,2235564032,4471128064⟩ piece8_0aaab = true :=
  by decide +kernel

@[expose] def plan8_0aaa : Plan := .branch true plan8_0aaaa plan8_0aaab
theorem leaf8_0aaa : check false plan8_0aaa ⟨547071459328,607939198976,0,4471128064⟩ piece8_0aaa = true :=
  fork_pass (by decide +kernel) eq8_0aaaa eq8_0aaab leaf8_0aaaa leaf8_0aaab

@[expose] def piece8_0aab : ℕ := eval% splitWord true true piece8_0aa
theorem eq8_0aab : splitWord true true piece8_0aa = piece8_0aab := by decide +kernel
@[expose] def plan8_0aab : Plan := (.pay 16173056440741098)
theorem leaf8_0aab : check false plan8_0aab ⟨547071459328,607939198976,4471128064,8942256128⟩ piece8_0aab = true :=
  by decide +kernel

@[expose] def plan8_0aa : Plan := .branch true plan8_0aaa plan8_0aab
theorem leaf8_0aa : check false plan8_0aa ⟨547071459328,607939198976,0,8942256128⟩ piece8_0aa = true :=
  fork_pass (by decide +kernel) eq8_0aaa eq8_0aab leaf8_0aaa leaf8_0aab

@[expose] def piece8_0ab : ℕ := eval% splitWord true true piece8_0a
theorem eq8_0ab : splitWord true true piece8_0a = piece8_0ab := by decide +kernel
@[expose] def plan8_0ab : Plan := (.pay 7934416386391141)
theorem leaf8_0ab : check false plan8_0ab ⟨547071459328,607939198976,8942256128,17884512256⟩ piece8_0ab = true :=
  by decide +kernel

@[expose] def plan8_0a : Plan := .branch true plan8_0aa plan8_0ab
theorem leaf8_0a : check false plan8_0a ⟨547071459328,607939198976,0,17884512256⟩ piece8_0a = true :=
  fork_pass (by decide +kernel) eq8_0aa eq8_0ab leaf8_0aa leaf8_0ab

@[expose] def piece8_0b : ℕ := eval% splitWord true true base8_0
theorem eq8_0b : splitWord true true base8_0 = piece8_0b := by decide +kernel
@[expose] def piece8_0ba : ℕ := eval% splitWord true false piece8_0b
theorem eq8_0ba : splitWord true false piece8_0b = piece8_0ba := by decide +kernel
@[expose] def plan8_0ba : Plan := (.curve 536)
theorem leaf8_0ba : check false plan8_0ba ⟨547071459328,607939198976,17884512256,26826768384⟩ piece8_0ba = true :=
  by decide +kernel

@[expose] def piece8_0bb : ℕ := eval% splitWord true true piece8_0b
theorem eq8_0bb : splitWord true true piece8_0b = piece8_0bb := by decide +kernel
@[expose] def piece8_0bba : ℕ := eval% splitWord true false piece8_0bb
theorem eq8_0bba : splitWord true false piece8_0bb = piece8_0bba := by decide +kernel
@[expose] def piece8_0bbaa : ℕ := eval% splitWord true false piece8_0bba
theorem eq8_0bbaa : splitWord true false piece8_0bba = piece8_0bbaa := by decide +kernel
@[expose] def piece8_0bbaaa : ℕ := eval% splitWord false false piece8_0bbaa
theorem eq8_0bbaaa : splitWord false false piece8_0bbaa = piece8_0bbaaa := by decide +kernel
@[expose] def plan8_0bbaaa : Plan := (.branch true (.curve 1723) (.curve 1820))
theorem leaf8_0bbaaa : check false plan8_0bbaaa ⟨547071459328,577505329152,26826768384,29062332416⟩ piece8_0bbaaa = true :=
  by decide +kernel

@[expose] def piece8_0bbaab : ℕ := eval% splitWord false true piece8_0bbaa
theorem eq8_0bbaab : splitWord false true piece8_0bbaa = piece8_0bbaab := by decide +kernel
@[expose] def piece8_0bbaaba : ℕ := eval% splitWord true false piece8_0bbaab
theorem eq8_0bbaaba : splitWord true false piece8_0bbaab = piece8_0bbaaba := by decide +kernel
@[expose] def plan8_0bbaaba : Plan := (.branch false (.curve 1932) (.curve 2010))
theorem leaf8_0bbaaba : check false plan8_0bbaaba ⟨577505329152,607939198976,26826768384,27944550400⟩ piece8_0bbaaba = true :=
  by decide +kernel

@[expose] def piece8_0bbaabb : ℕ := eval% splitWord true true piece8_0bbaab
theorem eq8_0bbaabb : splitWord true true piece8_0bbaab = piece8_0bbaabb := by decide +kernel
@[expose] def piece8_0bbaabba : ℕ := eval% splitWord false false piece8_0bbaabb
theorem eq8_0bbaabba : splitWord false false piece8_0bbaabb = piece8_0bbaabba := by decide +kernel
@[expose] def piece8_0bbaabbaa : ℕ := eval% splitWord true false piece8_0bbaabba
theorem eq8_0bbaabbaa : splitWord true false piece8_0bbaabba = piece8_0bbaabbaa := by decide +kernel
@[expose] def plan8_0bbaabbaa : Plan := (.branch false (.curve 2498) (.branch true (.curve 2852) (.branch false (.curve 2902) (.branch true (.curve 3196) (.curve 3199)))))
theorem leaf8_0bbaabbaa : check false plan8_0bbaabbaa ⟨577505329152,592722264064,27944550400,28503441408⟩ piece8_0bbaabbaa = true :=
  by decide +kernel

@[expose] def piece8_0bbaabbab : ℕ := eval% splitWord true true piece8_0bbaabba
theorem eq8_0bbaabbab : splitWord true true piece8_0bbaabba = piece8_0bbaabbab := by decide +kernel
@[expose] def plan8_0bbaabbab : Plan := (.branch false (.curve 2514) (.branch true (.branch false (.curve 2896) (.curve 2910)) (.curve 2879)))
theorem leaf8_0bbaabbab : check false plan8_0bbaabbab ⟨577505329152,592722264064,28503441408,29062332416⟩ piece8_0bbaabbab = true :=
  by decide +kernel

@[expose] def plan8_0bbaabba : Plan := .branch true plan8_0bbaabbaa plan8_0bbaabbab
theorem leaf8_0bbaabba : check false plan8_0bbaabba ⟨577505329152,592722264064,27944550400,29062332416⟩ piece8_0bbaabba = true :=
  fork_pass (by decide +kernel) eq8_0bbaabbaa eq8_0bbaabbab leaf8_0bbaabbaa leaf8_0bbaabbab

@[expose] def piece8_0bbaabbb : ℕ := eval% splitWord false true piece8_0bbaabb
theorem eq8_0bbaabbb : splitWord false true piece8_0bbaabb = piece8_0bbaabbb := by decide +kernel
@[expose] def plan8_0bbaabbb : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 2893) (.curve 2908)) (.curve 2867)) (.curve 2549)) (.curve 2477))
theorem leaf8_0bbaabbb : check false plan8_0bbaabbb ⟨592722264064,607939198976,27944550400,29062332416⟩ piece8_0bbaabbb = true :=
  by decide +kernel

@[expose] def plan8_0bbaabb : Plan := .branch false plan8_0bbaabba plan8_0bbaabbb
theorem leaf8_0bbaabb : check false plan8_0bbaabb ⟨577505329152,607939198976,27944550400,29062332416⟩ piece8_0bbaabb = true :=
  fork_pass (by decide +kernel) eq8_0bbaabba eq8_0bbaabbb leaf8_0bbaabba leaf8_0bbaabbb

@[expose] def plan8_0bbaab : Plan := .branch true plan8_0bbaaba plan8_0bbaabb
theorem leaf8_0bbaab : check false plan8_0bbaab ⟨577505329152,607939198976,26826768384,29062332416⟩ piece8_0bbaab = true :=
  fork_pass (by decide +kernel) eq8_0bbaaba eq8_0bbaabb leaf8_0bbaaba leaf8_0bbaabb

@[expose] def plan8_0bbaa : Plan := .branch false plan8_0bbaaa plan8_0bbaab
theorem leaf8_0bbaa : check false plan8_0bbaa ⟨547071459328,607939198976,26826768384,29062332416⟩ piece8_0bbaa = true :=
  fork_pass (by decide +kernel) eq8_0bbaaa eq8_0bbaab leaf8_0bbaaa leaf8_0bbaab

@[expose] def piece8_0bbab : ℕ := eval% splitWord true true piece8_0bba
theorem eq8_0bbab : splitWord true true piece8_0bba = piece8_0bbab := by decide +kernel
@[expose] def plan8_0bbab : Plan := (.curve 1170)
theorem leaf8_0bbab : check false plan8_0bbab ⟨547071459328,607939198976,29062332416,31297896448⟩ piece8_0bbab = true :=
  by decide +kernel

@[expose] def plan8_0bba : Plan := .branch true plan8_0bbaa plan8_0bbab
theorem leaf8_0bba : check false plan8_0bba ⟨547071459328,607939198976,26826768384,31297896448⟩ piece8_0bba = true :=
  fork_pass (by decide +kernel) eq8_0bbaa eq8_0bbab leaf8_0bbaa leaf8_0bbab

@[expose] def piece8_0bbb : ℕ := eval% splitWord true true piece8_0bb
theorem eq8_0bbb : splitWord true true piece8_0bb = piece8_0bbb := by decide +kernel
@[expose] def plan8_0bbb : Plan := (.curve 818)
theorem leaf8_0bbb : check false plan8_0bbb ⟨547071459328,607939198976,31297896448,35769024512⟩ piece8_0bbb = true :=
  by decide +kernel

@[expose] def plan8_0bb : Plan := .branch true plan8_0bba plan8_0bbb
theorem leaf8_0bb : check false plan8_0bb ⟨547071459328,607939198976,26826768384,35769024512⟩ piece8_0bb = true :=
  fork_pass (by decide +kernel) eq8_0bba eq8_0bbb leaf8_0bba leaf8_0bbb

@[expose] def plan8_0b : Plan := .branch true plan8_0ba plan8_0bb
theorem leaf8_0b : check false plan8_0b ⟨547071459328,607939198976,17884512256,35769024512⟩ piece8_0b = true :=
  fork_pass (by decide +kernel) eq8_0ba eq8_0bb leaf8_0ba leaf8_0bb

@[expose] def plan8_0 : Plan := .branch true plan8_0a plan8_0b
theorem leaf8_0 : check false plan8_0 ⟨547071459328,607939198976,0,35769024512⟩ base8_0 = true :=
  fork_pass (by decide +kernel) eq8_0a eq8_0b leaf8_0a leaf8_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
