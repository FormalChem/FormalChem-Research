module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F119
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F119
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece17_0a : ℕ := eval% splitWord true false base17_0
theorem eq17_0a : splitWord true false base17_0 = piece17_0a := by decide +kernel
@[expose] def piece17_0aa : ℕ := eval% splitWord true false piece17_0a
theorem eq17_0aa : splitWord true false piece17_0a = piece17_0aa := by decide +kernel
@[expose] def piece17_0aaa : ℕ := eval% splitWord true false piece17_0aa
theorem eq17_0aaa : splitWord true false piece17_0aa = piece17_0aaa := by decide +kernel
@[expose] def piece17_0aaaa : ℕ := eval% splitWord true false piece17_0aaa
theorem eq17_0aaaa : splitWord true false piece17_0aaa = piece17_0aaaa := by decide +kernel
@[expose] def piece17_0aaaaa : ℕ := eval% splitWord true false piece17_0aaaa
theorem eq17_0aaaaa : splitWord true false piece17_0aaaa = piece17_0aaaaa := by decide +kernel
@[expose] def piece17_0aaaaaa : ℕ := eval% splitWord true false piece17_0aaaaa
theorem eq17_0aaaaaa : splitWord true false piece17_0aaaaa = piece17_0aaaaaa := by decide +kernel
@[expose] def piece17_0aaaaaaa : ℕ := eval% splitWord true false piece17_0aaaaaa
theorem eq17_0aaaaaaa : splitWord true false piece17_0aaaaaa = piece17_0aaaaaaa := by decide +kernel
@[expose] def plan17_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 19154909485850564)) (.pay 25809811404066393)) (.pay 38555173390092619)) (.pay 68157880986802049)) (.pay 54181682141011334)) (.pay 238615117220626271))
theorem leaf17_0aaaaaaa : check false plan17_0aaaaaaa ⟨983346184192,1013343846400,0,279445504⟩ piece17_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece17_0aaaaaab : ℕ := eval% splitWord true true piece17_0aaaaaa
theorem eq17_0aaaaaab : splitWord true true piece17_0aaaaaa = piece17_0aaaaaab := by decide +kernel
@[expose] def plan17_0aaaaaab : Plan := (.pay 463269728977840374)
theorem leaf17_0aaaaaab : check false plan17_0aaaaaab ⟨983346184192,1013343846400,279445504,558891008⟩ piece17_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan17_0aaaaaa : Plan := .branch true plan17_0aaaaaaa plan17_0aaaaaab
theorem leaf17_0aaaaaa : check false plan17_0aaaaaa ⟨983346184192,1013343846400,0,558891008⟩ piece17_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq17_0aaaaaaa eq17_0aaaaaab leaf17_0aaaaaaa leaf17_0aaaaaab

@[expose] def piece17_0aaaaab : ℕ := eval% splitWord true true piece17_0aaaaa
theorem eq17_0aaaaab : splitWord true true piece17_0aaaaa = piece17_0aaaaab := by decide +kernel
@[expose] def plan17_0aaaaab : Plan := (.pay 841350163184063593)
theorem leaf17_0aaaaab : check false plan17_0aaaaab ⟨983346184192,1013343846400,558891008,1117782016⟩ piece17_0aaaaab = true :=
  by decide +kernel

@[expose] def plan17_0aaaaa : Plan := .branch true plan17_0aaaaaa plan17_0aaaaab
theorem leaf17_0aaaaa : check false plan17_0aaaaa ⟨983346184192,1013343846400,0,1117782016⟩ piece17_0aaaaa = true :=
  fork_pass (by decide +kernel) eq17_0aaaaaa eq17_0aaaaab leaf17_0aaaaaa leaf17_0aaaaab

@[expose] def piece17_0aaaab : ℕ := eval% splitWord true true piece17_0aaaa
theorem eq17_0aaaab : splitWord true true piece17_0aaaa = piece17_0aaaab := by decide +kernel
@[expose] def plan17_0aaaab : Plan := (.pay 1150035264553319186)
theorem leaf17_0aaaab : check false plan17_0aaaab ⟨983346184192,1013343846400,1117782016,2235564032⟩ piece17_0aaaab = true :=
  by decide +kernel

@[expose] def plan17_0aaaa : Plan := .branch true plan17_0aaaaa plan17_0aaaab
theorem leaf17_0aaaa : check false plan17_0aaaa ⟨983346184192,1013343846400,0,2235564032⟩ piece17_0aaaa = true :=
  fork_pass (by decide +kernel) eq17_0aaaaa eq17_0aaaab leaf17_0aaaaa leaf17_0aaaab

@[expose] def piece17_0aaab : ℕ := eval% splitWord true true piece17_0aaa
theorem eq17_0aaab : splitWord true true piece17_0aaa = piece17_0aaab := by decide +kernel
@[expose] def plan17_0aaab : Plan := (.pay 111647563528289210)
theorem leaf17_0aaab : check false plan17_0aaab ⟨983346184192,1013343846400,2235564032,4471128064⟩ piece17_0aaab = true :=
  by decide +kernel

@[expose] def plan17_0aaa : Plan := .branch true plan17_0aaaa plan17_0aaab
theorem leaf17_0aaa : check false plan17_0aaa ⟨983346184192,1013343846400,0,4471128064⟩ piece17_0aaa = true :=
  fork_pass (by decide +kernel) eq17_0aaaa eq17_0aaab leaf17_0aaaa leaf17_0aaab

@[expose] def piece17_0aab : ℕ := eval% splitWord true true piece17_0aa
theorem eq17_0aab : splitWord true true piece17_0aa = piece17_0aab := by decide +kernel
@[expose] def plan17_0aab : Plan := (.pay 3562549599639461)
theorem leaf17_0aab : check false plan17_0aab ⟨983346184192,1013343846400,4471128064,8942256128⟩ piece17_0aab = true :=
  by decide +kernel

@[expose] def plan17_0aa : Plan := .branch true plan17_0aaa plan17_0aab
theorem leaf17_0aa : check false plan17_0aa ⟨983346184192,1013343846400,0,8942256128⟩ piece17_0aa = true :=
  fork_pass (by decide +kernel) eq17_0aaa eq17_0aab leaf17_0aaa leaf17_0aab

@[expose] def piece17_0ab : ℕ := eval% splitWord true true piece17_0a
theorem eq17_0ab : splitWord true true piece17_0a = piece17_0ab := by decide +kernel
@[expose] def plan17_0ab : Plan := (.pay 108462213500059)
theorem leaf17_0ab : check false plan17_0ab ⟨983346184192,1013343846400,8942256128,17884512256⟩ piece17_0ab = true :=
  by decide +kernel

@[expose] def plan17_0a : Plan := .branch true plan17_0aa plan17_0ab
theorem leaf17_0a : check false plan17_0a ⟨983346184192,1013343846400,0,17884512256⟩ piece17_0a = true :=
  fork_pass (by decide +kernel) eq17_0aa eq17_0ab leaf17_0aa leaf17_0ab

@[expose] def piece17_0b : ℕ := eval% splitWord true true base17_0
theorem eq17_0b : splitWord true true base17_0 = piece17_0b := by decide +kernel
@[expose] def piece17_0ba : ℕ := eval% splitWord true false piece17_0b
theorem eq17_0ba : splitWord true false piece17_0b = piece17_0ba := by decide +kernel
@[expose] def plan17_0ba : Plan := (.branch true (.curve 743) (.branch false (.curve 876) (.branch true (.curve 1476) (.branch false (.curve 1630) (.curve 1698)))))
theorem leaf17_0ba : check false plan17_0ba ⟨983346184192,1013343846400,17884512256,26826768384⟩ piece17_0ba = true :=
  by decide +kernel

@[expose] def piece17_0bb : ℕ := eval% splitWord true true piece17_0b
theorem eq17_0bb : splitWord true true piece17_0b = piece17_0bb := by decide +kernel
@[expose] def piece17_0bba : ℕ := eval% splitWord false false piece17_0bb
theorem eq17_0bba : splitWord false false piece17_0bb = piece17_0bba := by decide +kernel
@[expose] def piece17_0bbaa : ℕ := eval% splitWord true false piece17_0bba
theorem eq17_0bbaa : splitWord true false piece17_0bba = piece17_0bbaa := by decide +kernel
@[expose] def piece17_0bbaaa : ℕ := eval% splitWord true false piece17_0bbaa
theorem eq17_0bbaaa : splitWord true false piece17_0bbaa = piece17_0bbaaa := by decide +kernel
@[expose] def plan17_0bbaaa : Plan := (.branch false (.branch true (.curve 2082) (.branch false (.branch true (.curve 2594) (.curve 2671)) (.curve 2343))) (.branch true (.curve 2119) (.curve 2191)))
theorem leaf17_0bbaaa : check false plan17_0bbaaa ⟨983346184192,998345015296,26826768384,29062332416⟩ piece17_0bbaaa = true :=
  by decide +kernel

@[expose] def piece17_0bbaab : ℕ := eval% splitWord true true piece17_0bbaa
theorem eq17_0bbaab : splitWord true true piece17_0bbaa = piece17_0bbaab := by decide +kernel
@[expose] def piece17_0bbaaba : ℕ := eval% splitWord false false piece17_0bbaab
theorem eq17_0bbaaba : splitWord false false piece17_0bbaab = piece17_0bbaaba := by decide +kernel
@[expose] def plan17_0bbaaba : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.curve 2923) (.curve 2992)) (.curve 2770)) (.curve 2651)) (.curve 2311)) (.curve 2178))
theorem leaf17_0bbaaba : check false plan17_0bbaaba ⟨983346184192,990845599744,29062332416,31297896448⟩ piece17_0bbaaba = true :=
  by decide +kernel

@[expose] def piece17_0bbaabb : ℕ := eval% splitWord false true piece17_0bbaab
theorem eq17_0bbaabb : splitWord false true piece17_0bbaab = piece17_0bbaabb := by decide +kernel
@[expose] def plan17_0bbaabb : Plan := (.branch true (.curve 2132) (.curve 2208))
theorem leaf17_0bbaabb : check false plan17_0bbaabb ⟨990845599744,998345015296,29062332416,31297896448⟩ piece17_0bbaabb = true :=
  by decide +kernel

@[expose] def plan17_0bbaab : Plan := .branch false plan17_0bbaaba plan17_0bbaabb
theorem leaf17_0bbaab : check false plan17_0bbaab ⟨983346184192,998345015296,29062332416,31297896448⟩ piece17_0bbaab = true :=
  fork_pass (by decide +kernel) eq17_0bbaaba eq17_0bbaabb leaf17_0bbaaba leaf17_0bbaabb

@[expose] def plan17_0bbaa : Plan := .branch true plan17_0bbaaa plan17_0bbaab
theorem leaf17_0bbaa : check false plan17_0bbaa ⟨983346184192,998345015296,26826768384,31297896448⟩ piece17_0bbaa = true :=
  fork_pass (by decide +kernel) eq17_0bbaaa eq17_0bbaab leaf17_0bbaaa leaf17_0bbaab

@[expose] def piece17_0bbab : ℕ := eval% splitWord true true piece17_0bba
theorem eq17_0bbab : splitWord true true piece17_0bba = piece17_0bbab := by decide +kernel
@[expose] def piece17_0bbaba : ℕ := eval% splitWord false false piece17_0bbab
theorem eq17_0bbaba : splitWord false false piece17_0bbab = piece17_0bbaba := by decide +kernel
@[expose] def plan17_0bbaba : Plan := (.branch true (.branch true (.curve 2134) (.curve 2210)) (.branch false (.curve 1956) (.curve 2040)))
theorem leaf17_0bbaba : check false plan17_0bbaba ⟨983346184192,990845599744,31297896448,35769024512⟩ piece17_0bbaba = true :=
  by decide +kernel

@[expose] def piece17_0bbabb : ℕ := eval% splitWord false true piece17_0bbab
theorem eq17_0bbabb : splitWord false true piece17_0bbab = piece17_0bbabb := by decide +kernel
@[expose] def plan17_0bbabb : Plan := (.branch true (.branch false (.curve 1938) (.branch true (.branch false (.curve 2503) (.curve 2546)) (.curve 2472))) (.curve 1885))
theorem leaf17_0bbabb : check false plan17_0bbabb ⟨990845599744,998345015296,31297896448,35769024512⟩ piece17_0bbabb = true :=
  by decide +kernel

@[expose] def plan17_0bbab : Plan := .branch false plan17_0bbaba plan17_0bbabb
theorem leaf17_0bbab : check false plan17_0bbab ⟨983346184192,998345015296,31297896448,35769024512⟩ piece17_0bbab = true :=
  fork_pass (by decide +kernel) eq17_0bbaba eq17_0bbabb leaf17_0bbaba leaf17_0bbabb

@[expose] def plan17_0bba : Plan := .branch true plan17_0bbaa plan17_0bbab
theorem leaf17_0bba : check false plan17_0bba ⟨983346184192,998345015296,26826768384,35769024512⟩ piece17_0bba = true :=
  fork_pass (by decide +kernel) eq17_0bbaa eq17_0bbab leaf17_0bbaa leaf17_0bbab

@[expose] def piece17_0bbb : ℕ := eval% splitWord false true piece17_0bb
theorem eq17_0bbb : splitWord false true piece17_0bb = piece17_0bbb := by decide +kernel
@[expose] def plan17_0bbb : Plan := (.curve 699)
theorem leaf17_0bbb : check false plan17_0bbb ⟨998345015296,1013343846400,26826768384,35769024512⟩ piece17_0bbb = true :=
  by decide +kernel

@[expose] def plan17_0bb : Plan := .branch false plan17_0bba plan17_0bbb
theorem leaf17_0bb : check false plan17_0bb ⟨983346184192,1013343846400,26826768384,35769024512⟩ piece17_0bb = true :=
  fork_pass (by decide +kernel) eq17_0bba eq17_0bbb leaf17_0bba leaf17_0bbb

@[expose] def plan17_0b : Plan := .branch true plan17_0ba plan17_0bb
theorem leaf17_0b : check false plan17_0b ⟨983346184192,1013343846400,17884512256,35769024512⟩ piece17_0b = true :=
  fork_pass (by decide +kernel) eq17_0ba eq17_0bb leaf17_0ba leaf17_0bb

@[expose] def plan17_0 : Plan := .branch true plan17_0a plan17_0b
theorem leaf17_0 : check false plan17_0 ⟨983346184192,1013343846400,0,35769024512⟩ base17_0 = true :=
  fork_pass (by decide +kernel) eq17_0a eq17_0b leaf17_0a leaf17_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
