module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F050
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F050
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece6_0a : ℕ := eval% splitWord true false base6_0
theorem eq6_0a : splitWord true false base6_0 = piece6_0a := by decide +kernel
@[expose] def piece6_0aa : ℕ := eval% splitWord true false piece6_0a
theorem eq6_0aa : splitWord true false piece6_0a = piece6_0aa := by decide +kernel
@[expose] def piece6_0aaa : ℕ := eval% splitWord true false piece6_0aa
theorem eq6_0aaa : splitWord true false piece6_0aa = piece6_0aaa := by decide +kernel
@[expose] def piece6_0aaaa : ℕ := eval% splitWord true false piece6_0aaa
theorem eq6_0aaaa : splitWord true false piece6_0aaa = piece6_0aaaa := by decide +kernel
@[expose] def piece6_0aaaaa : ℕ := eval% splitWord true false piece6_0aaaa
theorem eq6_0aaaaa : splitWord true false piece6_0aaaa = piece6_0aaaaa := by decide +kernel
@[expose] def piece6_0aaaaaa : ℕ := eval% splitWord true false piece6_0aaaaa
theorem eq6_0aaaaaa : splitWord true false piece6_0aaaaa = piece6_0aaaaaa := by decide +kernel
@[expose] def piece6_0aaaaaaa : ℕ := eval% splitWord true false piece6_0aaaaaa
theorem eq6_0aaaaaaa : splitWord true false piece6_0aaaaaa = piece6_0aaaaaaa := by decide +kernel
@[expose] def plan6_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.curve 3276)) (.curve 3206)) (.curve 3074)) (.curve 2889)) (.pay 337025744137350)) (.pay 440340801946691))
theorem leaf6_0aaaaaaa : check false plan6_0aaaaaaa ⟨418625093632,483854909440,0,279445504⟩ piece6_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece6_0aaaaaab : ℕ := eval% splitWord true true piece6_0aaaaaa
theorem eq6_0aaaaaab : splitWord true true piece6_0aaaaaa = piece6_0aaaaaab := by decide +kernel
@[expose] def plan6_0aaaaaab : Plan := (.curve 2218)
theorem leaf6_0aaaaaab : check false plan6_0aaaaaab ⟨418625093632,483854909440,279445504,558891008⟩ piece6_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan6_0aaaaaa : Plan := .branch true plan6_0aaaaaaa plan6_0aaaaaab
theorem leaf6_0aaaaaa : check false plan6_0aaaaaa ⟨418625093632,483854909440,0,558891008⟩ piece6_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq6_0aaaaaaa eq6_0aaaaaab leaf6_0aaaaaaa leaf6_0aaaaaab

@[expose] def piece6_0aaaaab : ℕ := eval% splitWord true true piece6_0aaaaa
theorem eq6_0aaaaab : splitWord true true piece6_0aaaaa = piece6_0aaaaab := by decide +kernel
@[expose] def plan6_0aaaaab : Plan := (.pay 1659293042951338)
theorem leaf6_0aaaaab : check false plan6_0aaaaab ⟨418625093632,483854909440,558891008,1117782016⟩ piece6_0aaaaab = true :=
  by decide +kernel

@[expose] def plan6_0aaaaa : Plan := .branch true plan6_0aaaaaa plan6_0aaaaab
theorem leaf6_0aaaaa : check false plan6_0aaaaa ⟨418625093632,483854909440,0,1117782016⟩ piece6_0aaaaa = true :=
  fork_pass (by decide +kernel) eq6_0aaaaaa eq6_0aaaaab leaf6_0aaaaaa leaf6_0aaaaab

@[expose] def piece6_0aaaab : ℕ := eval% splitWord true true piece6_0aaaa
theorem eq6_0aaaab : splitWord true true piece6_0aaaa = piece6_0aaaab := by decide +kernel
@[expose] def plan6_0aaaab : Plan := (.curve 1566)
theorem leaf6_0aaaab : check false plan6_0aaaab ⟨418625093632,483854909440,1117782016,2235564032⟩ piece6_0aaaab = true :=
  by decide +kernel

@[expose] def plan6_0aaaa : Plan := .branch true plan6_0aaaaa plan6_0aaaab
theorem leaf6_0aaaa : check false plan6_0aaaa ⟨418625093632,483854909440,0,2235564032⟩ piece6_0aaaa = true :=
  fork_pass (by decide +kernel) eq6_0aaaaa eq6_0aaaab leaf6_0aaaaa leaf6_0aaaab

@[expose] def piece6_0aaab : ℕ := eval% splitWord true true piece6_0aaa
theorem eq6_0aaab : splitWord true true piece6_0aaa = piece6_0aaab := by decide +kernel
@[expose] def plan6_0aaab : Plan := (.curve 1166)
theorem leaf6_0aaab : check false plan6_0aaab ⟨418625093632,483854909440,2235564032,4471128064⟩ piece6_0aaab = true :=
  by decide +kernel

@[expose] def plan6_0aaa : Plan := .branch true plan6_0aaaa plan6_0aaab
theorem leaf6_0aaa : check false plan6_0aaa ⟨418625093632,483854909440,0,4471128064⟩ piece6_0aaa = true :=
  fork_pass (by decide +kernel) eq6_0aaaa eq6_0aaab leaf6_0aaaa leaf6_0aaab

@[expose] def piece6_0aab : ℕ := eval% splitWord true true piece6_0aa
theorem eq6_0aab : splitWord true true piece6_0aa = piece6_0aab := by decide +kernel
@[expose] def plan6_0aab : Plan := (.pay 10474674431692822)
theorem leaf6_0aab : check false plan6_0aab ⟨418625093632,483854909440,4471128064,8942256128⟩ piece6_0aab = true :=
  by decide +kernel

@[expose] def plan6_0aa : Plan := .branch true plan6_0aaa plan6_0aab
theorem leaf6_0aa : check false plan6_0aa ⟨418625093632,483854909440,0,8942256128⟩ piece6_0aa = true :=
  fork_pass (by decide +kernel) eq6_0aaa eq6_0aab leaf6_0aaa leaf6_0aab

@[expose] def piece6_0ab : ℕ := eval% splitWord true true piece6_0a
theorem eq6_0ab : splitWord true true piece6_0a = piece6_0ab := by decide +kernel
@[expose] def plan6_0ab : Plan := (.curve 584)
theorem leaf6_0ab : check false plan6_0ab ⟨418625093632,483854909440,8942256128,17884512256⟩ piece6_0ab = true :=
  by decide +kernel

@[expose] def plan6_0a : Plan := .branch true plan6_0aa plan6_0ab
theorem leaf6_0a : check false plan6_0a ⟨418625093632,483854909440,0,17884512256⟩ piece6_0a = true :=
  fork_pass (by decide +kernel) eq6_0aa eq6_0ab leaf6_0aa leaf6_0ab

@[expose] def piece6_0b : ℕ := eval% splitWord true true base6_0
theorem eq6_0b : splitWord true true base6_0 = piece6_0b := by decide +kernel
@[expose] def piece6_0ba : ℕ := eval% splitWord true false piece6_0b
theorem eq6_0ba : splitWord true false piece6_0b = piece6_0ba := by decide +kernel
@[expose] def piece6_0baa : ℕ := eval% splitWord true false piece6_0ba
theorem eq6_0baa : splitWord true false piece6_0ba = piece6_0baa := by decide +kernel
@[expose] def plan6_0baa : Plan := (.curve 742)
theorem leaf6_0baa : check false plan6_0baa ⟨418625093632,483854909440,17884512256,22355640320⟩ piece6_0baa = true :=
  by decide +kernel

@[expose] def piece6_0bab : ℕ := eval% splitWord true true piece6_0ba
theorem eq6_0bab : splitWord true true piece6_0ba = piece6_0bab := by decide +kernel
@[expose] def piece6_0baba : ℕ := eval% splitWord true false piece6_0bab
theorem eq6_0baba : splitWord true false piece6_0bab = piece6_0baba := by decide +kernel
@[expose] def plan6_0baba : Plan := (.branch false (.curve 1233) (.curve 1349))
theorem leaf6_0baba : check false plan6_0baba ⟨418625093632,483854909440,22355640320,24591204352⟩ piece6_0baba = true :=
  by decide +kernel

@[expose] def piece6_0babb : ℕ := eval% splitWord true true piece6_0bab
theorem eq6_0babb : splitWord true true piece6_0bab = piece6_0babb := by decide +kernel
@[expose] def piece6_0babba : ℕ := eval% splitWord false false piece6_0babb
theorem eq6_0babba : splitWord false false piece6_0babb = piece6_0babba := by decide +kernel
@[expose] def plan6_0babba : Plan := (.branch true (.curve 1751) (.branch false (.branch true (.curve 2393) (.branch false (.curve 2512) (.curve 2556))) (.branch true (.branch false (.curve 2506) (.curve 2548)) (.curve 2474))))
theorem leaf6_0babba : check false plan6_0babba ⟨418625093632,451240001536,24591204352,26826768384⟩ piece6_0babba = true :=
  by decide +kernel

@[expose] def piece6_0babbb : ℕ := eval% splitWord false true piece6_0babb
theorem eq6_0babbb : splitWord false true piece6_0babb = piece6_0babbb := by decide +kernel
@[expose] def plan6_0babbb : Plan := (.curve 1410)
theorem leaf6_0babbb : check false plan6_0babbb ⟨451240001536,483854909440,24591204352,26826768384⟩ piece6_0babbb = true :=
  by decide +kernel

@[expose] def plan6_0babb : Plan := .branch false plan6_0babba plan6_0babbb
theorem leaf6_0babb : check false plan6_0babb ⟨418625093632,483854909440,24591204352,26826768384⟩ piece6_0babb = true :=
  fork_pass (by decide +kernel) eq6_0babba eq6_0babbb leaf6_0babba leaf6_0babbb

@[expose] def plan6_0bab : Plan := .branch true plan6_0baba plan6_0babb
theorem leaf6_0bab : check false plan6_0bab ⟨418625093632,483854909440,22355640320,26826768384⟩ piece6_0bab = true :=
  fork_pass (by decide +kernel) eq6_0baba eq6_0babb leaf6_0baba leaf6_0babb

@[expose] def plan6_0ba : Plan := .branch true plan6_0baa plan6_0bab
theorem leaf6_0ba : check false plan6_0ba ⟨418625093632,483854909440,17884512256,26826768384⟩ piece6_0ba = true :=
  fork_pass (by decide +kernel) eq6_0baa eq6_0bab leaf6_0baa leaf6_0bab

@[expose] def piece6_0bb : ℕ := eval% splitWord true true piece6_0b
theorem eq6_0bb : splitWord true true piece6_0b = piece6_0bb := by decide +kernel
@[expose] def plan6_0bb : Plan := (.curve 604)
theorem leaf6_0bb : check false plan6_0bb ⟨418625093632,483854909440,26826768384,35769024512⟩ piece6_0bb = true :=
  by decide +kernel

@[expose] def plan6_0b : Plan := .branch true plan6_0ba plan6_0bb
theorem leaf6_0b : check false plan6_0b ⟨418625093632,483854909440,17884512256,35769024512⟩ piece6_0b = true :=
  fork_pass (by decide +kernel) eq6_0ba eq6_0bb leaf6_0ba leaf6_0bb

@[expose] def plan6_0 : Plan := .branch true plan6_0a plan6_0b
theorem leaf6_0 : check false plan6_0 ⟨418625093632,483854909440,0,35769024512⟩ base6_0 = true :=
  fork_pass (by decide +kernel) eq6_0a eq6_0b leaf6_0a leaf6_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
