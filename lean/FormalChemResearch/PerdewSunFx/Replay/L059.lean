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

@[expose] def piece4_2a : ℕ := eval% splitWord true false base4_2
theorem eq4_2a : splitWord true false base4_2 = piece4_2a := by decide +kernel
@[expose] def piece4_2aa : ℕ := eval% splitWord true false piece4_2a
theorem eq4_2aa : splitWord true false piece4_2a = piece4_2aa := by decide +kernel
@[expose] def plan4_2aa : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 1576) (.curve 1640)) (.curve 1507)) (.curve 911)) (.curve 796))
theorem leaf4_2aa : check false plan4_2aa ⟨283065188352,351583338496,71605157888,80597745664⟩ piece4_2aa = true :=
  by decide +kernel

@[expose] def piece4_2ab : ℕ := eval% splitWord true true piece4_2a
theorem eq4_2ab : splitWord true true piece4_2a = piece4_2ab := by decide +kernel
@[expose] def piece4_2aba : ℕ := eval% splitWord true false piece4_2ab
theorem eq4_2aba : splitWord true false piece4_2ab = piece4_2aba := by decide +kernel
@[expose] def plan4_2aba : Plan := (.branch false (.curve 850) (.curve 923))
theorem leaf4_2aba : check false plan4_2aba ⟨283065188352,351583338496,80597745664,85094039552⟩ piece4_2aba = true :=
  by decide +kernel

@[expose] def piece4_2abb : ℕ := eval% splitWord true true piece4_2ab
theorem eq4_2abb : splitWord true true piece4_2ab = piece4_2abb := by decide +kernel
@[expose] def piece4_2abba : ℕ := eval% splitWord false false piece4_2abb
theorem eq4_2abba : splitWord false false piece4_2abb = piece4_2abba := by decide +kernel
@[expose] def piece4_2abbaa : ℕ := eval% splitWord true false piece4_2abba
theorem eq4_2abbaa : splitWord true false piece4_2abba = piece4_2abbaa := by decide +kernel
@[expose] def plan4_2abbaa : Plan := (.branch false (.curve 1585) (.curve 1653))
theorem leaf4_2abbaa : check false plan4_2abbaa ⟨283065188352,317324263424,85094039552,87342186496⟩ piece4_2abbaa = true :=
  by decide +kernel

@[expose] def piece4_2abbab : ℕ := eval% splitWord true true piece4_2abba
theorem eq4_2abbab : splitWord true true piece4_2abba = piece4_2abbab := by decide +kernel
@[expose] def piece4_2abbaba : ℕ := eval% splitWord false false piece4_2abbab
theorem eq4_2abbaba : splitWord false false piece4_2abbab = piece4_2abbaba := by decide +kernel
@[expose] def piece4_2abbabaa : ℕ := eval% splitWord true false piece4_2abbaba
theorem eq4_2abbabaa : splitWord true false piece4_2abbaba = piece4_2abbabaa := by decide +kernel
@[expose] def plan4_2abbabaa : Plan := (.branch false (.curve 2231) (.curve 2305))
theorem leaf4_2abbabaa : check false plan4_2abbabaa ⟨283065188352,300194725888,87342186496,88466259968⟩ piece4_2abbabaa = true :=
  by decide +kernel

@[expose] def piece4_2abbabab : ℕ := eval% splitWord true true piece4_2abbaba
theorem eq4_2abbabab : splitWord true true piece4_2abbaba = piece4_2abbabab := by decide +kernel
@[expose] def piece4_2abbababa : ℕ := eval% splitWord false false piece4_2abbabab
theorem eq4_2abbababa : splitWord false false piece4_2abbabab = piece4_2abbababa := by decide +kernel
@[expose] def plan4_2abbababa : Plan := (.branch true (.curve 2596) (.branch false (.curve 2748) (.branch true (.curve 2978) (.branch false (.curve 3127) (.curve 3190)))))
theorem leaf4_2abbababa : check false plan4_2abbababa ⟨283065188352,291629957120,88466259968,89590333440⟩ piece4_2abbababa = true :=
  by decide +kernel

@[expose] def piece4_2abbababb : ℕ := eval% splitWord false true piece4_2abbabab
theorem eq4_2abbababb : splitWord false true piece4_2abbabab = piece4_2abbababb := by decide +kernel
@[expose] def piece4_2abbababba : ℕ := eval% splitWord true false piece4_2abbababb
theorem eq4_2abbababba : splitWord true false piece4_2abbababb = piece4_2abbababba := by decide +kernel
@[expose] def plan4_2abbababba : Plan := (.branch false (.curve 2732) (.branch true (.branch false (.curve 3100) (.curve 3156)) (.curve 3047)))
theorem leaf4_2abbababba : check false plan4_2abbababba ⟨291629957120,300194725888,88466259968,89028296704⟩ piece4_2abbababba = true :=
  by decide +kernel

@[expose] def piece4_2abbababbb : ℕ := eval% splitWord true true piece4_2abbababb
theorem eq4_2abbababbb : splitWord true true piece4_2abbababb = piece4_2abbababbb := by decide +kernel
@[expose] def plan4_2abbababbb : Plan := (.branch false (.branch true (.branch false (.curve 3092) (.curve 3148)) (.curve 3031)) (.curve 2828))
theorem leaf4_2abbababbb : check false plan4_2abbababbb ⟨291629957120,300194725888,89028296704,89590333440⟩ piece4_2abbababbb = true :=
  by decide +kernel

@[expose] def plan4_2abbababb : Plan := .branch true plan4_2abbababba plan4_2abbababbb
theorem leaf4_2abbababb : check false plan4_2abbababb ⟨291629957120,300194725888,88466259968,89590333440⟩ piece4_2abbababb = true :=
  fork_pass (by decide +kernel) eq4_2abbababba eq4_2abbababbb leaf4_2abbababba leaf4_2abbababbb

@[expose] def plan4_2abbabab : Plan := .branch false plan4_2abbababa plan4_2abbababb
theorem leaf4_2abbabab : check false plan4_2abbabab ⟨283065188352,300194725888,88466259968,89590333440⟩ piece4_2abbabab = true :=
  fork_pass (by decide +kernel) eq4_2abbababa eq4_2abbababb leaf4_2abbababa leaf4_2abbababb

@[expose] def plan4_2abbaba : Plan := .branch true plan4_2abbabaa plan4_2abbabab
theorem leaf4_2abbaba : check false plan4_2abbaba ⟨283065188352,300194725888,87342186496,89590333440⟩ piece4_2abbaba = true :=
  fork_pass (by decide +kernel) eq4_2abbabaa eq4_2abbabab leaf4_2abbabaa leaf4_2abbabab

@[expose] def piece4_2abbabb : ℕ := eval% splitWord false true piece4_2abbab
theorem eq4_2abbabb : splitWord false true piece4_2abbab = piece4_2abbabb := by decide +kernel
@[expose] def plan4_2abbabb : Plan := (.branch true (.branch false (.curve 2250) (.curve 2327)) (.curve 2198))
theorem leaf4_2abbabb : check false plan4_2abbabb ⟨300194725888,317324263424,87342186496,89590333440⟩ piece4_2abbabb = true :=
  by decide +kernel

@[expose] def plan4_2abbab : Plan := .branch false plan4_2abbaba plan4_2abbabb
theorem leaf4_2abbab : check false plan4_2abbab ⟨283065188352,317324263424,87342186496,89590333440⟩ piece4_2abbab = true :=
  fork_pass (by decide +kernel) eq4_2abbaba eq4_2abbabb leaf4_2abbaba leaf4_2abbabb

@[expose] def plan4_2abba : Plan := .branch true plan4_2abbaa plan4_2abbab
theorem leaf4_2abba : check false plan4_2abba ⟨283065188352,317324263424,85094039552,89590333440⟩ piece4_2abba = true :=
  fork_pass (by decide +kernel) eq4_2abbaa eq4_2abbab leaf4_2abbaa leaf4_2abbab

@[expose] def piece4_2abbb : ℕ := eval% splitWord false true piece4_2abb
theorem eq4_2abbb : splitWord false true piece4_2abb = piece4_2abbb := by decide +kernel
@[expose] def plan4_2abbb : Plan := (.branch true (.curve 1479) (.curve 1553))
theorem leaf4_2abbb : check false plan4_2abbb ⟨317324263424,351583338496,85094039552,89590333440⟩ piece4_2abbb = true :=
  by decide +kernel

@[expose] def plan4_2abb : Plan := .branch false plan4_2abba plan4_2abbb
theorem leaf4_2abb : check false plan4_2abb ⟨283065188352,351583338496,85094039552,89590333440⟩ piece4_2abb = true :=
  fork_pass (by decide +kernel) eq4_2abba eq4_2abbb leaf4_2abba leaf4_2abbb

@[expose] def plan4_2ab : Plan := .branch true plan4_2aba plan4_2abb
theorem leaf4_2ab : check false plan4_2ab ⟨283065188352,351583338496,80597745664,89590333440⟩ piece4_2ab = true :=
  fork_pass (by decide +kernel) eq4_2aba eq4_2abb leaf4_2aba leaf4_2abb

@[expose] def plan4_2a : Plan := .branch true plan4_2aa plan4_2ab
theorem leaf4_2a : check false plan4_2a ⟨283065188352,351583338496,71605157888,89590333440⟩ piece4_2a = true :=
  fork_pass (by decide +kernel) eq4_2aa eq4_2ab leaf4_2aa leaf4_2ab

@[expose] def piece4_2b : ℕ := eval% splitWord true true base4_2
theorem eq4_2b : splitWord true true base4_2 = piece4_2b := by decide +kernel
@[expose] def piece4_2ba : ℕ := eval% splitWord true false piece4_2b
theorem eq4_2ba : splitWord true false piece4_2b = piece4_2ba := by decide +kernel
@[expose] def piece4_2baa : ℕ := eval% splitWord true false piece4_2ba
theorem eq4_2baa : splitWord true false piece4_2ba = piece4_2baa := by decide +kernel
@[expose] def piece4_2baaa : ℕ := eval% splitWord false false piece4_2baa
theorem eq4_2baaa : splitWord false false piece4_2baa = piece4_2baaa := by decide +kernel
@[expose] def piece4_2baaaa : ℕ := eval% splitWord true false piece4_2baaa
theorem eq4_2baaaa : splitWord true false piece4_2baaa = piece4_2baaaa := by decide +kernel
@[expose] def piece4_2baaaaa : ℕ := eval% splitWord false false piece4_2baaaa
theorem eq4_2baaaaa : splitWord false false piece4_2baaaa = piece4_2baaaaa := by decide +kernel
@[expose] def piece4_2baaaaaa : ℕ := eval% splitWord true false piece4_2baaaaa
theorem eq4_2baaaaaa : splitWord true false piece4_2baaaaa = piece4_2baaaaaa := by decide +kernel
@[expose] def piece4_2baaaaaaa : ℕ := eval% splitWord false false piece4_2baaaaaa
theorem eq4_2baaaaaaa : splitWord false false piece4_2baaaaaa = piece4_2baaaaaaa := by decide +kernel
@[expose] def piece4_2baaaaaaaa : ℕ := eval% splitWord true false piece4_2baaaaaaa
theorem eq4_2baaaaaaaa : splitWord true false piece4_2baaaaaaa = piece4_2baaaaaaaa := by decide +kernel
@[expose] def piece4_2baaaaaaaaa : ℕ := eval% splitWord false false piece4_2baaaaaaaa
theorem eq4_2baaaaaaaaa : splitWord false false piece4_2baaaaaaaa = piece4_2baaaaaaaaa := by decide +kernel
@[expose] def plan4_2baaaaaaaaa : Plan := (.branch true (.branch false (.curve 3076) (.branch true (.curve 3229) (.curve 3261))) (.branch false (.branch true (.curve 3218) (.curve 3250)) (.curve 3167)))
theorem leaf4_2baaaaaaaaa : check false plan4_2baaaaaaaaa ⟨283065188352,287347572736,89590333440,90152370176⟩ piece4_2baaaaaaaaa = true :=
  by decide +kernel

@[expose] def piece4_2baaaaaaaab : ℕ := eval% splitWord false true piece4_2baaaaaaaa
theorem eq4_2baaaaaaaab : splitWord false true piece4_2baaaaaaaa = piece4_2baaaaaaaab := by decide +kernel
@[expose] def plan4_2baaaaaaaab : Plan := (.branch true (.branch false (.curve 3096) (.curve 3151)) (.curve 3036))
theorem leaf4_2baaaaaaaab : check false plan4_2baaaaaaaab ⟨287347572736,291629957120,89590333440,90152370176⟩ piece4_2baaaaaaaab = true :=
  by decide +kernel

@[expose] def plan4_2baaaaaaaa : Plan := .branch false plan4_2baaaaaaaaa plan4_2baaaaaaaab
theorem leaf4_2baaaaaaaa : check false plan4_2baaaaaaaa ⟨283065188352,291629957120,89590333440,90152370176⟩ piece4_2baaaaaaaa = true :=
  fork_pass (by decide +kernel) eq4_2baaaaaaaaa eq4_2baaaaaaaab leaf4_2baaaaaaaaa leaf4_2baaaaaaaab

@[expose] def piece4_2baaaaaaab : ℕ := eval% splitWord true true piece4_2baaaaaaa
theorem eq4_2baaaaaaab : splitWord true true piece4_2baaaaaaa = piece4_2baaaaaaab := by decide +kernel
@[expose] def plan4_2baaaaaaab : Plan := (.branch false (.branch true (.branch false (.curve 3086) (.curve 3142)) (.curve 3014)) (.curve 2801))
theorem leaf4_2baaaaaaab : check false plan4_2baaaaaaab ⟨283065188352,291629957120,90152370176,90714406912⟩ piece4_2baaaaaaab = true :=
  by decide +kernel

@[expose] def plan4_2baaaaaaa : Plan := .branch true plan4_2baaaaaaaa plan4_2baaaaaaab
theorem leaf4_2baaaaaaa : check false plan4_2baaaaaaa ⟨283065188352,291629957120,89590333440,90714406912⟩ piece4_2baaaaaaa = true :=
  fork_pass (by decide +kernel) eq4_2baaaaaaaa eq4_2baaaaaaab leaf4_2baaaaaaaa leaf4_2baaaaaaab

@[expose] def piece4_2baaaaaab : ℕ := eval% splitWord false true piece4_2baaaaaa
theorem eq4_2baaaaaab : splitWord false true piece4_2baaaaaa = piece4_2baaaaaab := by decide +kernel
@[expose] def plan4_2baaaaaab : Plan := (.curve 2289)
theorem leaf4_2baaaaaab : check false plan4_2baaaaaab ⟨291629957120,300194725888,89590333440,90714406912⟩ piece4_2baaaaaab = true :=
  by decide +kernel

@[expose] def plan4_2baaaaaa : Plan := .branch false plan4_2baaaaaaa plan4_2baaaaaab
theorem leaf4_2baaaaaa : check false plan4_2baaaaaa ⟨283065188352,300194725888,89590333440,90714406912⟩ piece4_2baaaaaa = true :=
  fork_pass (by decide +kernel) eq4_2baaaaaaa eq4_2baaaaaab leaf4_2baaaaaaa leaf4_2baaaaaab

@[expose] def piece4_2baaaaab : ℕ := eval% splitWord true true piece4_2baaaaa
theorem eq4_2baaaaab : splitWord true true piece4_2baaaaa = piece4_2baaaaab := by decide +kernel
@[expose] def plan4_2baaaaab : Plan := (.curve 2144)
theorem leaf4_2baaaaab : check false plan4_2baaaaab ⟨283065188352,300194725888,90714406912,91838480384⟩ piece4_2baaaaab = true :=
  by decide +kernel

@[expose] def plan4_2baaaaa : Plan := .branch true plan4_2baaaaaa plan4_2baaaaab
theorem leaf4_2baaaaa : check false plan4_2baaaaa ⟨283065188352,300194725888,89590333440,91838480384⟩ piece4_2baaaaa = true :=
  fork_pass (by decide +kernel) eq4_2baaaaaa eq4_2baaaaab leaf4_2baaaaaa leaf4_2baaaaab

@[expose] def piece4_2baaaab : ℕ := eval% splitWord false true piece4_2baaaa
theorem eq4_2baaaab : splitWord false true piece4_2baaaa = piece4_2baaaab := by decide +kernel
@[expose] def plan4_2baaaab : Plan := (.curve 1641)
theorem leaf4_2baaaab : check false plan4_2baaaab ⟨300194725888,317324263424,89590333440,91838480384⟩ piece4_2baaaab = true :=
  by decide +kernel

@[expose] def plan4_2baaaa : Plan := .branch false plan4_2baaaaa plan4_2baaaab
theorem leaf4_2baaaa : check false plan4_2baaaa ⟨283065188352,317324263424,89590333440,91838480384⟩ piece4_2baaaa = true :=
  fork_pass (by decide +kernel) eq4_2baaaaa eq4_2baaaab leaf4_2baaaaa leaf4_2baaaab

@[expose] def piece4_2baaab : ℕ := eval% splitWord true true piece4_2baaa
theorem eq4_2baaab : splitWord true true piece4_2baaa = piece4_2baaab := by decide +kernel
@[expose] def plan4_2baaab : Plan := (.curve 1509)
theorem leaf4_2baaab : check false plan4_2baaab ⟨283065188352,317324263424,91838480384,94086627328⟩ piece4_2baaab = true :=
  by decide +kernel

@[expose] def plan4_2baaa : Plan := .branch true plan4_2baaaa plan4_2baaab
theorem leaf4_2baaa : check false plan4_2baaa ⟨283065188352,317324263424,89590333440,94086627328⟩ piece4_2baaa = true :=
  fork_pass (by decide +kernel) eq4_2baaaa eq4_2baaab leaf4_2baaaa leaf4_2baaab

@[expose] def piece4_2baab : ℕ := eval% splitWord false true piece4_2baa
theorem eq4_2baab : splitWord false true piece4_2baa = piece4_2baab := by decide +kernel
@[expose] def plan4_2baab : Plan := (.curve 914)
theorem leaf4_2baab : check false plan4_2baab ⟨317324263424,351583338496,89590333440,94086627328⟩ piece4_2baab = true :=
  by decide +kernel

@[expose] def plan4_2baa : Plan := .branch false plan4_2baaa plan4_2baab
theorem leaf4_2baa : check false plan4_2baa ⟨283065188352,351583338496,89590333440,94086627328⟩ piece4_2baa = true :=
  fork_pass (by decide +kernel) eq4_2baaa eq4_2baab leaf4_2baaa leaf4_2baab

@[expose] def piece4_2bab : ℕ := eval% splitWord true true piece4_2ba
theorem eq4_2bab : splitWord true true piece4_2ba = piece4_2bab := by decide +kernel
@[expose] def plan4_2bab : Plan := (.branch false (.curve 875) (.curve 949))
theorem leaf4_2bab : check false plan4_2bab ⟨283065188352,351583338496,94086627328,98582921216⟩ piece4_2bab = true :=
  by decide +kernel

@[expose] def plan4_2ba : Plan := .branch true plan4_2baa plan4_2bab
theorem leaf4_2ba : check false plan4_2ba ⟨283065188352,351583338496,89590333440,98582921216⟩ piece4_2ba = true :=
  fork_pass (by decide +kernel) eq4_2baa eq4_2bab leaf4_2baa leaf4_2bab

@[expose] def piece4_2bb : ℕ := eval% splitWord true true piece4_2b
theorem eq4_2bb : splitWord true true piece4_2b = piece4_2bb := by decide +kernel
@[expose] def plan4_2bb : Plan := (.branch false (.branch true (.curve 996) (.branch false (.curve 1256) (.curve 1369))) (.curve 689))
theorem leaf4_2bb : check false plan4_2bb ⟨283065188352,351583338496,98582921216,107575508992⟩ piece4_2bb = true :=
  by decide +kernel

@[expose] def plan4_2b : Plan := .branch true plan4_2ba plan4_2bb
theorem leaf4_2b : check false plan4_2b ⟨283065188352,351583338496,89590333440,107575508992⟩ piece4_2b = true :=
  fork_pass (by decide +kernel) eq4_2ba eq4_2bb leaf4_2ba leaf4_2bb

@[expose] def plan4_2 : Plan := .branch true plan4_2a plan4_2b
theorem leaf4_2 : check false plan4_2 ⟨283065188352,351583338496,71605157888,107575508992⟩ base4_2 = true :=
  fork_pass (by decide +kernel) eq4_2a eq4_2b leaf4_2a leaf4_2b

end FormalChemResearch.PerdewSunFx.D128.Replay
