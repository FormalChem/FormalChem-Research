module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F073
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F073
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece9_1a : ℕ := eval% splitWord true false base9_1
theorem eq9_1a : splitWord true false base9_1 = piece9_1a := by decide +kernel
@[expose] def piece9_1aa : ℕ := eval% splitWord true false piece9_1a
theorem eq9_1aa : splitWord true false piece9_1a = piece9_1aa := by decide +kernel
@[expose] def plan9_1aa : Plan := (.curve 523)
theorem leaf9_1aa : check false plan9_1aa ⟨607939198976,666256801792,35769024512,44728057856⟩ piece9_1aa = true :=
  by decide +kernel

@[expose] def piece9_1ab : ℕ := eval% splitWord true true piece9_1a
theorem eq9_1ab : splitWord true true piece9_1a = piece9_1ab := by decide +kernel
@[expose] def piece9_1aba : ℕ := eval% splitWord true false piece9_1ab
theorem eq9_1aba : splitWord true false piece9_1ab = piece9_1aba := by decide +kernel
@[expose] def plan9_1aba : Plan := (.curve 746)
theorem leaf9_1aba : check false plan9_1aba ⟨607939198976,666256801792,44728057856,49207574528⟩ piece9_1aba = true :=
  by decide +kernel

@[expose] def piece9_1abb : ℕ := eval% splitWord true true piece9_1ab
theorem eq9_1abb : splitWord true true piece9_1ab = piece9_1abb := by decide +kernel
@[expose] def piece9_1abba : ℕ := eval% splitWord false false piece9_1abb
theorem eq9_1abba : splitWord false false piece9_1abb = piece9_1abba := by decide +kernel
@[expose] def piece9_1abbaa : ℕ := eval% splitWord true false piece9_1abba
theorem eq9_1abbaa : splitWord true false piece9_1abba = piece9_1abbaa := by decide +kernel
@[expose] def plan9_1abbaa : Plan := (.branch false (.curve 1586) (.curve 1654))
theorem leaf9_1abbaa : check false plan9_1abbaa ⟨607939198976,637098000384,49207574528,51447332864⟩ piece9_1abbaa = true :=
  by decide +kernel

@[expose] def piece9_1abbab : ℕ := eval% splitWord true true piece9_1abba
theorem eq9_1abbab : splitWord true true piece9_1abba = piece9_1abbab := by decide +kernel
@[expose] def piece9_1abbaba : ℕ := eval% splitWord false false piece9_1abbab
theorem eq9_1abbaba : splitWord false false piece9_1abbab = piece9_1abbaba := by decide +kernel
@[expose] def piece9_1abbabaa : ℕ := eval% splitWord true false piece9_1abbaba
theorem eq9_1abbabaa : splitWord true false piece9_1abbaba = piece9_1abbabaa := by decide +kernel
@[expose] def plan9_1abbabaa : Plan := (.curve 2090)
theorem leaf9_1abbabaa : check false plan9_1abbabaa ⟨607939198976,622518599680,51447332864,52567212032⟩ piece9_1abbabaa = true :=
  by decide +kernel

@[expose] def piece9_1abbabab : ℕ := eval% splitWord true true piece9_1abbaba
theorem eq9_1abbabab : splitWord true true piece9_1abbaba = piece9_1abbabab := by decide +kernel
@[expose] def piece9_1abbababa : ℕ := eval% splitWord false false piece9_1abbabab
theorem eq9_1abbababa : splitWord false false piece9_1abbabab = piece9_1abbababa := by decide +kernel
@[expose] def plan9_1abbababa : Plan := (.branch true (.curve 2597) (.branch false (.curve 2749) (.branch true (.curve 2979) (.curve 3057))))
theorem leaf9_1abbababa : check false plan9_1abbababa ⟨607939198976,615228899328,52567212032,53687091200⟩ piece9_1abbababa = true :=
  by decide +kernel

@[expose] def piece9_1abbababb : ℕ := eval% splitWord false true piece9_1abbabab
theorem eq9_1abbababb : splitWord false true piece9_1abbabab = piece9_1abbababb := by decide +kernel
@[expose] def piece9_1abbababba : ℕ := eval% splitWord true false piece9_1abbababb
theorem eq9_1abbababba : splitWord true false piece9_1abbababb = piece9_1abbababba := by decide +kernel
@[expose] def plan9_1abbababba : Plan := (.branch false (.branch true (.curve 2931) (.curve 3008)) (.branch true (.branch false (.curve 3101) (.curve 3157)) (.branch false (.branch true (.curve 3226) (.curve 3258)) (.curve 3188))))
theorem leaf9_1abbababba : check false plan9_1abbababba ⟨615228899328,622518599680,52567212032,53127151616⟩ piece9_1abbababba = true :=
  by decide +kernel

@[expose] def piece9_1abbababbb : ℕ := eval% splitWord true true piece9_1abbababb
theorem eq9_1abbababbb : splitWord true true piece9_1abbababb = piece9_1abbababbb := by decide +kernel
@[expose] def plan9_1abbababbb : Plan := (.branch false (.branch true (.branch false (.curve 3093) (.branch true (.curve 3232) (.curve 3266))) (.branch false (.branch true (.curve 3223) (.curve 3256)) (.curve 3180))) (.curve 2829))
theorem leaf9_1abbababbb : check false plan9_1abbababbb ⟨615228899328,622518599680,53127151616,53687091200⟩ piece9_1abbababbb = true :=
  by decide +kernel

@[expose] def plan9_1abbababb : Plan := .branch true plan9_1abbababba plan9_1abbababbb
theorem leaf9_1abbababb : check false plan9_1abbababb ⟨615228899328,622518599680,52567212032,53687091200⟩ piece9_1abbababb = true :=
  fork_pass (by decide +kernel) eq9_1abbababba eq9_1abbababbb leaf9_1abbababba leaf9_1abbababbb

@[expose] def plan9_1abbabab : Plan := .branch false plan9_1abbababa plan9_1abbababb
theorem leaf9_1abbabab : check false plan9_1abbabab ⟨607939198976,622518599680,52567212032,53687091200⟩ piece9_1abbabab = true :=
  fork_pass (by decide +kernel) eq9_1abbababa eq9_1abbababb leaf9_1abbababa leaf9_1abbababb

@[expose] def plan9_1abbaba : Plan := .branch true plan9_1abbabaa plan9_1abbabab
theorem leaf9_1abbaba : check false plan9_1abbaba ⟨607939198976,622518599680,51447332864,53687091200⟩ piece9_1abbaba = true :=
  fork_pass (by decide +kernel) eq9_1abbabaa eq9_1abbabab leaf9_1abbabaa leaf9_1abbabab

@[expose] def piece9_1abbabb : ℕ := eval% splitWord false true piece9_1abbab
theorem eq9_1abbabb : splitWord false true piece9_1abbab = piece9_1abbabb := by decide +kernel
@[expose] def piece9_1abbabba : ℕ := eval% splitWord true false piece9_1abbabb
theorem eq9_1abbabba : splitWord true false piece9_1abbabb = piece9_1abbabba := by decide +kernel
@[expose] def piece9_1abbabbaa : ℕ := eval% splitWord false false piece9_1abbabba
theorem eq9_1abbabbaa : splitWord false false piece9_1abbabba = piece9_1abbabbaa := by decide +kernel
@[expose] def piece9_1abbabbaaa : ℕ := eval% splitWord true false piece9_1abbabbaa
theorem eq9_1abbabbaaa : splitWord true false piece9_1abbabbaa = piece9_1abbabbaaa := by decide +kernel
@[expose] def plan9_1abbabbaaa : Plan := (.curve 2586)
theorem leaf9_1abbabbaaa : check false plan9_1abbabbaaa ⟨622518599680,629808300032,51447332864,52007272448⟩ piece9_1abbabbaaa = true :=
  by decide +kernel

@[expose] def piece9_1abbabbaab : ℕ := eval% splitWord true true piece9_1abbabbaa
theorem eq9_1abbabbaab : splitWord true true piece9_1abbabbaa = piece9_1abbabbaab := by decide +kernel
@[expose] def plan9_1abbabbaab : Plan := (.branch false (.branch true (.curve 2943) (.branch false (.curve 3116) (.branch true (.curve 3238) (.curve 3271)))) (.branch true (.branch false (.curve 3106) (.curve 3161)) (.curve 3054)))
theorem leaf9_1abbabbaab : check false plan9_1abbabbaab ⟨622518599680,629808300032,52007272448,52567212032⟩ piece9_1abbabbaab = true :=
  by decide +kernel

@[expose] def plan9_1abbabbaa : Plan := .branch true plan9_1abbabbaaa plan9_1abbabbaab
theorem leaf9_1abbabbaa : check false plan9_1abbabbaa ⟨622518599680,629808300032,51447332864,52567212032⟩ piece9_1abbabbaa = true :=
  fork_pass (by decide +kernel) eq9_1abbabbaaa eq9_1abbabbaab leaf9_1abbabbaaa leaf9_1abbabbaab

@[expose] def piece9_1abbabbab : ℕ := eval% splitWord false true piece9_1abbabba
theorem eq9_1abbabbab : splitWord false true piece9_1abbabba = piece9_1abbabbab := by decide +kernel
@[expose] def plan9_1abbabbab : Plan := (.branch true (.branch false (.curve 2730) (.curve 2786)) (.curve 2692))
theorem leaf9_1abbabbab : check false plan9_1abbabbab ⟨629808300032,637098000384,51447332864,52567212032⟩ piece9_1abbabbab = true :=
  by decide +kernel

@[expose] def plan9_1abbabba : Plan := .branch false plan9_1abbabbaa plan9_1abbabbab
theorem leaf9_1abbabba : check false plan9_1abbabba ⟨622518599680,637098000384,51447332864,52567212032⟩ piece9_1abbabba = true :=
  fork_pass (by decide +kernel) eq9_1abbabbaa eq9_1abbabbab leaf9_1abbabbaa leaf9_1abbabbab

@[expose] def piece9_1abbabbb : ℕ := eval% splitWord true true piece9_1abbabb
theorem eq9_1abbabbb : splitWord true true piece9_1abbabb = piece9_1abbabbb := by decide +kernel
@[expose] def plan9_1abbabbb : Plan := (.branch false (.branch true (.branch false (.branch true (.branch false (.branch true (.curve 3211) (.curve 3244)) (.curve 3138)) (.curve 3002)) (.curve 2784)) (.curve 2680)) (.curve 2370))
theorem leaf9_1abbabbb : check false plan9_1abbabbb ⟨622518599680,637098000384,52567212032,53687091200⟩ piece9_1abbabbb = true :=
  by decide +kernel

@[expose] def plan9_1abbabb : Plan := .branch true plan9_1abbabba plan9_1abbabbb
theorem leaf9_1abbabb : check false plan9_1abbabb ⟨622518599680,637098000384,51447332864,53687091200⟩ piece9_1abbabb = true :=
  fork_pass (by decide +kernel) eq9_1abbabba eq9_1abbabbb leaf9_1abbabba leaf9_1abbabbb

@[expose] def plan9_1abbab : Plan := .branch false plan9_1abbaba plan9_1abbabb
theorem leaf9_1abbab : check false plan9_1abbab ⟨607939198976,637098000384,51447332864,53687091200⟩ piece9_1abbab = true :=
  fork_pass (by decide +kernel) eq9_1abbaba eq9_1abbabb leaf9_1abbaba leaf9_1abbabb

@[expose] def plan9_1abba : Plan := .branch true plan9_1abbaa plan9_1abbab
theorem leaf9_1abba : check false plan9_1abba ⟨607939198976,637098000384,49207574528,53687091200⟩ piece9_1abba = true :=
  fork_pass (by decide +kernel) eq9_1abbaa eq9_1abbab leaf9_1abbaa leaf9_1abbab

@[expose] def piece9_1abbb : ℕ := eval% splitWord false true piece9_1abb
theorem eq9_1abbb : splitWord false true piece9_1abb = piece9_1abbb := by decide +kernel
@[expose] def plan9_1abbb : Plan := (.branch true (.curve 1480) (.curve 1554))
theorem leaf9_1abbb : check false plan9_1abbb ⟨637098000384,666256801792,49207574528,53687091200⟩ piece9_1abbb = true :=
  by decide +kernel

@[expose] def plan9_1abb : Plan := .branch false plan9_1abba plan9_1abbb
theorem leaf9_1abb : check false plan9_1abb ⟨607939198976,666256801792,49207574528,53687091200⟩ piece9_1abb = true :=
  fork_pass (by decide +kernel) eq9_1abba eq9_1abbb leaf9_1abba leaf9_1abbb

@[expose] def plan9_1ab : Plan := .branch true plan9_1aba plan9_1abb
theorem leaf9_1ab : check false plan9_1ab ⟨607939198976,666256801792,44728057856,53687091200⟩ piece9_1ab = true :=
  fork_pass (by decide +kernel) eq9_1aba eq9_1abb leaf9_1aba leaf9_1abb

@[expose] def plan9_1a : Plan := .branch true plan9_1aa plan9_1ab
theorem leaf9_1a : check false plan9_1a ⟨607939198976,666256801792,35769024512,53687091200⟩ piece9_1a = true :=
  fork_pass (by decide +kernel) eq9_1aa eq9_1ab leaf9_1aa leaf9_1ab

@[expose] def piece9_1b : ℕ := eval% splitWord true true base9_1
theorem eq9_1b : splitWord true true base9_1 = piece9_1b := by decide +kernel
@[expose] def piece9_1ba : ℕ := eval% splitWord true false piece9_1b
theorem eq9_1ba : splitWord true false piece9_1b = piece9_1ba := by decide +kernel
@[expose] def piece9_1baa : ℕ := eval% splitWord true false piece9_1ba
theorem eq9_1baa : splitWord true false piece9_1ba = piece9_1baa := by decide +kernel
@[expose] def piece9_1baaa : ℕ := eval% splitWord false false piece9_1baa
theorem eq9_1baaa : splitWord false false piece9_1baa = piece9_1baaa := by decide +kernel
@[expose] def piece9_1baaaa : ℕ := eval% splitWord true false piece9_1baaa
theorem eq9_1baaaa : splitWord true false piece9_1baaa = piece9_1baaaa := by decide +kernel
@[expose] def piece9_1baaaaa : ℕ := eval% splitWord false false piece9_1baaaa
theorem eq9_1baaaaa : splitWord false false piece9_1baaaa = piece9_1baaaaa := by decide +kernel
@[expose] def piece9_1baaaaaa : ℕ := eval% splitWord true false piece9_1baaaaa
theorem eq9_1baaaaaa : splitWord true false piece9_1baaaaa = piece9_1baaaaaa := by decide +kernel
@[expose] def piece9_1baaaaaaa : ℕ := eval% splitWord false false piece9_1baaaaaa
theorem eq9_1baaaaaaa : splitWord false false piece9_1baaaaaa = piece9_1baaaaaaa := by decide +kernel
@[expose] def piece9_1baaaaaaaa : ℕ := eval% splitWord true false piece9_1baaaaaaa
theorem eq9_1baaaaaaaa : splitWord true false piece9_1baaaaaaa = piece9_1baaaaaaaa := by decide +kernel
@[expose] def plan9_1baaaaaaaa : Plan := (.branch false (.branch true (.curve 2918) (.branch false (.curve 3110) (.curve 3168))) (.branch true (.branch false (.branch true (.curve 3215) (.curve 3246)) (.curve 3152)) (.curve 3037)))
theorem leaf9_1baaaaaaaa : check false plan9_1baaaaaaaa ⟨607939198976,615228899328,53687091200,54247030784⟩ piece9_1baaaaaaaa = true :=
  by decide +kernel

@[expose] def piece9_1baaaaaaab : ℕ := eval% splitWord true true piece9_1baaaaaaa
theorem eq9_1baaaaaaab : splitWord true true piece9_1baaaaaaa = piece9_1baaaaaaab := by decide +kernel
@[expose] def plan9_1baaaaaaab : Plan := (.curve 2643)
theorem leaf9_1baaaaaaab : check false plan9_1baaaaaaab ⟨607939198976,615228899328,54247030784,54806970368⟩ piece9_1baaaaaaab = true :=
  by decide +kernel

@[expose] def plan9_1baaaaaaa : Plan := .branch true plan9_1baaaaaaaa plan9_1baaaaaaab
theorem leaf9_1baaaaaaa : check false plan9_1baaaaaaa ⟨607939198976,615228899328,53687091200,54806970368⟩ piece9_1baaaaaaa = true :=
  fork_pass (by decide +kernel) eq9_1baaaaaaaa eq9_1baaaaaaab leaf9_1baaaaaaaa leaf9_1baaaaaaab

@[expose] def piece9_1baaaaaab : ℕ := eval% splitWord false true piece9_1baaaaaa
theorem eq9_1baaaaaab : splitWord false true piece9_1baaaaaa = piece9_1baaaaaab := by decide +kernel
@[expose] def plan9_1baaaaaab : Plan := (.curve 2290)
theorem leaf9_1baaaaaab : check false plan9_1baaaaaab ⟨615228899328,622518599680,53687091200,54806970368⟩ piece9_1baaaaaab = true :=
  by decide +kernel

@[expose] def plan9_1baaaaaa : Plan := .branch false plan9_1baaaaaaa plan9_1baaaaaab
theorem leaf9_1baaaaaa : check false plan9_1baaaaaa ⟨607939198976,622518599680,53687091200,54806970368⟩ piece9_1baaaaaa = true :=
  fork_pass (by decide +kernel) eq9_1baaaaaaa eq9_1baaaaaab leaf9_1baaaaaaa leaf9_1baaaaaab

@[expose] def piece9_1baaaaab : ℕ := eval% splitWord true true piece9_1baaaaa
theorem eq9_1baaaaab : splitWord true true piece9_1baaaaa = piece9_1baaaaab := by decide +kernel
@[expose] def plan9_1baaaaab : Plan := (.curve 2145)
theorem leaf9_1baaaaab : check false plan9_1baaaaab ⟨607939198976,622518599680,54806970368,55926849536⟩ piece9_1baaaaab = true :=
  by decide +kernel

@[expose] def plan9_1baaaaa : Plan := .branch true plan9_1baaaaaa plan9_1baaaaab
theorem leaf9_1baaaaa : check false plan9_1baaaaa ⟨607939198976,622518599680,53687091200,55926849536⟩ piece9_1baaaaa = true :=
  fork_pass (by decide +kernel) eq9_1baaaaaa eq9_1baaaaab leaf9_1baaaaaa leaf9_1baaaaab

@[expose] def piece9_1baaaab : ℕ := eval% splitWord false true piece9_1baaaa
theorem eq9_1baaaab : splitWord false true piece9_1baaaa = piece9_1baaaab := by decide +kernel
@[expose] def plan9_1baaaab : Plan := (.curve 1642)
theorem leaf9_1baaaab : check false plan9_1baaaab ⟨622518599680,637098000384,53687091200,55926849536⟩ piece9_1baaaab = true :=
  by decide +kernel

@[expose] def plan9_1baaaa : Plan := .branch false plan9_1baaaaa plan9_1baaaab
theorem leaf9_1baaaa : check false plan9_1baaaa ⟨607939198976,637098000384,53687091200,55926849536⟩ piece9_1baaaa = true :=
  fork_pass (by decide +kernel) eq9_1baaaaa eq9_1baaaab leaf9_1baaaaa leaf9_1baaaab

@[expose] def piece9_1baaab : ℕ := eval% splitWord true true piece9_1baaa
theorem eq9_1baaab : splitWord true true piece9_1baaa = piece9_1baaab := by decide +kernel
@[expose] def plan9_1baaab : Plan := (.curve 1510)
theorem leaf9_1baaab : check false plan9_1baaab ⟨607939198976,637098000384,55926849536,58166607872⟩ piece9_1baaab = true :=
  by decide +kernel

@[expose] def plan9_1baaa : Plan := .branch true plan9_1baaaa plan9_1baaab
theorem leaf9_1baaa : check false plan9_1baaa ⟨607939198976,637098000384,53687091200,58166607872⟩ piece9_1baaa = true :=
  fork_pass (by decide +kernel) eq9_1baaaa eq9_1baaab leaf9_1baaaa leaf9_1baaab

@[expose] def piece9_1baab : ℕ := eval% splitWord false true piece9_1baa
theorem eq9_1baab : splitWord false true piece9_1baa = piece9_1baab := by decide +kernel
@[expose] def plan9_1baab : Plan := (.curve 918)
theorem leaf9_1baab : check false plan9_1baab ⟨637098000384,666256801792,53687091200,58166607872⟩ piece9_1baab = true :=
  by decide +kernel

@[expose] def plan9_1baa : Plan := .branch false plan9_1baaa plan9_1baab
theorem leaf9_1baa : check false plan9_1baa ⟨607939198976,666256801792,53687091200,58166607872⟩ piece9_1baa = true :=
  fork_pass (by decide +kernel) eq9_1baaa eq9_1baab leaf9_1baaa leaf9_1baab

@[expose] def piece9_1bab : ℕ := eval% splitWord true true piece9_1ba
theorem eq9_1bab : splitWord true true piece9_1ba = piece9_1bab := by decide +kernel
@[expose] def plan9_1bab : Plan := (.curve 805)
theorem leaf9_1bab : check false plan9_1bab ⟨607939198976,666256801792,58166607872,62646124544⟩ piece9_1bab = true :=
  by decide +kernel

@[expose] def plan9_1ba : Plan := .branch true plan9_1baa plan9_1bab
theorem leaf9_1ba : check false plan9_1ba ⟨607939198976,666256801792,53687091200,62646124544⟩ piece9_1ba = true :=
  fork_pass (by decide +kernel) eq9_1baa eq9_1bab leaf9_1baa leaf9_1bab

@[expose] def piece9_1bb : ℕ := eval% splitWord true true piece9_1b
theorem eq9_1bb : splitWord true true piece9_1b = piece9_1bb := by decide +kernel
@[expose] def plan9_1bb : Plan := (.curve 606)
theorem leaf9_1bb : check false plan9_1bb ⟨607939198976,666256801792,62646124544,71605157888⟩ piece9_1bb = true :=
  by decide +kernel

@[expose] def plan9_1b : Plan := .branch true plan9_1ba plan9_1bb
theorem leaf9_1b : check false plan9_1b ⟨607939198976,666256801792,53687091200,71605157888⟩ piece9_1b = true :=
  fork_pass (by decide +kernel) eq9_1ba eq9_1bb leaf9_1ba leaf9_1bb

@[expose] def plan9_1 : Plan := .branch true plan9_1a plan9_1b
theorem leaf9_1 : check false plan9_1 ⟨607939198976,666256801792,35769024512,71605157888⟩ base9_1 = true :=
  fork_pass (by decide +kernel) eq9_1a eq9_1b leaf9_1a leaf9_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
