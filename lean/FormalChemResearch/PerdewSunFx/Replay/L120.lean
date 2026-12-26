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

@[expose] def piece9_0a : ℕ := eval% splitWord true false base9_0
theorem eq9_0a : splitWord true false base9_0 = piece9_0a := by decide +kernel
@[expose] def piece9_0aa : ℕ := eval% splitWord true false piece9_0a
theorem eq9_0aa : splitWord true false piece9_0a = piece9_0aa := by decide +kernel
@[expose] def piece9_0aaa : ℕ := eval% splitWord true false piece9_0aa
theorem eq9_0aaa : splitWord true false piece9_0aa = piece9_0aaa := by decide +kernel
@[expose] def piece9_0aaaa : ℕ := eval% splitWord true false piece9_0aaa
theorem eq9_0aaaa : splitWord true false piece9_0aaa = piece9_0aaaa := by decide +kernel
@[expose] def piece9_0aaaaa : ℕ := eval% splitWord true false piece9_0aaaa
theorem eq9_0aaaaa : splitWord true false piece9_0aaaa = piece9_0aaaaa := by decide +kernel
@[expose] def piece9_0aaaaaa : ℕ := eval% splitWord true false piece9_0aaaaa
theorem eq9_0aaaaaa : splitWord true false piece9_0aaaaa = piece9_0aaaaaa := by decide +kernel
@[expose] def piece9_0aaaaaaa : ℕ := eval% splitWord true false piece9_0aaaaaa
theorem eq9_0aaaaaaa : splitWord true false piece9_0aaaaaa = piece9_0aaaaaaa := by decide +kernel
@[expose] def plan9_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 218835802058717)) (.pay 379954794610989)) (.pay 692888402973544)) (.pay 933637247221000)) (.pay 1394716571144019)) (.pay 2465507250959717))
theorem leaf9_0aaaaaaa : check false plan9_0aaaaaaa ⟨607939198976,666256801792,0,279445504⟩ piece9_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece9_0aaaaaab : ℕ := eval% splitWord true true piece9_0aaaaaa
theorem eq9_0aaaaaab : splitWord true true piece9_0aaaaaa = piece9_0aaaaaab := by decide +kernel
@[expose] def plan9_0aaaaaab : Plan := (.pay 1960106143493459)
theorem leaf9_0aaaaaab : check false plan9_0aaaaaab ⟨607939198976,666256801792,279445504,558891008⟩ piece9_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan9_0aaaaaa : Plan := .branch true plan9_0aaaaaaa plan9_0aaaaaab
theorem leaf9_0aaaaaa : check false plan9_0aaaaaa ⟨607939198976,666256801792,0,558891008⟩ piece9_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq9_0aaaaaaa eq9_0aaaaaab leaf9_0aaaaaaa leaf9_0aaaaaab

@[expose] def piece9_0aaaaab : ℕ := eval% splitWord true true piece9_0aaaaa
theorem eq9_0aaaaab : splitWord true true piece9_0aaaaa = piece9_0aaaaab := by decide +kernel
@[expose] def plan9_0aaaaab : Plan := (.pay 5180283108979488)
theorem leaf9_0aaaaab : check false plan9_0aaaaab ⟨607939198976,666256801792,558891008,1117782016⟩ piece9_0aaaaab = true :=
  by decide +kernel

@[expose] def plan9_0aaaaa : Plan := .branch true plan9_0aaaaaa plan9_0aaaaab
theorem leaf9_0aaaaa : check false plan9_0aaaaa ⟨607939198976,666256801792,0,1117782016⟩ piece9_0aaaaa = true :=
  fork_pass (by decide +kernel) eq9_0aaaaaa eq9_0aaaaab leaf9_0aaaaaa leaf9_0aaaaab

@[expose] def piece9_0aaaab : ℕ := eval% splitWord true true piece9_0aaaa
theorem eq9_0aaaab : splitWord true true piece9_0aaaa = piece9_0aaaab := by decide +kernel
@[expose] def plan9_0aaaab : Plan := (.pay 14268330696828370)
theorem leaf9_0aaaab : check false plan9_0aaaab ⟨607939198976,666256801792,1117782016,2235564032⟩ piece9_0aaaab = true :=
  by decide +kernel

@[expose] def plan9_0aaaa : Plan := .branch true plan9_0aaaaa plan9_0aaaab
theorem leaf9_0aaaa : check false plan9_0aaaa ⟨607939198976,666256801792,0,2235564032⟩ piece9_0aaaa = true :=
  fork_pass (by decide +kernel) eq9_0aaaaa eq9_0aaaab leaf9_0aaaaa leaf9_0aaaab

@[expose] def piece9_0aaab : ℕ := eval% splitWord true true piece9_0aaa
theorem eq9_0aaab : splitWord true true piece9_0aaa = piece9_0aaab := by decide +kernel
@[expose] def plan9_0aaab : Plan := (.pay 13554124344376553)
theorem leaf9_0aaab : check false plan9_0aaab ⟨607939198976,666256801792,2235564032,4471128064⟩ piece9_0aaab = true :=
  by decide +kernel

@[expose] def plan9_0aaa : Plan := .branch true plan9_0aaaa plan9_0aaab
theorem leaf9_0aaa : check false plan9_0aaa ⟨607939198976,666256801792,0,4471128064⟩ piece9_0aaa = true :=
  fork_pass (by decide +kernel) eq9_0aaaa eq9_0aaab leaf9_0aaaa leaf9_0aaab

@[expose] def piece9_0aab : ℕ := eval% splitWord true true piece9_0aa
theorem eq9_0aab : splitWord true true piece9_0aa = piece9_0aab := by decide +kernel
@[expose] def plan9_0aab : Plan := (.pay 28190366862662894)
theorem leaf9_0aab : check false plan9_0aab ⟨607939198976,666256801792,4471128064,8942256128⟩ piece9_0aab = true :=
  by decide +kernel

@[expose] def plan9_0aa : Plan := .branch true plan9_0aaa plan9_0aab
theorem leaf9_0aa : check false plan9_0aa ⟨607939198976,666256801792,0,8942256128⟩ piece9_0aa = true :=
  fork_pass (by decide +kernel) eq9_0aaa eq9_0aab leaf9_0aaa leaf9_0aab

@[expose] def piece9_0ab : ℕ := eval% splitWord true true piece9_0a
theorem eq9_0ab : splitWord true true piece9_0a = piece9_0ab := by decide +kernel
@[expose] def plan9_0ab : Plan := (.pay 6074417042321856)
theorem leaf9_0ab : check false plan9_0ab ⟨607939198976,666256801792,8942256128,17884512256⟩ piece9_0ab = true :=
  by decide +kernel

@[expose] def plan9_0a : Plan := .branch true plan9_0aa plan9_0ab
theorem leaf9_0a : check false plan9_0a ⟨607939198976,666256801792,0,17884512256⟩ piece9_0a = true :=
  fork_pass (by decide +kernel) eq9_0aa eq9_0ab leaf9_0aa leaf9_0ab

@[expose] def piece9_0b : ℕ := eval% splitWord true true base9_0
theorem eq9_0b : splitWord true true base9_0 = piece9_0b := by decide +kernel
@[expose] def plan9_0b : Plan := (.branch true (.curve 537) (.branch true (.branch true (.curve 1056) (.branch false (.curve 1292) (.curve 1405))) (.curve 820)))
theorem leaf9_0b : check false plan9_0b ⟨607939198976,666256801792,17884512256,35769024512⟩ piece9_0b = true :=
  by decide +kernel

@[expose] def plan9_0 : Plan := .branch true plan9_0a plan9_0b
theorem leaf9_0 : check false plan9_0 ⟨607939198976,666256801792,0,35769024512⟩ base9_0 = true :=
  fork_pass (by decide +kernel) eq9_0a eq9_0b leaf9_0a leaf9_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
