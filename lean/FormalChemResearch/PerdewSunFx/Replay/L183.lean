module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F123
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F123
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece19_0a : ℕ := eval% splitWord true false base19_0
theorem eq19_0a : splitWord true false base19_0 = piece19_0a := by decide +kernel
@[expose] def piece19_0aa : ℕ := eval% splitWord true false piece19_0a
theorem eq19_0aa : splitWord true false piece19_0a = piece19_0aa := by decide +kernel
@[expose] def piece19_0aaa : ℕ := eval% splitWord true false piece19_0aa
theorem eq19_0aaa : splitWord true false piece19_0aa = piece19_0aaa := by decide +kernel
@[expose] def piece19_0aaaa : ℕ := eval% splitWord true false piece19_0aaa
theorem eq19_0aaaa : splitWord true false piece19_0aaa = piece19_0aaaa := by decide +kernel
@[expose] def piece19_0aaaaa : ℕ := eval% splitWord true false piece19_0aaaa
theorem eq19_0aaaaa : splitWord true false piece19_0aaaa = piece19_0aaaaa := by decide +kernel
@[expose] def piece19_0aaaaaa : ℕ := eval% splitWord true false piece19_0aaaaa
theorem eq19_0aaaaaa : splitWord true false piece19_0aaaaa = piece19_0aaaaaa := by decide +kernel
@[expose] def piece19_0aaaaaaa : ℕ := eval% splitWord true false piece19_0aaaaaa
theorem eq19_0aaaaaaa : splitWord true false piece19_0aaaaaa = piece19_0aaaaaaa := by decide +kernel
@[expose] def plan19_0aaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.pay 103909938742341043)) (.pay 155222587271110323)) (.pay 274402672842871916)) (.pay 218134691577858268)) (.pay 576533789071300901)) (.pay 1588019230924144197))
theorem leaf19_0aaaaaaa : check false plan19_0aaaaaaa ⟨1039046541312,1060320051200,0,279445504⟩ piece19_0aaaaaaa = true :=
  by decide +kernel

@[expose] def piece19_0aaaaaab : ℕ := eval% splitWord true true piece19_0aaaaaa
theorem eq19_0aaaaaab : splitWord true true piece19_0aaaaaa = piece19_0aaaaaab := by decide +kernel
@[expose] def plan19_0aaaaaab : Plan := (.pay 1508429089569827611)
theorem leaf19_0aaaaaab : check false plan19_0aaaaaab ⟨1039046541312,1060320051200,279445504,558891008⟩ piece19_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan19_0aaaaaa : Plan := .branch true plan19_0aaaaaaa plan19_0aaaaaab
theorem leaf19_0aaaaaa : check false plan19_0aaaaaa ⟨1039046541312,1060320051200,0,558891008⟩ piece19_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq19_0aaaaaaa eq19_0aaaaaab leaf19_0aaaaaaa leaf19_0aaaaaab

@[expose] def piece19_0aaaaab : ℕ := eval% splitWord true true piece19_0aaaaa
theorem eq19_0aaaaab : splitWord true true piece19_0aaaaa = piece19_0aaaaab := by decide +kernel
@[expose] def plan19_0aaaaab : Plan := (.pay 3137320285593500275)
theorem leaf19_0aaaaab : check false plan19_0aaaaab ⟨1039046541312,1060320051200,558891008,1117782016⟩ piece19_0aaaaab = true :=
  by decide +kernel

@[expose] def plan19_0aaaaa : Plan := .branch true plan19_0aaaaaa plan19_0aaaaab
theorem leaf19_0aaaaa : check false plan19_0aaaaa ⟨1039046541312,1060320051200,0,1117782016⟩ piece19_0aaaaa = true :=
  fork_pass (by decide +kernel) eq19_0aaaaaa eq19_0aaaaab leaf19_0aaaaaa leaf19_0aaaaab

@[expose] def piece19_0aaaab : ℕ := eval% splitWord true true piece19_0aaaa
theorem eq19_0aaaab : splitWord true true piece19_0aaaa = piece19_0aaaab := by decide +kernel
@[expose] def plan19_0aaaab : Plan := (.pay 340395291906352203)
theorem leaf19_0aaaab : check false plan19_0aaaab ⟨1039046541312,1060320051200,1117782016,2235564032⟩ piece19_0aaaab = true :=
  by decide +kernel

@[expose] def plan19_0aaaa : Plan := .branch true plan19_0aaaaa plan19_0aaaab
theorem leaf19_0aaaa : check false plan19_0aaaa ⟨1039046541312,1060320051200,0,2235564032⟩ piece19_0aaaa = true :=
  fork_pass (by decide +kernel) eq19_0aaaaa eq19_0aaaab leaf19_0aaaaa leaf19_0aaaab

@[expose] def piece19_0aaab : ℕ := eval% splitWord true true piece19_0aaa
theorem eq19_0aaab : splitWord true true piece19_0aaa = piece19_0aaab := by decide +kernel
@[expose] def plan19_0aaab : Plan := (.pay 10786287252103241)
theorem leaf19_0aaab : check false plan19_0aaab ⟨1039046541312,1060320051200,2235564032,4471128064⟩ piece19_0aaab = true :=
  by decide +kernel

@[expose] def plan19_0aaa : Plan := .branch true plan19_0aaaa plan19_0aaab
theorem leaf19_0aaa : check false plan19_0aaa ⟨1039046541312,1060320051200,0,4471128064⟩ piece19_0aaa = true :=
  fork_pass (by decide +kernel) eq19_0aaaa eq19_0aaab leaf19_0aaaa leaf19_0aaab

@[expose] def piece19_0aab : ℕ := eval% splitWord true true piece19_0aa
theorem eq19_0aab : splitWord true true piece19_0aa = piece19_0aab := by decide +kernel
@[expose] def plan19_0aab : Plan := (.pay 369393570819720)
theorem leaf19_0aab : check false plan19_0aab ⟨1039046541312,1060320051200,4471128064,8942256128⟩ piece19_0aab = true :=
  by decide +kernel

@[expose] def plan19_0aa : Plan := .branch true plan19_0aaa plan19_0aab
theorem leaf19_0aa : check false plan19_0aa ⟨1039046541312,1060320051200,0,8942256128⟩ piece19_0aa = true :=
  fork_pass (by decide +kernel) eq19_0aaa eq19_0aab leaf19_0aaa leaf19_0aab

@[expose] def piece19_0ab : ℕ := eval% splitWord true true piece19_0a
theorem eq19_0ab : splitWord true true piece19_0a = piece19_0ab := by decide +kernel
@[expose] def plan19_0ab : Plan := (.branch true (.pay 36666082744609) (.branch false (.pay 19572749500123) (.curve 955)))
theorem leaf19_0ab : check false plan19_0ab ⟨1039046541312,1060320051200,8942256128,17884512256⟩ piece19_0ab = true :=
  by decide +kernel

@[expose] def plan19_0a : Plan := .branch true plan19_0aa plan19_0ab
theorem leaf19_0a : check false plan19_0a ⟨1039046541312,1060320051200,0,17884512256⟩ piece19_0a = true :=
  fork_pass (by decide +kernel) eq19_0aa eq19_0ab leaf19_0aa leaf19_0ab

@[expose] def piece19_0b : ℕ := eval% splitWord true true base19_0
theorem eq19_0b : splitWord true true base19_0 = piece19_0b := by decide +kernel
@[expose] def plan19_0b : Plan := (.branch true (.curve 545) (.curve 611))
theorem leaf19_0b : check false plan19_0b ⟨1039046541312,1060320051200,17884512256,35769024512⟩ piece19_0b = true :=
  by decide +kernel

@[expose] def plan19_0 : Plan := .branch true plan19_0a plan19_0b
theorem leaf19_0 : check false plan19_0 ⟨1039046541312,1060320051200,0,35769024512⟩ base19_0 = true :=
  fork_pass (by decide +kernel) eq19_0a eq19_0b leaf19_0a leaf19_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
