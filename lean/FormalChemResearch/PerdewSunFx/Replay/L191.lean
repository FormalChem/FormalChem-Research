module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F127
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F127
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece23_0a : ℕ := eval% splitWord true false base23_0
theorem eq23_0a : splitWord true false base23_0 = piece23_0a := by decide +kernel
@[expose] def piece23_0aa : ℕ := eval% splitWord true false piece23_0a
theorem eq23_0aa : splitWord true false piece23_0a = piece23_0aa := by decide +kernel
@[expose] def piece23_0aaa : ℕ := eval% splitWord true false piece23_0aa
theorem eq23_0aaa : splitWord true false piece23_0aa = piece23_0aaa := by decide +kernel
@[expose] def piece23_0aaaa : ℕ := eval% splitWord true false piece23_0aaa
theorem eq23_0aaaa : splitWord true false piece23_0aaa = piece23_0aaaa := by decide +kernel
@[expose] def piece23_0aaaaa : ℕ := eval% splitWord true false piece23_0aaaa
theorem eq23_0aaaaa : splitWord true false piece23_0aaaa = piece23_0aaaaa := by decide +kernel
@[expose] def piece23_0aaaaaa : ℕ := eval% splitWord true false piece23_0aaaaa
theorem eq23_0aaaaaa : splitWord true false piece23_0aaaaa = piece23_0aaaaaa := by decide +kernel
@[expose] def piece23_0aaaaaaa : ℕ := eval% splitWord true false piece23_0aaaaaa
theorem eq23_0aaaaaaa : splitWord true false piece23_0aaaaaa = piece23_0aaaaaaa := by decide +kernel
@[expose] def piece23_0aaaaaaaa : ℕ := eval% splitWord true false piece23_0aaaaaaa
theorem eq23_0aaaaaaaa : splitWord true false piece23_0aaaaaaa = piece23_0aaaaaaaa := by decide +kernel
@[expose] def piece23_0aaaaaaaaa : ℕ := eval% splitWord true false piece23_0aaaaaaaa
theorem eq23_0aaaaaaaaa : splitWord true false piece23_0aaaaaaaa = piece23_0aaaaaaaaa := by decide +kernel
@[expose] def piece23_0aaaaaaaaaa : ℕ := eval% splitWord true false piece23_0aaaaaaaaa
theorem eq23_0aaaaaaaaaa : splitWord true false piece23_0aaaaaaaaa = piece23_0aaaaaaaaaa := by decide +kernel
@[expose] def plan23_0aaaaaaaaaa : Plan := (.branch true (.branch true (.branch true (.branch true (.branch true (.branch true .tail (.curve 3321)) (.curve 3320)) (.curve 3309)) (.curve 3277)) (.curve 3207)) (.curve 3075))
theorem leaf23_0aaaaaaaaaa : check false plan23_0aaaaaaaaaa ⟨1096961490944,1099511627776,0,34930688⟩ piece23_0aaaaaaaaaa = true :=
  by decide +kernel

@[expose] def piece23_0aaaaaaaaab : ℕ := eval% splitWord true true piece23_0aaaaaaaaa
theorem eq23_0aaaaaaaaab : splitWord true true piece23_0aaaaaaaaa = piece23_0aaaaaaaaab := by decide +kernel
@[expose] def plan23_0aaaaaaaaab : Plan := (.curve 2890)
theorem leaf23_0aaaaaaaaab : check false plan23_0aaaaaaaaab ⟨1096961490944,1099511627776,34930688,69861376⟩ piece23_0aaaaaaaaab = true :=
  by decide +kernel

@[expose] def plan23_0aaaaaaaaa : Plan := .branch true plan23_0aaaaaaaaaa plan23_0aaaaaaaaab
theorem leaf23_0aaaaaaaaa : check false plan23_0aaaaaaaaa ⟨1096961490944,1099511627776,0,69861376⟩ piece23_0aaaaaaaaa = true :=
  fork_pass (by decide +kernel) eq23_0aaaaaaaaaa eq23_0aaaaaaaaab leaf23_0aaaaaaaaaa leaf23_0aaaaaaaaab

@[expose] def piece23_0aaaaaaaab : ℕ := eval% splitWord true true piece23_0aaaaaaaa
theorem eq23_0aaaaaaaab : splitWord true true piece23_0aaaaaaaa = piece23_0aaaaaaaab := by decide +kernel
@[expose] def plan23_0aaaaaaaab : Plan := (.curve 2712)
theorem leaf23_0aaaaaaaab : check false plan23_0aaaaaaaab ⟨1096961490944,1099511627776,69861376,139722752⟩ piece23_0aaaaaaaab = true :=
  by decide +kernel

@[expose] def plan23_0aaaaaaaa : Plan := .branch true plan23_0aaaaaaaaa plan23_0aaaaaaaab
theorem leaf23_0aaaaaaaa : check false plan23_0aaaaaaaa ⟨1096961490944,1099511627776,0,139722752⟩ piece23_0aaaaaaaa = true :=
  fork_pass (by decide +kernel) eq23_0aaaaaaaaa eq23_0aaaaaaaab leaf23_0aaaaaaaaa leaf23_0aaaaaaaab

@[expose] def piece23_0aaaaaaab : ℕ := eval% splitWord true true piece23_0aaaaaaa
theorem eq23_0aaaaaaab : splitWord true true piece23_0aaaaaaa = piece23_0aaaaaaab := by decide +kernel
@[expose] def plan23_0aaaaaaab : Plan := (.curve 2482)
theorem leaf23_0aaaaaaab : check false plan23_0aaaaaaab ⟨1096961490944,1099511627776,139722752,279445504⟩ piece23_0aaaaaaab = true :=
  by decide +kernel

@[expose] def plan23_0aaaaaaa : Plan := .branch true plan23_0aaaaaaaa plan23_0aaaaaaab
theorem leaf23_0aaaaaaa : check false plan23_0aaaaaaa ⟨1096961490944,1099511627776,0,279445504⟩ piece23_0aaaaaaa = true :=
  fork_pass (by decide +kernel) eq23_0aaaaaaaa eq23_0aaaaaaab leaf23_0aaaaaaaa leaf23_0aaaaaaab

@[expose] def piece23_0aaaaaab : ℕ := eval% splitWord true true piece23_0aaaaaa
theorem eq23_0aaaaaab : splitWord true true piece23_0aaaaaa = piece23_0aaaaaab := by decide +kernel
@[expose] def plan23_0aaaaaab : Plan := (.curve 2219)
theorem leaf23_0aaaaaab : check false plan23_0aaaaaab ⟨1096961490944,1099511627776,279445504,558891008⟩ piece23_0aaaaaab = true :=
  by decide +kernel

@[expose] def plan23_0aaaaaa : Plan := .branch true plan23_0aaaaaaa plan23_0aaaaaab
theorem leaf23_0aaaaaa : check false plan23_0aaaaaa ⟨1096961490944,1099511627776,0,558891008⟩ piece23_0aaaaaa = true :=
  fork_pass (by decide +kernel) eq23_0aaaaaaa eq23_0aaaaaab leaf23_0aaaaaaa leaf23_0aaaaaab

@[expose] def piece23_0aaaaab : ℕ := eval% splitWord true true piece23_0aaaaa
theorem eq23_0aaaaab : splitWord true true piece23_0aaaaa = piece23_0aaaaab := by decide +kernel
@[expose] def plan23_0aaaaab : Plan := (.curve 1904)
theorem leaf23_0aaaaab : check false plan23_0aaaaab ⟨1096961490944,1099511627776,558891008,1117782016⟩ piece23_0aaaaab = true :=
  by decide +kernel

@[expose] def plan23_0aaaaa : Plan := .branch true plan23_0aaaaaa plan23_0aaaaab
theorem leaf23_0aaaaa : check false plan23_0aaaaa ⟨1096961490944,1099511627776,0,1117782016⟩ piece23_0aaaaa = true :=
  fork_pass (by decide +kernel) eq23_0aaaaaa eq23_0aaaaab leaf23_0aaaaaa leaf23_0aaaaab

@[expose] def piece23_0aaaab : ℕ := eval% splitWord true true piece23_0aaaa
theorem eq23_0aaaab : splitWord true true piece23_0aaaa = piece23_0aaaab := by decide +kernel
@[expose] def plan23_0aaaab : Plan := (.curve 1567)
theorem leaf23_0aaaab : check false plan23_0aaaab ⟨1096961490944,1099511627776,1117782016,2235564032⟩ piece23_0aaaab = true :=
  by decide +kernel

@[expose] def plan23_0aaaa : Plan := .branch true plan23_0aaaaa plan23_0aaaab
theorem leaf23_0aaaa : check false plan23_0aaaa ⟨1096961490944,1099511627776,0,2235564032⟩ piece23_0aaaa = true :=
  fork_pass (by decide +kernel) eq23_0aaaaa eq23_0aaaab leaf23_0aaaaa leaf23_0aaaab

@[expose] def piece23_0aaab : ℕ := eval% splitWord true true piece23_0aaa
theorem eq23_0aaab : splitWord true true piece23_0aaa = piece23_0aaab := by decide +kernel
@[expose] def plan23_0aaab : Plan := (.curve 1167)
theorem leaf23_0aaab : check false plan23_0aaab ⟨1096961490944,1099511627776,2235564032,4471128064⟩ piece23_0aaab = true :=
  by decide +kernel

@[expose] def plan23_0aaa : Plan := .branch true plan23_0aaaa plan23_0aaab
theorem leaf23_0aaa : check false plan23_0aaa ⟨1096961490944,1099511627776,0,4471128064⟩ piece23_0aaa = true :=
  fork_pass (by decide +kernel) eq23_0aaaa eq23_0aaab leaf23_0aaaa leaf23_0aaab

@[expose] def piece23_0aab : ℕ := eval% splitWord true true piece23_0aa
theorem eq23_0aab : splitWord true true piece23_0aa = piece23_0aab := by decide +kernel
@[expose] def plan23_0aab : Plan := (.curve 799)
theorem leaf23_0aab : check false plan23_0aab ⟨1096961490944,1099511627776,4471128064,8942256128⟩ piece23_0aab = true :=
  by decide +kernel

@[expose] def plan23_0aa : Plan := .branch true plan23_0aaa plan23_0aab
theorem leaf23_0aa : check false plan23_0aa ⟨1096961490944,1099511627776,0,8942256128⟩ piece23_0aa = true :=
  fork_pass (by decide +kernel) eq23_0aaa eq23_0aab leaf23_0aaa leaf23_0aab

@[expose] def piece23_0ab : ℕ := eval% splitWord true true piece23_0a
theorem eq23_0ab : splitWord true true piece23_0a = piece23_0ab := by decide +kernel
@[expose] def plan23_0ab : Plan := .plain
theorem leaf23_0ab : check false plan23_0ab ⟨1096961490944,1099511627776,8942256128,17884512256⟩ piece23_0ab = true :=
  by decide +kernel

@[expose] def plan23_0a : Plan := .branch true plan23_0aa plan23_0ab
theorem leaf23_0a : check false plan23_0a ⟨1096961490944,1099511627776,0,17884512256⟩ piece23_0a = true :=
  fork_pass (by decide +kernel) eq23_0aa eq23_0ab leaf23_0aa leaf23_0ab

@[expose] def piece23_0b : ℕ := eval% splitWord true true base23_0
theorem eq23_0b : splitWord true true base23_0 = piece23_0b := by decide +kernel
@[expose] def plan23_0b : Plan := .plain
theorem leaf23_0b : check false plan23_0b ⟨1096961490944,1099511627776,17884512256,35769024512⟩ piece23_0b = true :=
  by decide +kernel

@[expose] def plan23_0 : Plan := .branch true plan23_0a plan23_0b
theorem leaf23_0 : check false plan23_0 ⟨1096961490944,1099511627776,0,35769024512⟩ base23_0 = true :=
  fork_pass (by decide +kernel) eq23_0a eq23_0b leaf23_0a leaf23_0b

end FormalChemResearch.PerdewSunFx.D128.Replay
