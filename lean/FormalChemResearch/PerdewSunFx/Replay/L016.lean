module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F008
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F008
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece1_1a : ℕ := eval% splitWord true false base1_1
theorem eq1_1a : splitWord true false base1_1 = piece1_1a := by decide +kernel
@[expose] def piece1_1aa : ℕ := eval% splitWord true false piece1_1a
theorem eq1_1aa : splitWord true false piece1_1a = piece1_1aa := by decide +kernel
@[expose] def piece1_1aaa : ℕ := eval% splitWord true false piece1_1aa
theorem eq1_1aaa : splitWord true false piece1_1aa = piece1_1aaa := by decide +kernel
@[expose] def piece1_1aaaa : ℕ := eval% splitWord true false piece1_1aaa
theorem eq1_1aaaa : splitWord true false piece1_1aaa = piece1_1aaaa := by decide +kernel
@[expose] def plan1_1aaaa : Plan := (.branch false (.curve 1227) (.curve 1344))
theorem leaf1_1aaaa : check false plan1_1aaaa ⟨71538049024,142740553728,35769024512,38008782848⟩ piece1_1aaaa = true :=
  by decide +kernel

@[expose] def piece1_1aaab : ℕ := eval% splitWord true true piece1_1aaa
theorem eq1_1aaab : splitWord true true piece1_1aaa = piece1_1aaab := by decide +kernel
@[expose] def plan1_1aaab : Plan := (.branch false (.branch true (.branch false (.curve 1923) (.curve 1992)) (.branch false (.curve 1959) (.curve 2044))) (.branch true (.branch false (.curve 1942) (.curve 2019)) (.curve 1894)))
theorem leaf1_1aaab : check false plan1_1aaab ⟨71538049024,142740553728,38008782848,40248541184⟩ piece1_1aaab = true :=
  by decide +kernel

@[expose] def plan1_1aaa : Plan := .branch true plan1_1aaaa plan1_1aaab
theorem leaf1_1aaa : check false plan1_1aaa ⟨71538049024,142740553728,35769024512,40248541184⟩ piece1_1aaa = true :=
  fork_pass (by decide +kernel) eq1_1aaaa eq1_1aaab leaf1_1aaaa leaf1_1aaab

@[expose] def piece1_1aab : ℕ := eval% splitWord true true piece1_1aa
theorem eq1_1aab : splitWord true true piece1_1aa = piece1_1aab := by decide +kernel
@[expose] def plan1_1aab : Plan := (.branch true (.curve 1059) (.curve 1172))
theorem leaf1_1aab : check false plan1_1aab ⟨71538049024,142740553728,40248541184,44728057856⟩ piece1_1aab = true :=
  by decide +kernel

@[expose] def plan1_1aa : Plan := .branch true plan1_1aaa plan1_1aab
theorem leaf1_1aa : check false plan1_1aa ⟨71538049024,142740553728,35769024512,44728057856⟩ piece1_1aa = true :=
  fork_pass (by decide +kernel) eq1_1aaa eq1_1aab leaf1_1aaa leaf1_1aab

@[expose] def piece1_1ab : ℕ := eval% splitWord true true piece1_1a
theorem eq1_1ab : splitWord true true piece1_1a = piece1_1ab := by decide +kernel
@[expose] def piece1_1aba : ℕ := eval% splitWord true false piece1_1ab
theorem eq1_1aba : splitWord true false piece1_1ab = piece1_1aba := by decide +kernel
@[expose] def plan1_1aba : Plan := (.branch true (.curve 1052) (.branch false (.branch true (.curve 1748) (.curve 1844)) (.curve 1403)))
theorem leaf1_1aba : check false plan1_1aba ⟨71538049024,142740553728,44728057856,49207574528⟩ piece1_1aba = true :=
  by decide +kernel

@[expose] def piece1_1abb : ℕ := eval% splitWord true true piece1_1ab
theorem eq1_1abb : splitWord true true piece1_1ab = piece1_1abb := by decide +kernel
@[expose] def piece1_1abba : ℕ := eval% splitWord true false piece1_1abb
theorem eq1_1abba : splitWord true false piece1_1abb = piece1_1abba := by decide +kernel
@[expose] def plan1_1abba : Plan := (.branch false (.branch true (.curve 1726) (.branch false (.curve 1954) (.curve 2037))) (.branch true (.curve 1774) (.curve 1874)))
theorem leaf1_1abba : check false plan1_1abba ⟨71538049024,142740553728,49207574528,51447332864⟩ piece1_1abba = true :=
  by decide +kernel

@[expose] def piece1_1abbb : ℕ := eval% splitWord true true piece1_1abb
theorem eq1_1abbb : splitWord true true piece1_1abb = piece1_1abbb := by decide +kernel
@[expose] def plan1_1abbb : Plan := (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 2492) (.branch true (.curve 2850) (.curve 2876))) (.curve 2437)) (.curve 1996)) (.curve 1848)) (.curve 1412))
theorem leaf1_1abbb : check false plan1_1abbb ⟨71538049024,142740553728,51447332864,53687091200⟩ piece1_1abbb = true :=
  by decide +kernel

@[expose] def plan1_1abb : Plan := .branch true plan1_1abba plan1_1abbb
theorem leaf1_1abb : check false plan1_1abb ⟨71538049024,142740553728,49207574528,53687091200⟩ piece1_1abb = true :=
  fork_pass (by decide +kernel) eq1_1abba eq1_1abbb leaf1_1abba leaf1_1abbb

@[expose] def plan1_1ab : Plan := .branch true plan1_1aba plan1_1abb
theorem leaf1_1ab : check false plan1_1ab ⟨71538049024,142740553728,44728057856,53687091200⟩ piece1_1ab = true :=
  fork_pass (by decide +kernel) eq1_1aba eq1_1abb leaf1_1aba leaf1_1abb

@[expose] def plan1_1a : Plan := .branch true plan1_1aa plan1_1ab
theorem leaf1_1a : check false plan1_1a ⟨71538049024,142740553728,35769024512,53687091200⟩ piece1_1a = true :=
  fork_pass (by decide +kernel) eq1_1aa eq1_1ab leaf1_1aa leaf1_1ab

@[expose] def piece1_1b : ℕ := eval% splitWord true true base1_1
theorem eq1_1b : splitWord true true base1_1 = piece1_1b := by decide +kernel
@[expose] def piece1_1ba : ℕ := eval% splitWord true false piece1_1b
theorem eq1_1ba : splitWord true false piece1_1b = piece1_1ba := by decide +kernel
@[expose] def plan1_1ba : Plan := (.branch true (.branch true (.branch false (.curve 1228) (.branch true (.curve 1769) (.branch false (.curve 1967) (.curve 2053)))) (.branch false (.curve 1286) (.curve 1400))) (.curve 801))
theorem leaf1_1ba : check false plan1_1ba ⟨71538049024,142740553728,53687091200,62646124544⟩ piece1_1ba = true :=
  by decide +kernel

@[expose] def piece1_1bb : ℕ := eval% splitWord true true piece1_1b
theorem eq1_1bb : splitWord true true piece1_1b = piece1_1bb := by decide +kernel
@[expose] def piece1_1bba : ℕ := eval% splitWord true false piece1_1bb
theorem eq1_1bba : splitWord true false piece1_1bb = piece1_1bba := by decide +kernel
@[expose] def plan1_1bba : Plan := (.branch false (.branch true (.curve 1429) (.branch false (.curve 1610) (.curve 1676))) (.branch true (.curve 1460) (.branch false (.curve 1624) (.curve 1690))))
theorem leaf1_1bba : check false plan1_1bba ⟨71538049024,142740553728,62646124544,67125641216⟩ piece1_1bba = true :=
  by decide +kernel

@[expose] def piece1_1bbb : ℕ := eval% splitWord true true piece1_1bb
theorem eq1_1bbb : splitWord true true piece1_1bb = piece1_1bbb := by decide +kernel
@[expose] def plan1_1bbb : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 2075) (.curve 2149)) (.curve 1655)) (.curve 1526)) (.branch true (.curve 1482) (.curve 1555)))
theorem leaf1_1bbb : check false plan1_1bbb ⟨71538049024,142740553728,67125641216,71605157888⟩ piece1_1bbb = true :=
  by decide +kernel

@[expose] def plan1_1bb : Plan := .branch true plan1_1bba plan1_1bbb
theorem leaf1_1bb : check false plan1_1bb ⟨71538049024,142740553728,62646124544,71605157888⟩ piece1_1bb = true :=
  fork_pass (by decide +kernel) eq1_1bba eq1_1bbb leaf1_1bba leaf1_1bbb

@[expose] def plan1_1b : Plan := .branch true plan1_1ba plan1_1bb
theorem leaf1_1b : check false plan1_1b ⟨71538049024,142740553728,53687091200,71605157888⟩ piece1_1b = true :=
  fork_pass (by decide +kernel) eq1_1ba eq1_1bb leaf1_1ba leaf1_1bb

@[expose] def plan1_1 : Plan := .branch true plan1_1a plan1_1b
theorem leaf1_1 : check false plan1_1 ⟨71538049024,142740553728,35769024512,71605157888⟩ base1_1 = true :=
  fork_pass (by decide +kernel) eq1_1a eq1_1b leaf1_1a leaf1_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
