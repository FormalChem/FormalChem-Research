module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F016
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F016
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece2_1a : ℕ := eval% splitWord true false base2_1
theorem eq2_1a : splitWord true false base2_1 = piece2_1a := by decide +kernel
@[expose] def piece2_1aa : ℕ := eval% splitWord true false piece2_1a
theorem eq2_1aa : splitWord true false piece2_1a = piece2_1aa := by decide +kernel
@[expose] def plan2_1aa : Plan := (.branch true (.branch true (.curve 1050) (.branch false (.curve 1285) (.curve 1399))) (.branch true (.branch false (.curve 1231) (.curve 1346)) (.curve 1173)))
theorem leaf2_1aa : check false plan2_1aa ⟨142740553728,213339078656,35769024512,44728057856⟩ piece2_1aa = true :=
  by decide +kernel

@[expose] def piece2_1ab : ℕ := eval% splitWord true true piece2_1a
theorem eq2_1ab : splitWord true true piece2_1a = piece2_1ab := by decide +kernel
@[expose] def piece2_1aba : ℕ := eval% splitWord true false piece2_1ab
theorem eq2_1aba : splitWord true false piece2_1ab = piece2_1aba := by decide +kernel
@[expose] def plan2_1aba : Plan := (.branch true (.curve 1053) (.branch false (.curve 1289) (.curve 1404)))
theorem leaf2_1aba : check false plan2_1aba ⟨142740553728,213339078656,44728057856,49207574528⟩ piece2_1aba = true :=
  by decide +kernel

@[expose] def piece2_1abb : ℕ := eval% splitWord true true piece2_1ab
theorem eq2_1abb : splitWord true true piece2_1ab = piece2_1abb := by decide +kernel
@[expose] def plan2_1abb : Plan := (.branch true (.curve 1065) (.branch false (.branch true (.curve 1752) (.branch false (.curve 1962) (.curve 2047))) (.curve 1413)))
theorem leaf2_1abb : check false plan2_1abb ⟨142740553728,213339078656,49207574528,53687091200⟩ piece2_1abb = true :=
  by decide +kernel

@[expose] def plan2_1ab : Plan := .branch true plan2_1aba plan2_1abb
theorem leaf2_1ab : check false plan2_1ab ⟨142740553728,213339078656,44728057856,53687091200⟩ piece2_1ab = true :=
  fork_pass (by decide +kernel) eq2_1aba eq2_1abb leaf2_1aba leaf2_1abb

@[expose] def plan2_1a : Plan := .branch true plan2_1aa plan2_1ab
theorem leaf2_1a : check false plan2_1a ⟨142740553728,213339078656,35769024512,53687091200⟩ piece2_1a = true :=
  fork_pass (by decide +kernel) eq2_1aa eq2_1ab leaf2_1aa leaf2_1ab

@[expose] def piece2_1b : ℕ := eval% splitWord true true base2_1
theorem eq2_1b : splitWord true true base2_1 = piece2_1b := by decide +kernel
@[expose] def piece2_1ba : ℕ := eval% splitWord true false piece2_1b
theorem eq2_1ba : splitWord true false piece2_1b = piece2_1ba := by decide +kernel
@[expose] def plan2_1ba : Plan := (.branch true (.branch true (.branch false (.curve 1229) (.curve 1345)) (.branch false (.curve 1287) (.curve 1401))) (.branch false (.curve 873) (.branch true (.curve 1472) (.curve 1551))))
theorem leaf2_1ba : check false plan2_1ba ⟨142740553728,213339078656,53687091200,62646124544⟩ piece2_1ba = true :=
  by decide +kernel

@[expose] def piece2_1bb : ℕ := eval% splitWord true true piece2_1b
theorem eq2_1bb : splitWord true true piece2_1b = piece2_1bb := by decide +kernel
@[expose] def piece2_1bba : ℕ := eval% splitWord true false piece2_1bb
theorem eq2_1bba : splitWord true false piece2_1bb = piece2_1bba := by decide +kernel
@[expose] def plan2_1bba : Plan := (.branch false (.branch true (.curve 1431) (.curve 1516)) (.curve 928))
theorem leaf2_1bba : check false plan2_1bba ⟨142740553728,213339078656,62646124544,67125641216⟩ piece2_1bba = true :=
  by decide +kernel

@[expose] def piece2_1bbb : ℕ := eval% splitWord true true piece2_1bb
theorem eq2_1bbb : splitWord true true piece2_1bb = piece2_1bbb := by decide +kernel
@[expose] def piece2_1bbba : ℕ := eval% splitWord false false piece2_1bbb
theorem eq2_1bbba : splitWord false false piece2_1bbb = piece2_1bbba := by decide +kernel
@[expose] def piece2_1bbbaa : ℕ := eval% splitWord true false piece2_1bbba
theorem eq2_1bbbaa : splitWord true false piece2_1bbba = piece2_1bbbaa := by decide +kernel
@[expose] def plan2_1bbbaa : Plan := (.branch false (.curve 1587) (.branch true (.curve 2111) (.branch false (.curve 2270) (.branch true (.curve 2634) (.branch false (.curve 2763) (.curve 2832))))))
theorem leaf2_1bbbaa : check false plan2_1bbbaa ⟨142740553728,178039816192,67125641216,69365399552⟩ piece2_1bbbaa = true :=
  by decide +kernel

@[expose] def piece2_1bbbab : ℕ := eval% splitWord true true piece2_1bbba
theorem eq2_1bbbab : splitWord true true piece2_1bbba = piece2_1bbbab := by decide +kernel
@[expose] def plan2_1bbbab : Plan := (.branch false (.branch true (.curve 2091) (.curve 2169)) (.branch true (.branch false (.branch true (.curve 2587) (.curve 2658)) (.curve 2328)) (.branch false (.curve 2282) (.curve 2371))))
theorem leaf2_1bbbab : check false plan2_1bbbab ⟨142740553728,178039816192,69365399552,71605157888⟩ piece2_1bbbab = true :=
  by decide +kernel

@[expose] def plan2_1bbba : Plan := .branch true plan2_1bbbaa plan2_1bbbab
theorem leaf2_1bbba : check false plan2_1bbba ⟨142740553728,178039816192,67125641216,71605157888⟩ piece2_1bbba = true :=
  fork_pass (by decide +kernel) eq2_1bbbaa eq2_1bbbab leaf2_1bbbaa leaf2_1bbbab

@[expose] def piece2_1bbbb : ℕ := eval% splitWord false true piece2_1bbb
theorem eq2_1bbbb : splitWord false true piece2_1bbb = piece2_1bbbb := by decide +kernel
@[expose] def plan2_1bbbb : Plan := (.branch true (.branch false (.branch true (.curve 2081) (.curve 2159)) (.curve 1670)) (.curve 1556))
theorem leaf2_1bbbb : check false plan2_1bbbb ⟨178039816192,213339078656,67125641216,71605157888⟩ piece2_1bbbb = true :=
  by decide +kernel

@[expose] def plan2_1bbb : Plan := .branch false plan2_1bbba plan2_1bbbb
theorem leaf2_1bbb : check false plan2_1bbb ⟨142740553728,213339078656,67125641216,71605157888⟩ piece2_1bbb = true :=
  fork_pass (by decide +kernel) eq2_1bbba eq2_1bbbb leaf2_1bbba leaf2_1bbbb

@[expose] def plan2_1bb : Plan := .branch true plan2_1bba plan2_1bbb
theorem leaf2_1bb : check false plan2_1bb ⟨142740553728,213339078656,62646124544,71605157888⟩ piece2_1bb = true :=
  fork_pass (by decide +kernel) eq2_1bba eq2_1bbb leaf2_1bba leaf2_1bbb

@[expose] def plan2_1b : Plan := .branch true plan2_1ba plan2_1bb
theorem leaf2_1b : check false plan2_1b ⟨142740553728,213339078656,53687091200,71605157888⟩ piece2_1b = true :=
  fork_pass (by decide +kernel) eq2_1ba eq2_1bb leaf2_1ba leaf2_1bb

@[expose] def plan2_1 : Plan := .branch true plan2_1a plan2_1b
theorem leaf2_1 : check false plan2_1 ⟨142740553728,213339078656,35769024512,71605157888⟩ base2_1 = true :=
  fork_pass (by decide +kernel) eq2_1a eq2_1b leaf2_1a leaf2_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
