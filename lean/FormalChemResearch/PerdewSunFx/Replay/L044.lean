module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F025
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F025
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece3_1a : ℕ := eval% splitWord true false base3_1
theorem eq3_1a : splitWord true false base3_1 = piece3_1a := by decide +kernel
@[expose] def piece3_1aa : ℕ := eval% splitWord true false piece3_1a
theorem eq3_1aa : splitWord true false piece3_1a = piece3_1aa := by decide +kernel
@[expose] def piece3_1aaa : ℕ := eval% splitWord true false piece3_1aa
theorem eq3_1aaa : splitWord true false piece3_1aa = piece3_1aaa := by decide +kernel
@[expose] def plan3_1aaa : Plan := (.curve 732)
theorem leaf3_1aaa : check false plan3_1aaa ⟨213339078656,283065188352,35769024512,40248541184⟩ piece3_1aaa = true :=
  by decide +kernel

@[expose] def piece3_1aab : ℕ := eval% splitWord true true piece3_1aa
theorem eq3_1aab : splitWord true true piece3_1aa = piece3_1aab := by decide +kernel
@[expose] def plan3_1aab : Plan := (.branch true (.branch false (.curve 1232) (.curve 1347)) (.branch false (.branch true (.curve 1749) (.curve 1845)) (.branch true (.branch false (.curve 1943) (.curve 2020)) (.curve 1897))))
theorem leaf3_1aab : check false plan3_1aab ⟨213339078656,283065188352,40248541184,44728057856⟩ piece3_1aab = true :=
  by decide +kernel

@[expose] def plan3_1aa : Plan := .branch true plan3_1aaa plan3_1aab
theorem leaf3_1aa : check false plan3_1aa ⟨213339078656,283065188352,35769024512,44728057856⟩ piece3_1aa = true :=
  fork_pass (by decide +kernel) eq3_1aaa eq3_1aab leaf3_1aaa leaf3_1aab

@[expose] def piece3_1ab : ℕ := eval% splitWord true true piece3_1a
theorem eq3_1ab : splitWord true true piece3_1a = piece3_1ab := by decide +kernel
@[expose] def plan3_1ab : Plan := (.branch true (.branch true (.curve 1054) (.branch false (.curve 1290) (.branch true (.curve 1794) (.curve 1895)))) (.curve 809))
theorem leaf3_1ab : check false plan3_1ab ⟨213339078656,283065188352,44728057856,53687091200⟩ piece3_1ab = true :=
  by decide +kernel

@[expose] def plan3_1a : Plan := .branch true plan3_1aa plan3_1ab
theorem leaf3_1a : check false plan3_1a ⟨213339078656,283065188352,35769024512,53687091200⟩ piece3_1a = true :=
  fork_pass (by decide +kernel) eq3_1aa eq3_1ab leaf3_1aa leaf3_1ab

@[expose] def piece3_1b : ℕ := eval% splitWord true true base3_1
theorem eq3_1b : splitWord true true base3_1 = piece3_1b := by decide +kernel
@[expose] def piece3_1ba : ℕ := eval% splitWord true false piece3_1b
theorem eq3_1ba : splitWord true false piece3_1b = piece3_1ba := by decide +kernel
@[expose] def piece3_1baa : ℕ := eval% splitWord true false piece3_1ba
theorem eq3_1baa : splitWord true false piece3_1ba = piece3_1baa := by decide +kernel
@[expose] def plan3_1baa : Plan := (.branch false (.curve 842) (.branch true (.curve 1456) (.curve 1538)))
theorem leaf3_1baa : check false plan3_1baa ⟨213339078656,283065188352,53687091200,58166607872⟩ piece3_1baa = true :=
  by decide +kernel

@[expose] def piece3_1bab : ℕ := eval% splitWord true true piece3_1ba
theorem eq3_1bab : splitWord true true piece3_1ba = piece3_1bab := by decide +kernel
@[expose] def plan3_1bab : Plan := (.branch false (.curve 874) (.branch true (.curve 1474) (.branch false (.curve 1628) (.branch true (.curve 2130) (.curve 2206)))))
theorem leaf3_1bab : check false plan3_1bab ⟨213339078656,283065188352,58166607872,62646124544⟩ piece3_1bab = true :=
  by decide +kernel

@[expose] def plan3_1ba : Plan := .branch true plan3_1baa plan3_1bab
theorem leaf3_1ba : check false plan3_1ba ⟨213339078656,283065188352,53687091200,62646124544⟩ piece3_1ba = true :=
  fork_pass (by decide +kernel) eq3_1baa eq3_1bab leaf3_1baa leaf3_1bab

@[expose] def piece3_1bb : ℕ := eval% splitWord true true piece3_1b
theorem eq3_1bb : splitWord true true piece3_1b = piece3_1bb := by decide +kernel
@[expose] def piece3_1bba : ℕ := eval% splitWord true false piece3_1bb
theorem eq3_1bba : splitWord true false piece3_1bb = piece3_1bba := by decide +kernel
@[expose] def plan3_1bba : Plan := (.branch false (.curve 853) (.branch true (.curve 1461) (.curve 1543)))
theorem leaf3_1bba : check false plan3_1bba ⟨213339078656,283065188352,62646124544,67125641216⟩ piece3_1bba = true :=
  by decide +kernel

@[expose] def piece3_1bbb : ℕ := eval% splitWord true true piece3_1bb
theorem eq3_1bbb : splitWord true true piece3_1bb = piece3_1bbb := by decide +kernel
@[expose] def plan3_1bbb : Plan := (.branch false (.branch true (.curve 1448) (.curve 1528)) (.branch true (.curve 1484) (.branch false (.curve 1634) (.curve 1703))))
theorem leaf3_1bbb : check false plan3_1bbb ⟨213339078656,283065188352,67125641216,71605157888⟩ piece3_1bbb = true :=
  by decide +kernel

@[expose] def plan3_1bb : Plan := .branch true plan3_1bba plan3_1bbb
theorem leaf3_1bb : check false plan3_1bb ⟨213339078656,283065188352,62646124544,71605157888⟩ piece3_1bb = true :=
  fork_pass (by decide +kernel) eq3_1bba eq3_1bbb leaf3_1bba leaf3_1bbb

@[expose] def plan3_1b : Plan := .branch true plan3_1ba plan3_1bb
theorem leaf3_1b : check false plan3_1b ⟨213339078656,283065188352,53687091200,71605157888⟩ piece3_1b = true :=
  fork_pass (by decide +kernel) eq3_1ba eq3_1bb leaf3_1ba leaf3_1bb

@[expose] def plan3_1 : Plan := .branch true plan3_1a plan3_1b
theorem leaf3_1 : check false plan3_1 ⟨213339078656,283065188352,35769024512,71605157888⟩ base3_1 = true :=
  fork_pass (by decide +kernel) eq3_1a eq3_1b leaf3_1a leaf3_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
