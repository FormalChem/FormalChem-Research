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

@[expose] def piece3_4a : ℕ := eval% splitWord true false base3_4
theorem eq3_4a : splitWord true false base3_4 = piece3_4a := by decide +kernel
@[expose] def piece3_4aa : ℕ := eval% splitWord true false piece3_4a
theorem eq3_4aa : splitWord true false piece3_4a = piece3_4aa := by decide +kernel
@[expose] def piece3_4aaa : ℕ := eval% splitWord false false piece3_4aa
theorem eq3_4aaa : splitWord false false piece3_4aa = piece3_4aaa := by decide +kernel
@[expose] def piece3_4aaaa : ℕ := eval% splitWord true false piece3_4aaa
theorem eq3_4aaaa : splitWord true false piece3_4aaa = piece3_4aaaa := by decide +kernel
@[expose] def plan3_4aaaa : Plan := (.branch false (.branch true (.curve 1708) (.branch false (.curve 1947) (.curve 2026))) (.curve 1301))
theorem leaf3_4aaaa : check false plan3_4aaaa ⟨213339078656,248202133504,143814295552,148386086912⟩ piece3_4aaaa = true :=
  by decide +kernel

@[expose] def piece3_4aaab : ℕ := eval% splitWord true true piece3_4aaa
theorem eq3_4aaab : splitWord true true piece3_4aaa = piece3_4aaab := by decide +kernel
@[expose] def plan3_4aaab : Plan := (.branch false (.curve 1235) (.branch true (.branch false (.curve 1933) (.curve 2012)) (.curve 1875)))
theorem leaf3_4aaab : check false plan3_4aaab ⟨213339078656,248202133504,148386086912,152957878272⟩ piece3_4aaab = true :=
  by decide +kernel

@[expose] def plan3_4aaa : Plan := .branch true plan3_4aaaa plan3_4aaab
theorem leaf3_4aaa : check false plan3_4aaa ⟨213339078656,248202133504,143814295552,152957878272⟩ piece3_4aaa = true :=
  fork_pass (by decide +kernel) eq3_4aaaa eq3_4aaab leaf3_4aaaa leaf3_4aaab

@[expose] def piece3_4aab : ℕ := eval% splitWord false true piece3_4aa
theorem eq3_4aab : splitWord false true piece3_4aa = piece3_4aab := by decide +kernel
@[expose] def plan3_4aab : Plan := (.branch true (.curve 1007) (.branch false (.branch true (.curve 1736) (.curve 1835)) (.curve 1375)))
theorem leaf3_4aab : check false plan3_4aab ⟨248202133504,283065188352,143814295552,152957878272⟩ piece3_4aab = true :=
  by decide +kernel

@[expose] def plan3_4aa : Plan := .branch false plan3_4aaa plan3_4aab
theorem leaf3_4aa : check false plan3_4aa ⟨213339078656,283065188352,143814295552,152957878272⟩ piece3_4aa = true :=
  fork_pass (by decide +kernel) eq3_4aaa eq3_4aab leaf3_4aaa leaf3_4aab

@[expose] def piece3_4ab : ℕ := eval% splitWord true true piece3_4a
theorem eq3_4ab : splitWord true true piece3_4a = piece3_4ab := by decide +kernel
@[expose] def piece3_4aba : ℕ := eval% splitWord false false piece3_4ab
theorem eq3_4aba : splitWord false false piece3_4ab = piece3_4aba := by decide +kernel
@[expose] def plan3_4aba : Plan := (.branch true (.branch false (.curve 1192) (.branch true (.branch false (.curve 1925) (.curve 1999)) (.curve 1854))) (.branch false (.curve 1249) (.curve 1364)))
theorem leaf3_4aba : check false plan3_4aba ⟨213339078656,248202133504,152957878272,162101460992⟩ piece3_4aba = true :=
  by decide +kernel

@[expose] def piece3_4abb : ℕ := eval% splitWord false true piece3_4ab
theorem eq3_4abb : splitWord false true piece3_4ab = piece3_4abb := by decide +kernel
@[expose] def plan3_4abb : Plan := (.branch true (.curve 1033) (.curve 1143))
theorem leaf3_4abb : check false plan3_4abb ⟨248202133504,283065188352,152957878272,162101460992⟩ piece3_4abb = true :=
  by decide +kernel

@[expose] def plan3_4ab : Plan := .branch false plan3_4aba plan3_4abb
theorem leaf3_4ab : check false plan3_4ab ⟨213339078656,283065188352,152957878272,162101460992⟩ piece3_4ab = true :=
  fork_pass (by decide +kernel) eq3_4aba eq3_4abb leaf3_4aba leaf3_4abb

@[expose] def plan3_4a : Plan := .branch true plan3_4aa plan3_4ab
theorem leaf3_4a : check false plan3_4a ⟨213339078656,283065188352,143814295552,162101460992⟩ piece3_4a = true :=
  fork_pass (by decide +kernel) eq3_4aa eq3_4ab leaf3_4aa leaf3_4ab

@[expose] def piece3_4b : ℕ := eval% splitWord true true base3_4
theorem eq3_4b : splitWord true true base3_4 = piece3_4b := by decide +kernel
@[expose] def plan3_4b : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 1910) (.curve 1980)) (.curve 1807)) (.curve 1309)) (.curve 1085)) (.curve 673)) (.curve 597))
theorem leaf3_4b : check false plan3_4b ⟨213339078656,283065188352,162101460992,180388626432⟩ piece3_4b = true :=
  by decide +kernel

@[expose] def plan3_4 : Plan := .branch true plan3_4a plan3_4b
theorem leaf3_4 : check false plan3_4 ⟨213339078656,283065188352,143814295552,180388626432⟩ base3_4 = true :=
  fork_pass (by decide +kernel) eq3_4a eq3_4b leaf3_4a leaf3_4b

end FormalChemResearch.PerdewSunFx.D128.Replay
