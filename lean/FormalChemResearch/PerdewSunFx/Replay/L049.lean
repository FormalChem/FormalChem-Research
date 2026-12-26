module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F026
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F026
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece3_6a : ℕ := eval% splitWord true false base3_6
theorem eq3_6a : splitWord true false base3_6 = piece3_6a := by decide +kernel
@[expose] def plan3_6a : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 1181) (.curve 1302)) (.branch false (.curve 1236) (.curve 1353))) (.curve 661)) (.curve 579))
theorem leaf3_6a : check false plan3_6a ⟨213339078656,283065188352,217298501632,236021874688⟩ piece3_6a = true :=
  by decide +kernel

@[expose] def piece3_6b : ℕ := eval% splitWord true true base3_6
theorem eq3_6b : splitWord true true base3_6 = piece3_6b := by decide +kernel
@[expose] def piece3_6ba : ℕ := eval% splitWord false false piece3_6b
theorem eq3_6ba : splitWord false false piece3_6b = piece3_6ba := by decide +kernel
@[expose] def plan3_6ba : Plan := (.branch true (.branch false (.curve 826) (.curve 894)) (.curve 770))
theorem leaf3_6ba : check false plan3_6ba ⟨213339078656,248202133504,236021874688,254745247744⟩ piece3_6ba = true :=
  by decide +kernel

@[expose] def piece3_6bb : ℕ := eval% splitWord false true piece3_6b
theorem eq3_6bb : splitWord false true piece3_6b = piece3_6bb := by decide +kernel
@[expose] def plan3_6bb : Plan := (.branch true (.branch false (.curve 835) (.curve 905)) (.branch false (.branch true (.curve 1441) (.branch false (.curve 1616) (.curve 1680))) (.curve 943)))
theorem leaf3_6bb : check false plan3_6bb ⟨248202133504,283065188352,236021874688,254745247744⟩ piece3_6bb = true :=
  by decide +kernel

@[expose] def plan3_6b : Plan := .branch false plan3_6ba plan3_6bb
theorem leaf3_6b : check false plan3_6b ⟨213339078656,283065188352,236021874688,254745247744⟩ piece3_6b = true :=
  fork_pass (by decide +kernel) eq3_6ba eq3_6bb leaf3_6ba leaf3_6bb

@[expose] def plan3_6 : Plan := .branch true plan3_6a plan3_6b
theorem leaf3_6 : check false plan3_6 ⟨213339078656,283065188352,217298501632,254745247744⟩ base3_6 = true :=
  fork_pass (by decide +kernel) eq3_6a eq3_6b leaf3_6a leaf3_6b

end FormalChemResearch.PerdewSunFx.D128.Replay
