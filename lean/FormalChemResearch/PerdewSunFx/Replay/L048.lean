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

@[expose] def piece3_5a : ℕ := eval% splitWord true false base3_5
theorem eq3_5a : splitWord true false base3_5 = piece3_5a := by decide +kernel
@[expose] def plan3_5a : Plan := (.branch true (.curve 517) (.branch false (.curve 640) (.branch true (.branch false (.curve 1215) (.curve 1334)) (.branch false (.curve 1275) (.branch true (.curve 1791) (.curve 1891))))))
theorem leaf3_5a : check false plan3_5a ⟨213339078656,283065188352,180388626432,198843564032⟩ piece3_5a = true :=
  by decide +kernel

@[expose] def piece3_5b : ℕ := eval% splitWord true true base3_5
theorem eq3_5b : splitWord true true base3_5 = piece3_5b := by decide +kernel
@[expose] def piece3_5ba : ℕ := eval% splitWord true false piece3_5b
theorem eq3_5ba : splitWord true false piece3_5b = piece3_5ba := by decide +kernel
@[expose] def plan3_5ba : Plan := (.branch false (.branch true (.curve 975) (.branch false (.curve 1243) (.curve 1359))) (.curve 674))
theorem leaf3_5ba : check false plan3_5ba ⟨213339078656,283065188352,198843564032,208071032832⟩ piece3_5ba = true :=
  by decide +kernel

@[expose] def piece3_5bb : ℕ := eval% splitWord true true piece3_5b
theorem eq3_5bb : splitWord true true piece3_5b = piece3_5bb := by decide +kernel
@[expose] def plan3_5bb : Plan := (.branch false (.branch true (.branch false (.curve 1198) (.branch true (.curve 1760) (.curve 1859))) (.curve 1105)) (.branch true (.curve 1043) (.branch false (.curve 1282) (.curve 1395))))
theorem leaf3_5bb : check false plan3_5bb ⟨213339078656,283065188352,208071032832,217298501632⟩ piece3_5bb = true :=
  by decide +kernel

@[expose] def plan3_5b : Plan := .branch true plan3_5ba plan3_5bb
theorem leaf3_5b : check false plan3_5b ⟨213339078656,283065188352,198843564032,217298501632⟩ piece3_5b = true :=
  fork_pass (by decide +kernel) eq3_5ba eq3_5bb leaf3_5ba leaf3_5bb

@[expose] def plan3_5 : Plan := .branch true plan3_5a plan3_5b
theorem leaf3_5 : check false plan3_5 ⟨213339078656,283065188352,180388626432,217298501632⟩ base3_5 = true :=
  fork_pass (by decide +kernel) eq3_5a eq3_5b leaf3_5a leaf3_5b

end FormalChemResearch.PerdewSunFx.D128.Replay
