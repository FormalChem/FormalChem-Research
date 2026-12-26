module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F002
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F002
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece0_8a : ℕ := eval% splitWord true false base0_8
theorem eq0_8a : splitWord true false base0_8 = piece0_8a := by decide +kernel
@[expose] def plan0_8a : Plan := (.branch false (.curve 459) (.branch true (.branch false (.curve 829) (.curve 898)) (.curve 781)))
theorem leaf0_8a : check false plan0_8a ⟨0,71538049024,292728864768,312056217600⟩ piece0_8a = true :=
  by decide +kernel

@[expose] def piece0_8b : ℕ := eval% splitWord true true base0_8
theorem eq0_8b : splitWord true true base0_8 = piece0_8b := by decide +kernel
@[expose] def piece0_8ba : ℕ := eval% splitWord false false piece0_8b
theorem eq0_8ba : splitWord false false piece0_8b = piece0_8ba := by decide +kernel
@[expose] def plan0_8ba : Plan := (.branch true (.curve 711) (.curve 765))
theorem leaf0_8ba : check false plan0_8ba ⟨0,35769024512,312056217600,331383570432⟩ piece0_8ba = true :=
  by decide +kernel

@[expose] def piece0_8bb : ℕ := eval% splitWord false true piece0_8b
theorem eq0_8bb : splitWord false true piece0_8b = piece0_8bb := by decide +kernel
@[expose] def plan0_8bb : Plan := (.branch true (.curve 727) (.branch false (.branch true (.curve 1440) (.curve 1520)) (.branch true (.branch false (.branch true (.curve 2080) (.curve 2157)) (.curve 1667)) (.curve 1547))))
theorem leaf0_8bb : check false plan0_8bb ⟨35769024512,71538049024,312056217600,331383570432⟩ piece0_8bb = true :=
  by decide +kernel

@[expose] def plan0_8b : Plan := .branch false plan0_8ba plan0_8bb
theorem leaf0_8b : check false plan0_8b ⟨0,71538049024,312056217600,331383570432⟩ piece0_8b = true :=
  fork_pass (by decide +kernel) eq0_8ba eq0_8bb leaf0_8ba leaf0_8bb

@[expose] def plan0_8 : Plan := .branch true plan0_8a plan0_8b
theorem leaf0_8 : check false plan0_8 ⟨0,71538049024,292728864768,331383570432⟩ base0_8 = true :=
  fork_pass (by decide +kernel) eq0_8a eq0_8b leaf0_8a leaf0_8b

end FormalChemResearch.PerdewSunFx.D128.Replay
