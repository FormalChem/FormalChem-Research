module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F010
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F010
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece1_7a : ℕ := eval% splitWord true false base1_7
theorem eq1_7a : splitWord true false base1_7 = piece1_7a := by decide +kernel
@[expose] def plan1_7a : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 1180) (.curve 1300)) (.curve 1073)) (.curve 659)) (.branch false (.curve 638) (.curve 681)))
theorem leaf1_7a : check false plan1_7a ⟨71538049024,142740553728,254745247744,273737056256⟩ piece1_7a = true :=
  by decide +kernel

@[expose] def piece1_7b : ℕ := eval% splitWord true true base1_7
theorem eq1_7b : splitWord true true base1_7 = piece1_7b := by decide +kernel
@[expose] def plan1_7b : Plan := (.branch false (.branch true (.curve 712) (.curve 766)) (.branch true (.curve 728) (.branch false (.curve 867) (.curve 942))))
theorem leaf1_7b : check false plan1_7b ⟨71538049024,142740553728,273737056256,292728864768⟩ piece1_7b = true :=
  by decide +kernel

@[expose] def plan1_7 : Plan := .branch true plan1_7a plan1_7b
theorem leaf1_7 : check false plan1_7 ⟨71538049024,142740553728,254745247744,292728864768⟩ base1_7 = true :=
  fork_pass (by decide +kernel) eq1_7a eq1_7b leaf1_7a leaf1_7b

end FormalChemResearch.PerdewSunFx.D128.Replay
