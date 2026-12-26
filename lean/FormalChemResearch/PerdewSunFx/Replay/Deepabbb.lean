module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F000
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public import FormalChemResearch.PerdewSunFx.Replay.DeepStart
meta import FormalChemResearch.PerdewSunFx.Replay.DeepStart

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece0_3abbb : ℕ := eval% splitWord false true piece0_3abb
theorem eq0_3abbb : splitWord false true piece0_3abb = piece0_3abbb := by decide +kernel
@[expose] def piece0_3abbba : ℕ := eval% splitWord true false piece0_3abbb
theorem eq0_3abbba : splitWord true false piece0_3abbb = piece0_3abbba := by decide +kernel
@[expose] def plan0_3abbba : Plan := (.curve 1477)
theorem leaf0_3abbba : check false plan0_3abbba ⟨35769024512,71538049024,121165053952,123429978112⟩ piece0_3abbba = true :=
  by decide +kernel

@[expose] def piece0_3abbbb : ℕ := eval% splitWord true true piece0_3abbb
theorem eq0_3abbbb : splitWord true true piece0_3abbb = piece0_3abbbb := by decide +kernel
@[expose] def piece0_3abbbba : ℕ := eval% splitWord false false piece0_3abbbb
theorem eq0_3abbbba : splitWord false false piece0_3abbbb = piece0_3abbbba := by decide +kernel
@[expose] def piece0_3abbbbaa : ℕ := eval% splitWord true false piece0_3abbbba
theorem eq0_3abbbbaa : splitWord true false piece0_3abbbba = piece0_3abbbbaa := by decide +kernel
@[expose] def plan0_3abbbbaa : Plan := (.curve 2102)
theorem leaf0_3abbbbaa : check false plan0_3abbbbaa ⟨35769024512,53653536768,123429978112,124562440192⟩ piece0_3abbbbaa = true :=
  by decide +kernel

@[expose] def piece0_3abbbbab : ℕ := eval% splitWord true true piece0_3abbbba
theorem eq0_3abbbbab : splitWord true true piece0_3abbbba = piece0_3abbbbab := by decide +kernel
@[expose] def plan0_3abbbbab : Plan := (.branch false (.branch true (.curve 2602) (.branch false (.branch true (.curve 2945) (.branch false (.branch true (.curve 3221) (.curve 3254)) (.curve 3176))) (.curve 2812))) (.curve 2355))
theorem leaf0_3abbbbab : check false plan0_3abbbbab ⟨35769024512,53653536768,124562440192,125694902272⟩ piece0_3abbbbab = true :=
  by decide +kernel

@[expose] def plan0_3abbbba : Plan := .branch true plan0_3abbbbaa plan0_3abbbbab
theorem leaf0_3abbbba : check false plan0_3abbbba ⟨35769024512,53653536768,123429978112,125694902272⟩ piece0_3abbbba = true :=
  fork_pass (by decide +kernel) eq0_3abbbbaa eq0_3abbbbab leaf0_3abbbbaa leaf0_3abbbbab

@[expose] def piece0_3abbbbb : ℕ := eval% splitWord false true piece0_3abbbb
theorem eq0_3abbbbb : splitWord false true piece0_3abbbb = piece0_3abbbbb := by decide +kernel
@[expose] def plan0_3abbbbb : Plan := (.curve 1699)
theorem leaf0_3abbbbb : check false plan0_3abbbbb ⟨53653536768,71538049024,123429978112,125694902272⟩ piece0_3abbbbb = true :=
  by decide +kernel

@[expose] def plan0_3abbbb : Plan := .branch false plan0_3abbbba plan0_3abbbbb
theorem leaf0_3abbbb : check false plan0_3abbbb ⟨35769024512,71538049024,123429978112,125694902272⟩ piece0_3abbbb = true :=
  fork_pass (by decide +kernel) eq0_3abbbba eq0_3abbbbb leaf0_3abbbba leaf0_3abbbbb

@[expose] def plan0_3abbb : Plan := .branch true plan0_3abbba plan0_3abbbb
theorem leaf0_3abbb : check false plan0_3abbb ⟨35769024512,71538049024,121165053952,125694902272⟩ piece0_3abbb = true :=
  fork_pass (by decide +kernel) eq0_3abbba eq0_3abbbb leaf0_3abbba leaf0_3abbbb

end FormalChemResearch.PerdewSunFx.D128.Replay
