module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F001
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F001
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece0_4a : ℕ := eval% splitWord true false base0_4
theorem eq0_4a : splitWord true false base0_4 = piece0_4a := by decide +kernel
@[expose] def piece0_4aa : ℕ := eval% splitWord true false piece0_4a
theorem eq0_4aa : splitWord true false piece0_4a = piece0_4aa := by decide +kernel
@[expose] def plan0_4aa : Plan := (.branch false (.curve 616) (.branch true (.branch false (.curve 1201) (.branch true (.curve 1762) (.branch false (.curve 1964) (.curve 2050)))) (.curve 1114)))
theorem leaf0_4aa : check false plan0_4aa ⟨0,71538049024,143814295552,152957878272⟩ piece0_4aa = true :=
  by decide +kernel

@[expose] def piece0_4ab : ℕ := eval% splitWord true true piece0_4a
theorem eq0_4ab : splitWord true true piece0_4a = piece0_4ab := by decide +kernel
@[expose] def piece0_4aba : ℕ := eval% splitWord false false piece0_4ab
theorem eq0_4aba : splitWord false false piece0_4ab = piece0_4aba := by decide +kernel
@[expose] def piece0_4abaa : ℕ := eval% splitWord true false piece0_4aba
theorem eq0_4abaa : splitWord true false piece0_4aba = piece0_4abaa := by decide +kernel
@[expose] def plan0_4abaa : Plan := (.curve 983)
theorem leaf0_4abaa : check false plan0_4abaa ⟨0,35769024512,152957878272,157529669632⟩ piece0_4abaa = true :=
  by decide +kernel

@[expose] def piece0_4abab : ℕ := eval% splitWord true true piece0_4aba
theorem eq0_4abab : splitWord true true piece0_4aba = piece0_4abab := by decide +kernel
@[expose] def piece0_4ababa : ℕ := eval% splitWord false false piece0_4abab
theorem eq0_4ababa : splitWord false false piece0_4abab = piece0_4ababa := by decide +kernel
@[expose] def plan0_4ababa : Plan := (.branch true (.branch false (.curve 1921) (.curve 1989)) (.branch false (.curve 1955) (.curve 2039)))
theorem leaf0_4ababa : check false plan0_4ababa ⟨0,17884512256,157529669632,162101460992⟩ piece0_4ababa = true :=
  by decide +kernel

@[expose] def piece0_4ababb : ℕ := eval% splitWord false true piece0_4abab
theorem eq0_4ababb : splitWord false true piece0_4abab = piece0_4ababb := by decide +kernel
@[expose] def plan0_4ababb : Plan := (.branch true (.branch false (.curve 1936) (.curve 2014)) (.branch false (.branch true (.curve 2399) (.branch false (.curve 2515) (.curve 2559))) (.curve 2058)))
theorem leaf0_4ababb : check false plan0_4ababb ⟨17884512256,35769024512,157529669632,162101460992⟩ piece0_4ababb = true :=
  by decide +kernel

@[expose] def plan0_4abab : Plan := .branch false plan0_4ababa plan0_4ababb
theorem leaf0_4abab : check false plan0_4abab ⟨0,35769024512,157529669632,162101460992⟩ piece0_4abab = true :=
  fork_pass (by decide +kernel) eq0_4ababa eq0_4ababb leaf0_4ababa leaf0_4ababb

@[expose] def plan0_4aba : Plan := .branch true plan0_4abaa plan0_4abab
theorem leaf0_4aba : check false plan0_4aba ⟨0,35769024512,152957878272,162101460992⟩ piece0_4aba = true :=
  fork_pass (by decide +kernel) eq0_4abaa eq0_4abab leaf0_4abaa leaf0_4abab

@[expose] def piece0_4abb : ℕ := eval% splitWord false true piece0_4ab
theorem eq0_4abb : splitWord false true piece0_4ab = piece0_4abb := by decide +kernel
@[expose] def plan0_4abb : Plan := (.branch true (.branch false (.curve 1212) (.branch true (.branch false (.branch true (.curve 2382) (.curve 2439)) (.curve 2005)) (.curve 1864))) (.curve 1140))
theorem leaf0_4abb : check false plan0_4abb ⟨35769024512,71538049024,152957878272,162101460992⟩ piece0_4abb = true :=
  by decide +kernel

@[expose] def plan0_4ab : Plan := .branch false plan0_4aba plan0_4abb
theorem leaf0_4ab : check false plan0_4ab ⟨0,71538049024,152957878272,162101460992⟩ piece0_4ab = true :=
  fork_pass (by decide +kernel) eq0_4aba eq0_4abb leaf0_4aba leaf0_4abb

@[expose] def plan0_4a : Plan := .branch true plan0_4aa plan0_4ab
theorem leaf0_4a : check false plan0_4a ⟨0,71538049024,143814295552,162101460992⟩ piece0_4a = true :=
  fork_pass (by decide +kernel) eq0_4aa eq0_4ab leaf0_4aa leaf0_4ab

@[expose] def piece0_4b : ℕ := eval% splitWord true true base0_4
theorem eq0_4b : splitWord true true base0_4 = piece0_4b := by decide +kernel
@[expose] def plan0_4b : Plan := (.branch true (.branch false (.branch true (.curve 970) (.curve 1082)) (.curve 670)) (.curve 593))
theorem leaf0_4b : check false plan0_4b ⟨0,71538049024,162101460992,180388626432⟩ piece0_4b = true :=
  by decide +kernel

@[expose] def plan0_4 : Plan := .branch true plan0_4a plan0_4b
theorem leaf0_4 : check false plan0_4 ⟨0,71538049024,143814295552,180388626432⟩ base0_4 = true :=
  fork_pass (by decide +kernel) eq0_4a eq0_4b leaf0_4a leaf0_4b

end FormalChemResearch.PerdewSunFx.D128.Replay
