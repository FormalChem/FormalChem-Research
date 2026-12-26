module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F106
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F106
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece14_1a : ℕ := eval% splitWord true false base14_1
theorem eq14_1a : splitWord true false base14_1 = piece14_1a := by decide +kernel
@[expose] def plan14_1a : Plan := (.curve 400)
theorem leaf14_1a : check false plan14_1a ⟨869059788800,911069937664,35769024512,53687091200⟩ piece14_1a = true :=
  by decide +kernel

@[expose] def piece14_1b : ℕ := eval% splitWord true true base14_1
theorem eq14_1b : splitWord true true base14_1 = piece14_1b := by decide +kernel
@[expose] def piece14_1ba : ℕ := eval% splitWord true false piece14_1b
theorem eq14_1ba : splitWord true false piece14_1b = piece14_1ba := by decide +kernel
@[expose] def piece14_1baa : ℕ := eval% splitWord false false piece14_1ba
theorem eq14_1baa : splitWord false false piece14_1ba = piece14_1baa := by decide +kernel
@[expose] def piece14_1baaa : ℕ := eval% splitWord true false piece14_1baa
theorem eq14_1baaa : splitWord true false piece14_1baa = piece14_1baaa := by decide +kernel
@[expose] def plan14_1baaa : Plan := (.branch false (.branch true (.curve 1712) (.branch false (.branch true (.curve 2387) (.curve 2447)) (.curve 2027))) (.branch true (.branch false (.curve 1924) (.curve 1998)) (.curve 1853)))
theorem leaf14_1baaa : check false plan14_1baaa ⟨869059788800,890064863232,53687091200,58166607872⟩ piece14_1baaa = true :=
  by decide +kernel

@[expose] def piece14_1baab : ℕ := eval% splitWord true true piece14_1baa
theorem eq14_1baab : splitWord true true piece14_1baa = piece14_1baab := by decide +kernel
@[expose] def piece14_1baaba : ℕ := eval% splitWord false false piece14_1baab
theorem eq14_1baaba : splitWord false false piece14_1baab = piece14_1baaba := by decide +kernel
@[expose] def plan14_1baaba : Plan := (.branch true (.branch false (.branch true (.branch false (.branch true (.branch false (.curve 2891) (.curve 2906)) (.curve 2861)) (.curve 2529)) (.curve 2433)) (.curve 1988)) (.curve 1830))
theorem leaf14_1baaba : check false plan14_1baaba ⟨869059788800,879562326016,58166607872,62646124544⟩ piece14_1baaba = true :=
  by decide +kernel

@[expose] def piece14_1baabb : ℕ := eval% splitWord false true piece14_1baab
theorem eq14_1baabb : splitWord false true piece14_1baab = piece14_1baabb := by decide +kernel
@[expose] def plan14_1baabb : Plan := (.branch true (.curve 1780) (.curve 1880))
theorem leaf14_1baabb : check false plan14_1baabb ⟨879562326016,890064863232,58166607872,62646124544⟩ piece14_1baabb = true :=
  by decide +kernel

@[expose] def plan14_1baab : Plan := .branch false plan14_1baaba plan14_1baabb
theorem leaf14_1baab : check false plan14_1baab ⟨869059788800,890064863232,58166607872,62646124544⟩ piece14_1baab = true :=
  fork_pass (by decide +kernel) eq14_1baaba eq14_1baabb leaf14_1baaba leaf14_1baabb

@[expose] def plan14_1baa : Plan := .branch true plan14_1baaa plan14_1baab
theorem leaf14_1baa : check false plan14_1baa ⟨869059788800,890064863232,53687091200,62646124544⟩ piece14_1baa = true :=
  fork_pass (by decide +kernel) eq14_1baaa eq14_1baab leaf14_1baaa leaf14_1baab

@[expose] def piece14_1bab : ℕ := eval% splitWord false true piece14_1ba
theorem eq14_1bab : splitWord false true piece14_1ba = piece14_1bab := by decide +kernel
@[expose] def plan14_1bab : Plan := (.branch true (.branch false (.curve 1211) (.curve 1332)) (.branch false (.branch true (.branch false (.curve 1922) (.curve 1991)) (.curve 1837)) (.curve 1385)))
theorem leaf14_1bab : check false plan14_1bab ⟨890064863232,911069937664,53687091200,62646124544⟩ piece14_1bab = true :=
  by decide +kernel

@[expose] def plan14_1ba : Plan := .branch false plan14_1baa plan14_1bab
theorem leaf14_1ba : check false plan14_1ba ⟨869059788800,911069937664,53687091200,62646124544⟩ piece14_1ba = true :=
  fork_pass (by decide +kernel) eq14_1baa eq14_1bab leaf14_1baa leaf14_1bab

@[expose] def piece14_1bb : ℕ := eval% splitWord true true piece14_1b
theorem eq14_1bb : splitWord true true piece14_1b = piece14_1bb := by decide +kernel
@[expose] def plan14_1bb : Plan := (.curve 609)
theorem leaf14_1bb : check false plan14_1bb ⟨869059788800,911069937664,62646124544,71605157888⟩ piece14_1bb = true :=
  by decide +kernel

@[expose] def plan14_1b : Plan := .branch true plan14_1ba plan14_1bb
theorem leaf14_1b : check false plan14_1b ⟨869059788800,911069937664,53687091200,71605157888⟩ piece14_1b = true :=
  fork_pass (by decide +kernel) eq14_1ba eq14_1bb leaf14_1ba leaf14_1bb

@[expose] def plan14_1 : Plan := .branch true plan14_1a plan14_1b
theorem leaf14_1 : check false plan14_1 ⟨869059788800,911069937664,35769024512,71605157888⟩ base14_1 = true :=
  fork_pass (by decide +kernel) eq14_1a eq14_1b leaf14_1a leaf14_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
