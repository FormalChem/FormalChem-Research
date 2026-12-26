module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F100
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F100
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece13_1a : ℕ := eval% splitWord true false base13_1
theorem eq13_1a : splitWord true false base13_1 = piece13_1a := by decide +kernel
@[expose] def plan13_1a : Plan := (.branch true (.curve 528) (.branch true (.curve 750) (.branch false (.curve 883) (.curve 954))))
theorem leaf13_1a : check false plan13_1a ⟨823358652416,869059788800,35769024512,53687091200⟩ piece13_1a = true :=
  by decide +kernel

@[expose] def piece13_1b : ℕ := eval% splitWord true true base13_1
theorem eq13_1b : splitWord true true base13_1 = piece13_1b := by decide +kernel
@[expose] def piece13_1ba : ℕ := eval% splitWord true false piece13_1b
theorem eq13_1ba : splitWord true false piece13_1b = piece13_1ba := by decide +kernel
@[expose] def piece13_1baa : ℕ := eval% splitWord false false piece13_1ba
theorem eq13_1baa : splitWord false false piece13_1ba = piece13_1baa := by decide +kernel
@[expose] def plan13_1baa : Plan := (.branch true (.branch false (.curve 1190) (.branch true (.curve 1756) (.curve 1852))) (.branch false (.curve 1246) (.branch true (.curve 1779) (.curve 1879))))
theorem leaf13_1baa : check false plan13_1baa ⟨823358652416,846209220608,53687091200,62646124544⟩ piece13_1baa = true :=
  by decide +kernel

@[expose] def piece13_1bab : ℕ := eval% splitWord false true piece13_1ba
theorem eq13_1bab : splitWord false true piece13_1ba = piece13_1bab := by decide +kernel
@[expose] def piece13_1baba : ℕ := eval% splitWord true false piece13_1bab
theorem eq13_1baba : splitWord true false piece13_1bab = piece13_1baba := by decide +kernel
@[expose] def plan13_1baba : Plan := (.branch false (.branch true (.curve 1720) (.curve 1815)) (.branch true (.curve 1764) (.branch false (.curve 1965) (.branch true (.curve 2417) (.curve 2475)))))
theorem leaf13_1baba : check false plan13_1baba ⟨846209220608,869059788800,53687091200,58166607872⟩ piece13_1baba = true :=
  by decide +kernel

@[expose] def piece13_1babb : ℕ := eval% splitWord true true piece13_1bab
theorem eq13_1babb : splitWord true true piece13_1bab = piece13_1babb := by decide +kernel
@[expose] def piece13_1babba : ℕ := eval% splitWord false false piece13_1babb
theorem eq13_1babba : splitWord false false piece13_1babb = piece13_1babba := by decide +kernel
@[expose] def plan13_1babba : Plan := (.branch true (.curve 1738) (.curve 1836))
theorem leaf13_1babba : check false plan13_1babba ⟨846209220608,857634504704,58166607872,62646124544⟩ piece13_1babba = true :=
  by decide +kernel

@[expose] def piece13_1babbb : ℕ := eval% splitWord false true piece13_1babb
theorem eq13_1babbb : splitWord false true piece13_1babb = piece13_1babbb := by decide +kernel
@[expose] def piece13_1babbba : ℕ := eval% splitWord true false piece13_1babbb
theorem eq13_1babbba : splitWord true false piece13_1babbb = piece13_1babbba := by decide +kernel
@[expose] def plan13_1babbba : Plan := (.branch false (.curve 1939) (.branch true (.branch false (.curve 2504) (.curve 2547)) (.branch false (.curve 2520) (.curve 2564))))
theorem leaf13_1babbba : check false plan13_1babbba ⟨857634504704,869059788800,58166607872,60406366208⟩ piece13_1babbba = true :=
  by decide +kernel

@[expose] def piece13_1babbbb : ℕ := eval% splitWord true true piece13_1babbb
theorem eq13_1babbbb : splitWord true true piece13_1babbb = piece13_1babbbb := by decide +kernel
@[expose] def plan13_1babbbb : Plan := (.branch false (.branch true (.curve 2401) (.curve 2460)) (.curve 2061))
theorem leaf13_1babbbb : check false plan13_1babbbb ⟨857634504704,869059788800,60406366208,62646124544⟩ piece13_1babbbb = true :=
  by decide +kernel

@[expose] def plan13_1babbb : Plan := .branch true plan13_1babbba plan13_1babbbb
theorem leaf13_1babbb : check false plan13_1babbb ⟨857634504704,869059788800,58166607872,62646124544⟩ piece13_1babbb = true :=
  fork_pass (by decide +kernel) eq13_1babbba eq13_1babbbb leaf13_1babbba leaf13_1babbbb

@[expose] def plan13_1babb : Plan := .branch false plan13_1babba plan13_1babbb
theorem leaf13_1babb : check false plan13_1babb ⟨846209220608,869059788800,58166607872,62646124544⟩ piece13_1babb = true :=
  fork_pass (by decide +kernel) eq13_1babba eq13_1babbb leaf13_1babba leaf13_1babbb

@[expose] def plan13_1bab : Plan := .branch true plan13_1baba plan13_1babb
theorem leaf13_1bab : check false plan13_1bab ⟨846209220608,869059788800,53687091200,62646124544⟩ piece13_1bab = true :=
  fork_pass (by decide +kernel) eq13_1baba eq13_1babb leaf13_1baba leaf13_1babb

@[expose] def plan13_1ba : Plan := .branch false plan13_1baa plan13_1bab
theorem leaf13_1ba : check false plan13_1ba ⟨823358652416,869059788800,53687091200,62646124544⟩ piece13_1ba = true :=
  fork_pass (by decide +kernel) eq13_1baa eq13_1bab leaf13_1baa leaf13_1bab

@[expose] def piece13_1bb : ℕ := eval% splitWord true true piece13_1b
theorem eq13_1bb : splitWord true true piece13_1b = piece13_1bb := by decide +kernel
@[expose] def plan13_1bb : Plan := (.curve 608)
theorem leaf13_1bb : check false plan13_1bb ⟨823358652416,869059788800,62646124544,71605157888⟩ piece13_1bb = true :=
  by decide +kernel

@[expose] def plan13_1b : Plan := .branch true plan13_1ba plan13_1bb
theorem leaf13_1b : check false plan13_1b ⟨823358652416,869059788800,53687091200,71605157888⟩ piece13_1b = true :=
  fork_pass (by decide +kernel) eq13_1ba eq13_1bb leaf13_1ba leaf13_1bb

@[expose] def plan13_1 : Plan := .branch true plan13_1a plan13_1b
theorem leaf13_1 : check false plan13_1 ⟨823358652416,869059788800,35769024512,71605157888⟩ base13_1 = true :=
  fork_pass (by decide +kernel) eq13_1a eq13_1b leaf13_1a leaf13_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
