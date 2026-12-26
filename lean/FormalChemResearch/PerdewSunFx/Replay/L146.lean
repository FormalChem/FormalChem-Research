module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F094
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F094
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece12_1a : ℕ := eval% splitWord true false base12_1
theorem eq12_1a : splitWord true false base12_1 = piece12_1a := by decide +kernel
@[expose] def plan12_1a : Plan := (.branch true (.curve 527) (.branch true (.curve 749) (.branch false (.curve 882) (.curve 953))))
theorem leaf12_1a : check false plan12_1a ⟨774167855104,823358652416,35769024512,53687091200⟩ piece12_1a = true :=
  by decide +kernel

@[expose] def piece12_1b : ℕ := eval% splitWord true true base12_1
theorem eq12_1b : splitWord true true base12_1 = piece12_1b := by decide +kernel
@[expose] def piece12_1ba : ℕ := eval% splitWord true false piece12_1b
theorem eq12_1ba : splitWord true false piece12_1b = piece12_1ba := by decide +kernel
@[expose] def piece12_1baa : ℕ := eval% splitWord false false piece12_1ba
theorem eq12_1baa : splitWord false false piece12_1ba = piece12_1baa := by decide +kernel
@[expose] def piece12_1baaa : ℕ := eval% splitWord true false piece12_1baa
theorem eq12_1baaa : splitWord true false piece12_1baa = piece12_1baaa := by decide +kernel
@[expose] def piece12_1baaaa : ℕ := eval% splitWord true false piece12_1baaa
theorem eq12_1baaaa : splitWord true false piece12_1baaa = piece12_1baaaa := by decide +kernel
@[expose] def plan12_1baaaa : Plan := (.branch false (.curve 1604) (.branch true (.branch false (.curve 2245) (.curve 2320)) (.branch false (.curve 2274) (.curve 2366))))
theorem leaf12_1baaaa : check false plan12_1baaaa ⟨774167855104,798763253760,53687091200,55926849536⟩ piece12_1baaaa = true :=
  by decide +kernel

@[expose] def piece12_1baaab : ℕ := eval% splitWord true true piece12_1baaa
theorem eq12_1baaab : splitWord true true piece12_1baaa = piece12_1baaab := by decide +kernel
@[expose] def plan12_1baaab : Plan := (.branch false (.branch true (.branch false (.curve 2236) (.curve 2310)) (.branch false (.curve 2266) (.curve 2357))) (.curve 1705))
theorem leaf12_1baaab : check false plan12_1baaab ⟨774167855104,798763253760,55926849536,58166607872⟩ piece12_1baaab = true :=
  by decide +kernel

@[expose] def plan12_1baaa : Plan := .branch true plan12_1baaaa plan12_1baaab
theorem leaf12_1baaa : check false plan12_1baaa ⟨774167855104,798763253760,53687091200,58166607872⟩ piece12_1baaa = true :=
  fork_pass (by decide +kernel) eq12_1baaaa eq12_1baaab leaf12_1baaaa leaf12_1baaab

@[expose] def piece12_1baab : ℕ := eval% splitWord true true piece12_1baa
theorem eq12_1baab : splitWord true true piece12_1baa = piece12_1baab := by decide +kernel
@[expose] def plan12_1baab : Plan := (.branch false (.curve 1245) (.curve 1362))
theorem leaf12_1baab : check false plan12_1baab ⟨774167855104,798763253760,58166607872,62646124544⟩ piece12_1baab = true :=
  by decide +kernel

@[expose] def plan12_1baa : Plan := .branch true plan12_1baaa plan12_1baab
theorem leaf12_1baa : check false plan12_1baa ⟨774167855104,798763253760,53687091200,62646124544⟩ piece12_1baa = true :=
  fork_pass (by decide +kernel) eq12_1baaa eq12_1baab leaf12_1baaa leaf12_1baab

@[expose] def piece12_1bab : ℕ := eval% splitWord false true piece12_1ba
theorem eq12_1bab : splitWord false true piece12_1ba = piece12_1bab := by decide +kernel
@[expose] def piece12_1baba : ℕ := eval% splitWord true false piece12_1bab
theorem eq12_1baba : splitWord true false piece12_1bab = piece12_1baba := by decide +kernel
@[expose] def piece12_1babaa : ℕ := eval% splitWord false false piece12_1baba
theorem eq12_1babaa : splitWord false false piece12_1baba = piece12_1babaa := by decide +kernel
@[expose] def plan12_1babaa : Plan := (.branch true (.branch false (.branch true (.curve 2377) (.branch false (.curve 2507) (.curve 2551))) (.branch true (.branch false (.curve 2500) (.curve 2543)) (.curve 2466))) (.curve 1814))
theorem leaf12_1babaa : check false plan12_1babaa ⟨798763253760,811060953088,53687091200,58166607872⟩ piece12_1babaa = true :=
  by decide +kernel

@[expose] def piece12_1babab : ℕ := eval% splitWord false true piece12_1baba
theorem eq12_1babab : splitWord false true piece12_1baba = piece12_1babab := by decide +kernel
@[expose] def plan12_1babab : Plan := (.curve 1331)
theorem leaf12_1babab : check false plan12_1babab ⟨811060953088,823358652416,53687091200,58166607872⟩ piece12_1babab = true :=
  by decide +kernel

@[expose] def plan12_1baba : Plan := .branch false plan12_1babaa plan12_1babab
theorem leaf12_1baba : check false plan12_1baba ⟨798763253760,823358652416,53687091200,58166607872⟩ piece12_1baba = true :=
  fork_pass (by decide +kernel) eq12_1babaa eq12_1babab leaf12_1babaa leaf12_1babab

@[expose] def piece12_1babb : ℕ := eval% splitWord true true piece12_1bab
theorem eq12_1babb : splitWord true true piece12_1bab = piece12_1babb := by decide +kernel
@[expose] def plan12_1babb : Plan := (.curve 1132)
theorem leaf12_1babb : check false plan12_1babb ⟨798763253760,823358652416,58166607872,62646124544⟩ piece12_1babb = true :=
  by decide +kernel

@[expose] def plan12_1bab : Plan := .branch true plan12_1baba plan12_1babb
theorem leaf12_1bab : check false plan12_1bab ⟨798763253760,823358652416,53687091200,62646124544⟩ piece12_1bab = true :=
  fork_pass (by decide +kernel) eq12_1baba eq12_1babb leaf12_1baba leaf12_1babb

@[expose] def plan12_1ba : Plan := .branch false plan12_1baa plan12_1bab
theorem leaf12_1ba : check false plan12_1ba ⟨774167855104,823358652416,53687091200,62646124544⟩ piece12_1ba = true :=
  fork_pass (by decide +kernel) eq12_1baa eq12_1bab leaf12_1baa leaf12_1bab

@[expose] def piece12_1bb : ℕ := eval% splitWord true true piece12_1b
theorem eq12_1bb : splitWord true true piece12_1b = piece12_1bb := by decide +kernel
@[expose] def plan12_1bb : Plan := (.branch false (.curve 656) (.curve 698))
theorem leaf12_1bb : check false plan12_1bb ⟨774167855104,823358652416,62646124544,71605157888⟩ piece12_1bb = true :=
  by decide +kernel

@[expose] def plan12_1b : Plan := .branch true plan12_1ba plan12_1bb
theorem leaf12_1b : check false plan12_1b ⟨774167855104,823358652416,53687091200,71605157888⟩ piece12_1b = true :=
  fork_pass (by decide +kernel) eq12_1ba eq12_1bb leaf12_1ba leaf12_1bb

@[expose] def plan12_1 : Plan := .branch true plan12_1a plan12_1b
theorem leaf12_1 : check false plan12_1 ⟨774167855104,823358652416,35769024512,71605157888⟩ base12_1 = true :=
  fork_pass (by decide +kernel) eq12_1a eq12_1b leaf12_1a leaf12_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
