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

@[expose] def piece0_7a : ℕ := eval% splitWord true false base0_7
theorem eq0_7a : splitWord true false base0_7 = piece0_7a := by decide +kernel
@[expose] def piece0_7aa : ℕ := eval% splitWord true false piece0_7a
theorem eq0_7aa : splitWord true false piece0_7a = piece0_7aa := by decide +kernel
@[expose] def piece0_7aaa : ℕ := eval% splitWord false false piece0_7aa
theorem eq0_7aaa : splitWord false false piece0_7aa = piece0_7aaa := by decide +kernel
@[expose] def plan0_7aaa : Plan := (.branch true (.branch false (.curve 1177) (.curve 1297)) (.curve 1070))
theorem leaf0_7aaa : check false plan0_7aaa ⟨0,35769024512,254745247744,264241152000⟩ piece0_7aaa = true :=
  by decide +kernel

@[expose] def piece0_7aab : ℕ := eval% splitWord false true piece0_7aa
theorem eq0_7aab : splitWord false true piece0_7aa = piece0_7aab := by decide +kernel
@[expose] def piece0_7aaba : ℕ := eval% splitWord true false piece0_7aab
theorem eq0_7aaba : splitWord true false piece0_7aab = piece0_7aaba := by decide +kernel
@[expose] def plan0_7aaba : Plan := (.branch false (.curve 1203) (.curve 1319))
theorem leaf0_7aaba : check false plan0_7aaba ⟨35769024512,71538049024,254745247744,259493199872⟩ piece0_7aaba = true :=
  by decide +kernel

@[expose] def piece0_7aabb : ℕ := eval% splitWord true true piece0_7aab
theorem eq0_7aabb : splitWord true true piece0_7aab = piece0_7aabb := by decide +kernel
@[expose] def plan0_7aabb : Plan := (.branch false (.curve 1261) (.branch true (.curve 1786) (.branch false (.branch true (.curve 2400) (.curve 2459)) (.branch true (.curve 2423) (.curve 2479)))))
theorem leaf0_7aabb : check false plan0_7aabb ⟨35769024512,71538049024,259493199872,264241152000⟩ piece0_7aabb = true :=
  by decide +kernel

@[expose] def plan0_7aab : Plan := .branch true plan0_7aaba plan0_7aabb
theorem leaf0_7aab : check false plan0_7aab ⟨35769024512,71538049024,254745247744,264241152000⟩ piece0_7aab = true :=
  fork_pass (by decide +kernel) eq0_7aaba eq0_7aabb leaf0_7aaba leaf0_7aabb

@[expose] def plan0_7aa : Plan := .branch false plan0_7aaa plan0_7aab
theorem leaf0_7aa : check false plan0_7aa ⟨0,71538049024,254745247744,264241152000⟩ piece0_7aa = true :=
  fork_pass (by decide +kernel) eq0_7aaa eq0_7aab leaf0_7aaa leaf0_7aab

@[expose] def piece0_7ab : ℕ := eval% splitWord true true piece0_7a
theorem eq0_7ab : splitWord true true piece0_7a = piece0_7ab := by decide +kernel
@[expose] def piece0_7aba : ℕ := eval% splitWord false false piece0_7ab
theorem eq0_7aba : splitWord false false piece0_7ab = piece0_7aba := by decide +kernel
@[expose] def plan0_7aba : Plan := (.branch true (.curve 984) (.branch false (.curve 1247) (.branch true (.curve 1781) (.branch false (.curve 1973) (.curve 2059)))))
theorem leaf0_7aba : check false plan0_7aba ⟨0,35769024512,264241152000,273737056256⟩ piece0_7aba = true :=
  by decide +kernel

@[expose] def piece0_7abb : ℕ := eval% splitWord false true piece0_7ab
theorem eq0_7abb : splitWord false true piece0_7ab = piece0_7abb := by decide +kernel
@[expose] def plan0_7abb : Plan := (.branch true (.branch false (.curve 1214) (.branch true (.branch false (.branch true (.curve 2383) (.curve 2440)) (.curve 2006)) (.curve 1865))) (.curve 1141))
theorem leaf0_7abb : check false plan0_7abb ⟨35769024512,71538049024,264241152000,273737056256⟩ piece0_7abb = true :=
  by decide +kernel

@[expose] def plan0_7ab : Plan := .branch false plan0_7aba plan0_7abb
theorem leaf0_7ab : check false plan0_7ab ⟨0,71538049024,264241152000,273737056256⟩ piece0_7ab = true :=
  fork_pass (by decide +kernel) eq0_7aba eq0_7abb leaf0_7aba leaf0_7abb

@[expose] def plan0_7a : Plan := .branch true plan0_7aa plan0_7ab
theorem leaf0_7a : check false plan0_7a ⟨0,71538049024,254745247744,273737056256⟩ piece0_7a = true :=
  fork_pass (by decide +kernel) eq0_7aa eq0_7ab leaf0_7aa leaf0_7ab

@[expose] def piece0_7b : ℕ := eval% splitWord true true base0_7
theorem eq0_7b : splitWord true true base0_7 = piece0_7b := by decide +kernel
@[expose] def piece0_7ba : ℕ := eval% splitWord false false piece0_7b
theorem eq0_7ba : splitWord false false piece0_7b = piece0_7ba := by decide +kernel
@[expose] def plan0_7ba : Plan := (.branch true (.branch true (.branch false (.curve 1225) (.curve 1342)) (.branch false (.curve 1284) (.curve 1397))) (.branch false (.curve 860) (.curve 933)))
theorem leaf0_7ba : check false plan0_7ba ⟨0,35769024512,273737056256,292728864768⟩ piece0_7ba = true :=
  by decide +kernel

@[expose] def piece0_7bb : ℕ := eval% splitWord false true piece0_7b
theorem eq0_7bb : splitWord false true piece0_7b = piece0_7bb := by decide +kernel
@[expose] def plan0_7bb : Plan := (.branch true (.branch false (.branch true (.curve 1421) (.curve 1502)) (.curve 903)) (.branch false (.branch true (.curve 1439) (.branch false (.curve 1615) (.curve 1679))) (.curve 941)))
theorem leaf0_7bb : check false plan0_7bb ⟨35769024512,71538049024,273737056256,292728864768⟩ piece0_7bb = true :=
  by decide +kernel

@[expose] def plan0_7b : Plan := .branch false plan0_7ba plan0_7bb
theorem leaf0_7b : check false plan0_7b ⟨0,71538049024,273737056256,292728864768⟩ piece0_7b = true :=
  fork_pass (by decide +kernel) eq0_7ba eq0_7bb leaf0_7ba leaf0_7bb

@[expose] def plan0_7 : Plan := .branch true plan0_7a plan0_7b
theorem leaf0_7 : check false plan0_7 ⟨0,71538049024,254745247744,292728864768⟩ base0_7 = true :=
  fork_pass (by decide +kernel) eq0_7a eq0_7b leaf0_7a leaf0_7b

end FormalChemResearch.PerdewSunFx.D128.Replay
