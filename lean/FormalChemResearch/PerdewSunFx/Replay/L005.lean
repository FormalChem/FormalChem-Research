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

@[expose] def piece0_5a : ℕ := eval% splitWord true false base0_5
theorem eq0_5a : splitWord true false base0_5 = piece0_5a := by decide +kernel
@[expose] def piece0_5aa : ℕ := eval% splitWord true false piece0_5a
theorem eq0_5aa : splitWord true false piece0_5a = piece0_5aa := by decide +kernel
@[expose] def plan0_5aa : Plan := (.branch false (.curve 617) (.branch true (.branch false (.curve 1202) (.curve 1318)) (.branch false (.branch true (.curve 1735) (.curve 1834)) (.curve 1373))))
theorem leaf0_5aa : check false plan0_5aa ⟨0,71538049024,180388626432,189616095232⟩ piece0_5aa = true :=
  by decide +kernel

@[expose] def piece0_5ab : ℕ := eval% splitWord true true piece0_5a
theorem eq0_5ab : splitWord true true piece0_5a = piece0_5ab := by decide +kernel
@[expose] def piece0_5aba : ℕ := eval% splitWord false false piece0_5ab
theorem eq0_5aba : splitWord false false piece0_5ab = piece0_5aba := by decide +kernel
@[expose] def plan0_5aba : Plan := (.branch true (.branch false (.curve 1191) (.curve 1313)) (.branch false (.branch true (.branch false (.branch true (.curve 2379) (.curve 2434)) (.curve 1990)) (.curve 1831)) (.curve 1363)))
theorem leaf0_5aba : check false plan0_5aba ⟨0,35769024512,189616095232,198843564032⟩ piece0_5aba = true :=
  by decide +kernel

@[expose] def piece0_5abb : ℕ := eval% splitWord false true piece0_5ab
theorem eq0_5abb : splitWord false true piece0_5ab = piece0_5abb := by decide +kernel
@[expose] def plan0_5abb : Plan := (.branch true (.branch false (.curve 1213) (.curve 1333)) (.branch false (.branch true (.curve 1739) (.curve 1838)) (.curve 1386)))
theorem leaf0_5abb : check false plan0_5abb ⟨35769024512,71538049024,189616095232,198843564032⟩ piece0_5abb = true :=
  by decide +kernel

@[expose] def plan0_5ab : Plan := .branch false plan0_5aba plan0_5abb
theorem leaf0_5ab : check false plan0_5ab ⟨0,71538049024,189616095232,198843564032⟩ piece0_5ab = true :=
  fork_pass (by decide +kernel) eq0_5aba eq0_5abb leaf0_5aba leaf0_5abb

@[expose] def plan0_5a : Plan := .branch true plan0_5aa plan0_5ab
theorem leaf0_5a : check false plan0_5a ⟨0,71538049024,180388626432,198843564032⟩ piece0_5a = true :=
  fork_pass (by decide +kernel) eq0_5aa eq0_5ab leaf0_5aa leaf0_5ab

@[expose] def piece0_5b : ℕ := eval% splitWord true true base0_5
theorem eq0_5b : splitWord true true base0_5 = piece0_5b := by decide +kernel
@[expose] def piece0_5ba : ℕ := eval% splitWord true false piece0_5b
theorem eq0_5ba : splitWord true false piece0_5b = piece0_5ba := by decide +kernel
@[expose] def piece0_5baa : ℕ := eval% splitWord false false piece0_5ba
theorem eq0_5baa : splitWord false false piece0_5ba = piece0_5baa := by decide +kernel
@[expose] def plan0_5baa : Plan := (.branch true (.branch false (.curve 1184) (.curve 1308)) (.branch false (.curve 1241) (.curve 1356)))
theorem leaf0_5baa : check false plan0_5baa ⟨0,35769024512,198843564032,208071032832⟩ piece0_5baa = true :=
  by decide +kernel

@[expose] def piece0_5bab : ℕ := eval% splitWord false true piece0_5ba
theorem eq0_5bab : splitWord false true piece0_5ba = piece0_5bab := by decide +kernel
@[expose] def plan0_5bab : Plan := (.branch true (.branch false (.branch true (.curve 1719) (.curve 1812)) (.curve 1328)) (.curve 1126))
theorem leaf0_5bab : check false plan0_5bab ⟨35769024512,71538049024,198843564032,208071032832⟩ piece0_5bab = true :=
  by decide +kernel

@[expose] def plan0_5ba : Plan := .branch false plan0_5baa plan0_5bab
theorem leaf0_5ba : check false plan0_5ba ⟨0,71538049024,198843564032,208071032832⟩ piece0_5ba = true :=
  fork_pass (by decide +kernel) eq0_5baa eq0_5bab leaf0_5baa leaf0_5bab

@[expose] def piece0_5bb : ℕ := eval% splitWord true true piece0_5b
theorem eq0_5bb : splitWord true true piece0_5b = piece0_5bb := by decide +kernel
@[expose] def piece0_5bba : ℕ := eval% splitWord false false piece0_5bb
theorem eq0_5bba : splitWord false false piece0_5bb = piece0_5bba := by decide +kernel
@[expose] def plan0_5bba : Plan := (.branch true (.branch false (.curve 1197) (.branch true (.branch false (.curve 1927) (.curve 2001)) (.curve 1857))) (.curve 1102))
theorem leaf0_5bba : check false plan0_5bba ⟨0,35769024512,208071032832,217298501632⟩ piece0_5bba = true :=
  by decide +kernel

@[expose] def piece0_5bbb : ℕ := eval% splitWord false true piece0_5bb
theorem eq0_5bbb : splitWord false true piece0_5bb = piece0_5bbb := by decide +kernel
@[expose] def plan0_5bbb : Plan := (.branch true (.branch false (.curve 1219) (.curve 1339)) (.branch false (.curve 1277) (.curve 1391)))
theorem leaf0_5bbb : check false plan0_5bbb ⟨35769024512,71538049024,208071032832,217298501632⟩ piece0_5bbb = true :=
  by decide +kernel

@[expose] def plan0_5bb : Plan := .branch false plan0_5bba plan0_5bbb
theorem leaf0_5bb : check false plan0_5bb ⟨0,71538049024,208071032832,217298501632⟩ piece0_5bb = true :=
  fork_pass (by decide +kernel) eq0_5bba eq0_5bbb leaf0_5bba leaf0_5bbb

@[expose] def plan0_5b : Plan := .branch true plan0_5ba plan0_5bb
theorem leaf0_5b : check false plan0_5b ⟨0,71538049024,198843564032,217298501632⟩ piece0_5b = true :=
  fork_pass (by decide +kernel) eq0_5ba eq0_5bb leaf0_5ba leaf0_5bb

@[expose] def plan0_5 : Plan := .branch true plan0_5a plan0_5b
theorem leaf0_5 : check false plan0_5 ⟨0,71538049024,180388626432,217298501632⟩ base0_5 = true :=
  fork_pass (by decide +kernel) eq0_5a eq0_5b leaf0_5a leaf0_5b

end FormalChemResearch.PerdewSunFx.D128.Replay
