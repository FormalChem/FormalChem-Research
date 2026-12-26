module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F050
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F050
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece6_1a : ℕ := eval% splitWord true false base6_1
theorem eq6_1a : splitWord true false base6_1 = piece6_1a := by decide +kernel
@[expose] def piece6_1aa : ℕ := eval% splitWord true false piece6_1a
theorem eq6_1aa : splitWord true false piece6_1a = piece6_1aa := by decide +kernel
@[expose] def plan6_1aa : Plan := (.branch true (.curve 736) (.branch true (.curve 1060) (.branch false (.curve 1294) (.curve 1407))))
theorem leaf6_1aa : check false plan6_1aa ⟨418625093632,483854909440,35769024512,44728057856⟩ piece6_1aa = true :=
  by decide +kernel

@[expose] def piece6_1ab : ℕ := eval% splitWord true true piece6_1a
theorem eq6_1ab : splitWord true true piece6_1a = piece6_1ab := by decide +kernel
@[expose] def plan6_1ab : Plan := (.branch true (.branch false (.curve 851) (.branch true (.curve 1459) (.branch false (.branch true (.curve 2095) (.curve 2173)) (.curve 1689)))) (.curve 812))
theorem leaf6_1ab : check false plan6_1ab ⟨418625093632,483854909440,44728057856,53687091200⟩ piece6_1ab = true :=
  by decide +kernel

@[expose] def plan6_1a : Plan := .branch true plan6_1aa plan6_1ab
theorem leaf6_1a : check false plan6_1a ⟨418625093632,483854909440,35769024512,53687091200⟩ piece6_1a = true :=
  fork_pass (by decide +kernel) eq6_1aa eq6_1ab leaf6_1aa leaf6_1ab

@[expose] def piece6_1b : ℕ := eval% splitWord true true base6_1
theorem eq6_1b : splitWord true true base6_1 = piece6_1b := by decide +kernel
@[expose] def piece6_1ba : ℕ := eval% splitWord true false piece6_1b
theorem eq6_1ba : splitWord true false piece6_1b = piece6_1ba := by decide +kernel
@[expose] def plan6_1ba : Plan := (.curve 531)
theorem leaf6_1ba : check false plan6_1ba ⟨418625093632,483854909440,53687091200,62646124544⟩ piece6_1ba = true :=
  by decide +kernel

@[expose] def piece6_1bb : ℕ := eval% splitWord true true piece6_1b
theorem eq6_1bb : splitWord true true piece6_1b = piece6_1bb := by decide +kernel
@[expose] def piece6_1bba : ℕ := eval% splitWord true false piece6_1bb
theorem eq6_1bba : splitWord true false piece6_1bb = piece6_1bba := by decide +kernel
@[expose] def plan6_1bba : Plan := (.curve 753)
theorem leaf6_1bba : check false plan6_1bba ⟨418625093632,483854909440,62646124544,67125641216⟩ piece6_1bba = true :=
  by decide +kernel

@[expose] def piece6_1bbb : ℕ := eval% splitWord true true piece6_1bb
theorem eq6_1bbb : splitWord true true piece6_1bb = piece6_1bbb := by decide +kernel
@[expose] def piece6_1bbba : ℕ := eval% splitWord false false piece6_1bbb
theorem eq6_1bbba : splitWord false false piece6_1bbb = piece6_1bbba := by decide +kernel
@[expose] def plan6_1bbba : Plan := (.curve 887)
theorem leaf6_1bbba : check false plan6_1bbba ⟨418625093632,451240001536,67125641216,71605157888⟩ piece6_1bbba = true :=
  by decide +kernel

@[expose] def piece6_1bbbb : ℕ := eval% splitWord false true piece6_1bbb
theorem eq6_1bbbb : splitWord false true piece6_1bbb = piece6_1bbbb := by decide +kernel
@[expose] def piece6_1bbbba : ℕ := eval% splitWord true false piece6_1bbbb
theorem eq6_1bbbba : splitWord true false piece6_1bbbb = piece6_1bbbba := by decide +kernel
@[expose] def piece6_1bbbbaa : ℕ := eval% splitWord false false piece6_1bbbba
theorem eq6_1bbbbaa : splitWord false false piece6_1bbbba = piece6_1bbbbaa := by decide +kernel
@[expose] def plan6_1bbbbaa : Plan := (.curve 1602)
theorem leaf6_1bbbbaa : check false plan6_1bbbbaa ⟨451240001536,467547455488,67125641216,69365399552⟩ piece6_1bbbbaa = true :=
  by decide +kernel

@[expose] def piece6_1bbbbab : ℕ := eval% splitWord false true piece6_1bbbba
theorem eq6_1bbbbab : splitWord false true piece6_1bbbba = piece6_1bbbbab := by decide +kernel
@[expose] def piece6_1bbbbaba : ℕ := eval% splitWord true false piece6_1bbbbab
theorem eq6_1bbbbaba : splitWord true false piece6_1bbbbab = piece6_1bbbbaba := by decide +kernel
@[expose] def plan6_1bbbbaba : Plan := (.branch false (.curve 2244) (.curve 2318))
theorem leaf6_1bbbbaba : check false plan6_1bbbbaba ⟨467547455488,483854909440,67125641216,68245520384⟩ piece6_1bbbbaba = true :=
  by decide +kernel

@[expose] def piece6_1bbbbabb : ℕ := eval% splitWord true true piece6_1bbbbab
theorem eq6_1bbbbabb : splitWord true true piece6_1bbbbab = piece6_1bbbbabb := by decide +kernel
@[expose] def piece6_1bbbbabba : ℕ := eval% splitWord false false piece6_1bbbbabb
theorem eq6_1bbbbabba : splitWord false false piece6_1bbbbabb = piece6_1bbbbabba := by decide +kernel
@[expose] def plan6_1bbbbabba : Plan := (.branch true (.curve 2609) (.branch false (.curve 2756) (.branch true (.curve 2981) (.branch false (.curve 3129) (.curve 3192)))))
theorem leaf6_1bbbbabba : check false plan6_1bbbbabba ⟨467547455488,475701182464,68245520384,69365399552⟩ piece6_1bbbbabba = true :=
  by decide +kernel

@[expose] def piece6_1bbbbabbb : ℕ := eval% splitWord false true piece6_1bbbbabb
theorem eq6_1bbbbabbb : splitWord false true piece6_1bbbbabb = piece6_1bbbbabbb := by decide +kernel
@[expose] def piece6_1bbbbabbba : ℕ := eval% splitWord true false piece6_1bbbbabbb
theorem eq6_1bbbbabbba : splitWord true false piece6_1bbbbabbb = piece6_1bbbbabbba := by decide +kernel
@[expose] def plan6_1bbbbabbba : Plan := (.branch false (.branch true (.curve 2934) (.branch false (.curve 3114) (.branch true (.curve 3237) (.curve 3269)))) (.branch true (.branch false (.curve 3102) (.curve 3158)) (.curve 3050)))
theorem leaf6_1bbbbabbba : check false plan6_1bbbbabbba ⟨475701182464,483854909440,68245520384,68805459968⟩ piece6_1bbbbabbba = true :=
  by decide +kernel

@[expose] def piece6_1bbbbabbbb : ℕ := eval% splitWord true true piece6_1bbbbabbb
theorem eq6_1bbbbabbbb : splitWord true true piece6_1bbbbabbb = piece6_1bbbbabbbb := by decide +kernel
@[expose] def plan6_1bbbbabbbb : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 3214) (.curve 3245)) (.curve 3149)) (.curve 3034)) (.curve 2833))
theorem leaf6_1bbbbabbbb : check false plan6_1bbbbabbbb ⟨475701182464,483854909440,68805459968,69365399552⟩ piece6_1bbbbabbbb = true :=
  by decide +kernel

@[expose] def plan6_1bbbbabbb : Plan := .branch true plan6_1bbbbabbba plan6_1bbbbabbbb
theorem leaf6_1bbbbabbb : check false plan6_1bbbbabbb ⟨475701182464,483854909440,68245520384,69365399552⟩ piece6_1bbbbabbb = true :=
  fork_pass (by decide +kernel) eq6_1bbbbabbba eq6_1bbbbabbbb leaf6_1bbbbabbba leaf6_1bbbbabbbb

@[expose] def plan6_1bbbbabb : Plan := .branch false plan6_1bbbbabba plan6_1bbbbabbb
theorem leaf6_1bbbbabb : check false plan6_1bbbbabb ⟨467547455488,483854909440,68245520384,69365399552⟩ piece6_1bbbbabb = true :=
  fork_pass (by decide +kernel) eq6_1bbbbabba eq6_1bbbbabbb leaf6_1bbbbabba leaf6_1bbbbabbb

@[expose] def plan6_1bbbbab : Plan := .branch true plan6_1bbbbaba plan6_1bbbbabb
theorem leaf6_1bbbbab : check false plan6_1bbbbab ⟨467547455488,483854909440,67125641216,69365399552⟩ piece6_1bbbbab = true :=
  fork_pass (by decide +kernel) eq6_1bbbbaba eq6_1bbbbabb leaf6_1bbbbaba leaf6_1bbbbabb

@[expose] def plan6_1bbbba : Plan := .branch false plan6_1bbbbaa plan6_1bbbbab
theorem leaf6_1bbbba : check false plan6_1bbbba ⟨451240001536,483854909440,67125641216,69365399552⟩ piece6_1bbbba = true :=
  fork_pass (by decide +kernel) eq6_1bbbbaa eq6_1bbbbab leaf6_1bbbbaa leaf6_1bbbbab

@[expose] def piece6_1bbbbb : ℕ := eval% splitWord true true piece6_1bbbb
theorem eq6_1bbbbb : splitWord true true piece6_1bbbb = piece6_1bbbbb := by decide +kernel
@[expose] def piece6_1bbbbba : ℕ := eval% splitWord false false piece6_1bbbbb
theorem eq6_1bbbbba : splitWord false false piece6_1bbbbb = piece6_1bbbbba := by decide +kernel
@[expose] def plan6_1bbbbba : Plan := (.branch true (.branch false (.curve 2235) (.branch true (.curve 2621) (.curve 2687))) (.branch false (.curve 2265) (.branch true (.curve 2632) (.curve 2699))))
theorem leaf6_1bbbbba : check false plan6_1bbbbba ⟨451240001536,467547455488,69365399552,71605157888⟩ piece6_1bbbbba = true :=
  by decide +kernel

@[expose] def piece6_1bbbbbb : ℕ := eval% splitWord false true piece6_1bbbbb
theorem eq6_1bbbbbb : splitWord false true piece6_1bbbbb = piece6_1bbbbbb := by decide +kernel
@[expose] def plan6_1bbbbbb : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 2723) (.curve 2776)) (.curve 2664)) (.curve 2334)) (.curve 2207))
theorem leaf6_1bbbbbb : check false plan6_1bbbbbb ⟨467547455488,483854909440,69365399552,71605157888⟩ piece6_1bbbbbb = true :=
  by decide +kernel

@[expose] def plan6_1bbbbb : Plan := .branch false plan6_1bbbbba plan6_1bbbbbb
theorem leaf6_1bbbbb : check false plan6_1bbbbb ⟨451240001536,483854909440,69365399552,71605157888⟩ piece6_1bbbbb = true :=
  fork_pass (by decide +kernel) eq6_1bbbbba eq6_1bbbbbb leaf6_1bbbbba leaf6_1bbbbbb

@[expose] def plan6_1bbbb : Plan := .branch true plan6_1bbbba plan6_1bbbbb
theorem leaf6_1bbbb : check false plan6_1bbbb ⟨451240001536,483854909440,67125641216,71605157888⟩ piece6_1bbbb = true :=
  fork_pass (by decide +kernel) eq6_1bbbba eq6_1bbbbb leaf6_1bbbba leaf6_1bbbbb

@[expose] def plan6_1bbb : Plan := .branch false plan6_1bbba plan6_1bbbb
theorem leaf6_1bbb : check false plan6_1bbb ⟨418625093632,483854909440,67125641216,71605157888⟩ piece6_1bbb = true :=
  fork_pass (by decide +kernel) eq6_1bbba eq6_1bbbb leaf6_1bbba leaf6_1bbbb

@[expose] def plan6_1bb : Plan := .branch true plan6_1bba plan6_1bbb
theorem leaf6_1bb : check false plan6_1bb ⟨418625093632,483854909440,62646124544,71605157888⟩ piece6_1bb = true :=
  fork_pass (by decide +kernel) eq6_1bba eq6_1bbb leaf6_1bba leaf6_1bbb

@[expose] def plan6_1b : Plan := .branch true plan6_1ba plan6_1bb
theorem leaf6_1b : check false plan6_1b ⟨418625093632,483854909440,53687091200,71605157888⟩ piece6_1b = true :=
  fork_pass (by decide +kernel) eq6_1ba eq6_1bb leaf6_1ba leaf6_1bb

@[expose] def plan6_1 : Plan := .branch true plan6_1a plan6_1b
theorem leaf6_1 : check false plan6_1 ⟨418625093632,483854909440,35769024512,71605157888⟩ base6_1 = true :=
  fork_pass (by decide +kernel) eq6_1a eq6_1b leaf6_1a leaf6_1b

end FormalChemResearch.PerdewSunFx.D128.Replay
