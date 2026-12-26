module

public import FormalChemResearch.PerdewSunFx.BranchPass
public import FormalChemResearch.PerdewSunFx.Replay.F017
meta import FormalChemResearch.PerdewSunFx.BranchPass
meta import FormalChemResearch.PerdewSunFx.Replay.F017
meta import FormalChemResearch.PerdewSunFx.Gather
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def piece2_3a : ℕ := eval% splitWord true false base2_3
theorem eq2_3a : splitWord true false base2_3 = piece2_3a := by decide +kernel
@[expose] def piece2_3aa : ℕ := eval% splitWord true false piece2_3a
theorem eq2_3aa : splitWord true false piece2_3a = piece2_3aa := by decide +kernel
@[expose] def plan2_3aa : Plan := (.branch true (.branch false (.branch true (.curve 1424) (.curve 1506)) (.curve 910)) (.branch false (.curve 871) (.branch true (.curve 1469) (.curve 1549))))
theorem leaf2_3aa : check false plan2_3aa ⟨142740553728,213339078656,107575508992,116635205632⟩ piece2_3aa = true :=
  by decide +kernel

@[expose] def piece2_3ab : ℕ := eval% splitWord true true piece2_3a
theorem eq2_3ab : splitWord true true piece2_3a = piece2_3ab := by decide +kernel
@[expose] def plan2_3ab : Plan := (.branch false (.branch true (.curve 985) (.curve 1093)) (.curve 682))
theorem leaf2_3ab : check false plan2_3ab ⟨142740553728,213339078656,116635205632,125694902272⟩ piece2_3ab = true :=
  by decide +kernel

@[expose] def plan2_3a : Plan := .branch true plan2_3aa plan2_3ab
theorem leaf2_3a : check false plan2_3a ⟨142740553728,213339078656,107575508992,125694902272⟩ piece2_3a = true :=
  fork_pass (by decide +kernel) eq2_3aa eq2_3ab leaf2_3aa leaf2_3ab

@[expose] def piece2_3b : ℕ := eval% splitWord true true base2_3
theorem eq2_3b : splitWord true true base2_3 = piece2_3b := by decide +kernel
@[expose] def piece2_3ba : ℕ := eval% splitWord true false piece2_3b
theorem eq2_3ba : splitWord true false piece2_3b = piece2_3ba := by decide +kernel
@[expose] def plan2_3ba : Plan := (.branch false (.branch true (.curve 973) (.curve 1084)) (.branch true (.curve 1016) (.curve 1128)))
theorem leaf2_3ba : check false plan2_3ba ⟨142740553728,213339078656,125694902272,134754598912⟩ piece2_3ba = true :=
  by decide +kernel

@[expose] def piece2_3bb : ℕ := eval% splitWord true true piece2_3b
theorem eq2_3bb : splitWord true true piece2_3b = piece2_3bb := by decide +kernel
@[expose] def piece2_3bba : ℕ := eval% splitWord false false piece2_3bb
theorem eq2_3bba : splitWord false false piece2_3bb = piece2_3bba := by decide +kernel
@[expose] def piece2_3bbaa : ℕ := eval% splitWord true false piece2_3bba
theorem eq2_3bbaa : splitWord true false piece2_3bba = piece2_3bbaa := by decide +kernel
@[expose] def piece2_3bbaaa : ℕ := eval% splitWord false false piece2_3bbaa
theorem eq2_3bbaaa : splitWord false false piece2_3bbaa = piece2_3bbaaa := by decide +kernel
@[expose] def piece2_3bbaaaa : ℕ := eval% splitWord true false piece2_3bbaaa
theorem eq2_3bbaaaa : splitWord true false piece2_3bbaaa = piece2_3bbaaaa := by decide +kernel
@[expose] def plan2_3bbaaaa : Plan := (.branch false (.curve 1911) (.curve 1981))
theorem leaf2_3bbaaaa : check false plan2_3bbaaaa ⟨142740553728,160390184960,134754598912,137019523072⟩ piece2_3bbaaaa = true :=
  by decide +kernel

@[expose] def piece2_3bbaaab : ℕ := eval% splitWord true true piece2_3bbaaa
theorem eq2_3bbaaab : splitWord true true piece2_3bbaaa = piece2_3bbaaab := by decide +kernel
@[expose] def plan2_3bbaaab : Plan := (.branch false (.curve 1949) (.branch true (.curve 2414) (.branch false (.curve 2521) (.branch true (.curve 2857) (.branch false (.curve 2905) (.curve 2917))))))
theorem leaf2_3bbaaab : check false plan2_3bbaaab ⟨142740553728,160390184960,137019523072,139284447232⟩ piece2_3bbaaab = true :=
  by decide +kernel

@[expose] def plan2_3bbaaa : Plan := .branch true plan2_3bbaaaa plan2_3bbaaab
theorem leaf2_3bbaaa : check false plan2_3bbaaa ⟨142740553728,160390184960,134754598912,139284447232⟩ piece2_3bbaaa = true :=
  fork_pass (by decide +kernel) eq2_3bbaaaa eq2_3bbaaab leaf2_3bbaaaa leaf2_3bbaaab

@[expose] def piece2_3bbaab : ℕ := eval% splitWord false true piece2_3bbaa
theorem eq2_3bbaab : splitWord false true piece2_3bbaa = piece2_3bbaab := by decide +kernel
@[expose] def plan2_3bbaab : Plan := (.branch true (.curve 1758) (.branch false (.branch true (.curve 2394) (.branch false (.branch true (.curve 2845) (.curve 2871)) (.curve 2557))) (.curve 2049)))
theorem leaf2_3bbaab : check false plan2_3bbaab ⟨160390184960,178039816192,134754598912,139284447232⟩ piece2_3bbaab = true :=
  by decide +kernel

@[expose] def plan2_3bbaa : Plan := .branch false plan2_3bbaaa plan2_3bbaab
theorem leaf2_3bbaa : check false plan2_3bbaa ⟨142740553728,178039816192,134754598912,139284447232⟩ piece2_3bbaa = true :=
  fork_pass (by decide +kernel) eq2_3bbaaa eq2_3bbaab leaf2_3bbaaa leaf2_3bbaab

@[expose] def piece2_3bbab : ℕ := eval% splitWord true true piece2_3bba
theorem eq2_3bbab : splitWord true true piece2_3bba = piece2_3bbab := by decide +kernel
@[expose] def piece2_3bbaba : ℕ := eval% splitWord false false piece2_3bbab
theorem eq2_3bbaba : splitWord false false piece2_3bbab = piece2_3bbaba := by decide +kernel
@[expose] def plan2_3bbaba : Plan := (.curve 1254)
theorem leaf2_3bbaba : check false plan2_3bbaba ⟨142740553728,160390184960,139284447232,143814295552⟩ piece2_3bbaba = true :=
  by decide +kernel

@[expose] def piece2_3bbabb : ℕ := eval% splitWord false true piece2_3bbab
theorem eq2_3bbabb : splitWord false true piece2_3bbab = piece2_3bbabb := by decide +kernel
@[expose] def piece2_3bbabba : ℕ := eval% splitWord true false piece2_3bbabb
theorem eq2_3bbabba : splitWord true false piece2_3bbabb = piece2_3bbabba := by decide +kernel
@[expose] def piece2_3bbabbaa : ℕ := eval% splitWord false false piece2_3bbabba
theorem eq2_3bbabbaa : splitWord false false piece2_3bbabba = piece2_3bbabbaa := by decide +kernel
@[expose] def plan2_3bbabbaa : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 2892) (.curve 2907)) (.curve 2862)) (.branch true (.curve 2851) (.branch false (.curve 2901) (.curve 2915)))) (.curve 2443))
theorem leaf2_3bbabbaa : check false plan2_3bbabbaa ⟨160390184960,169215000576,139284447232,141549371392⟩ piece2_3bbabbaa = true :=
  by decide +kernel

@[expose] def piece2_3bbabbab : ℕ := eval% splitWord false true piece2_3bbabba
theorem eq2_3bbabbab : splitWord false true piece2_3bbabba = piece2_3bbabbab := by decide +kernel
@[expose] def plan2_3bbabbab : Plan := (.branch true (.curve 2412) (.curve 2471))
theorem leaf2_3bbabbab : check false plan2_3bbabbab ⟨169215000576,178039816192,139284447232,141549371392⟩ piece2_3bbabbab = true :=
  by decide +kernel

@[expose] def plan2_3bbabba : Plan := .branch false plan2_3bbabbaa plan2_3bbabbab
theorem leaf2_3bbabba : check false plan2_3bbabba ⟨160390184960,178039816192,139284447232,141549371392⟩ piece2_3bbabba = true :=
  fork_pass (by decide +kernel) eq2_3bbabbaa eq2_3bbabbab leaf2_3bbabbaa leaf2_3bbabbab

@[expose] def piece2_3bbabbb : ℕ := eval% splitWord true true piece2_3bbabb
theorem eq2_3bbabbb : splitWord true true piece2_3bbabb = piece2_3bbabbb := by decide +kernel
@[expose] def plan2_3bbabbb : Plan := (.curve 1883)
theorem leaf2_3bbabbb : check false plan2_3bbabbb ⟨160390184960,178039816192,141549371392,143814295552⟩ piece2_3bbabbb = true :=
  by decide +kernel

@[expose] def plan2_3bbabb : Plan := .branch true plan2_3bbabba plan2_3bbabbb
theorem leaf2_3bbabb : check false plan2_3bbabb ⟨160390184960,178039816192,139284447232,143814295552⟩ piece2_3bbabb = true :=
  fork_pass (by decide +kernel) eq2_3bbabba eq2_3bbabbb leaf2_3bbabba leaf2_3bbabbb

@[expose] def plan2_3bbab : Plan := .branch false plan2_3bbaba plan2_3bbabb
theorem leaf2_3bbab : check false plan2_3bbab ⟨142740553728,178039816192,139284447232,143814295552⟩ piece2_3bbab = true :=
  fork_pass (by decide +kernel) eq2_3bbaba eq2_3bbabb leaf2_3bbaba leaf2_3bbabb

@[expose] def plan2_3bba : Plan := .branch true plan2_3bbaa plan2_3bbab
theorem leaf2_3bba : check false plan2_3bba ⟨142740553728,178039816192,134754598912,143814295552⟩ piece2_3bba = true :=
  fork_pass (by decide +kernel) eq2_3bbaa eq2_3bbab leaf2_3bbaa leaf2_3bbab

@[expose] def piece2_3bbb : ℕ := eval% splitWord false true piece2_3bb
theorem eq2_3bbb : splitWord false true piece2_3bb = piece2_3bbb := by decide +kernel
@[expose] def piece2_3bbba : ℕ := eval% splitWord true false piece2_3bbb
theorem eq2_3bbba : splitWord true false piece2_3bbb = piece2_3bbba := by decide +kernel
@[expose] def plan2_3bbba : Plan := (.curve 1041)
theorem leaf2_3bbba : check false plan2_3bbba ⟨178039816192,213339078656,134754598912,139284447232⟩ piece2_3bbba = true :=
  by decide +kernel

@[expose] def piece2_3bbbb : ℕ := eval% splitWord true true piece2_3bbb
theorem eq2_3bbbb : splitWord true true piece2_3bbb = piece2_3bbbb := by decide +kernel
@[expose] def piece2_3bbbba : ℕ := eval% splitWord false false piece2_3bbbb
theorem eq2_3bbbba : splitWord false false piece2_3bbbb = piece2_3bbbba := by decide +kernel
@[expose] def plan2_3bbbba : Plan := (.branch true (.curve 1744) (.branch false (.branch true (.curve 2391) (.curve 2454)) (.branch true (.curve 2415) (.branch false (.curve 2522) (.curve 2567)))))
theorem leaf2_3bbbba : check false plan2_3bbbba ⟨178039816192,195689447424,139284447232,143814295552⟩ piece2_3bbbba = true :=
  by decide +kernel

@[expose] def piece2_3bbbbb : ℕ := eval% splitWord false true piece2_3bbbb
theorem eq2_3bbbbb : splitWord false true piece2_3bbbb = piece2_3bbbbb := by decide +kernel
@[expose] def plan2_3bbbbb : Plan := (.branch true (.curve 1792) (.branch false (.branch true (.curve 2402) (.curve 2461)) (.curve 2062)))
theorem leaf2_3bbbbb : check false plan2_3bbbbb ⟨195689447424,213339078656,139284447232,143814295552⟩ piece2_3bbbbb = true :=
  by decide +kernel

@[expose] def plan2_3bbbb : Plan := .branch false plan2_3bbbba plan2_3bbbbb
theorem leaf2_3bbbb : check false plan2_3bbbb ⟨178039816192,213339078656,139284447232,143814295552⟩ piece2_3bbbb = true :=
  fork_pass (by decide +kernel) eq2_3bbbba eq2_3bbbbb leaf2_3bbbba leaf2_3bbbbb

@[expose] def plan2_3bbb : Plan := .branch true plan2_3bbba plan2_3bbbb
theorem leaf2_3bbb : check false plan2_3bbb ⟨178039816192,213339078656,134754598912,143814295552⟩ piece2_3bbb = true :=
  fork_pass (by decide +kernel) eq2_3bbba eq2_3bbbb leaf2_3bbba leaf2_3bbbb

@[expose] def plan2_3bb : Plan := .branch false plan2_3bba plan2_3bbb
theorem leaf2_3bb : check false plan2_3bb ⟨142740553728,213339078656,134754598912,143814295552⟩ piece2_3bb = true :=
  fork_pass (by decide +kernel) eq2_3bba eq2_3bbb leaf2_3bba leaf2_3bbb

@[expose] def plan2_3b : Plan := .branch true plan2_3ba plan2_3bb
theorem leaf2_3b : check false plan2_3b ⟨142740553728,213339078656,125694902272,143814295552⟩ piece2_3b = true :=
  fork_pass (by decide +kernel) eq2_3ba eq2_3bb leaf2_3ba leaf2_3bb

@[expose] def plan2_3 : Plan := .branch true plan2_3a plan2_3b
theorem leaf2_3 : check false plan2_3 ⟨142740553728,213339078656,107575508992,143814295552⟩ base2_3 = true :=
  fork_pass (by decide +kernel) eq2_3a eq2_3b leaf2_3a leaf2_3b

end FormalChemResearch.PerdewSunFx.D128.Replay
