module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cuts

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem exclude122 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 122) : False := by
  obtain ⟨_,b02,_,b04,b05,b12,b13,_,_,_,_,_,_,_,_⟩ := readMask X hm
  have l02 := weak X h 0 2 (by decide) (b02.symm.trans (by decide))
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l13 := weak X h 1 3 (by decide) (b13.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  let f : Fin 4 → Fin 6 := ![2,3,4,5]
  have inj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [f] at h ⊢
  have s := lj4_subcluster_lower (X ∘ f) (fun _ _ t => h.1 _ _ (inj.ne t))
  norm_num [ljEnergy,Pilot.pairs4] at s
  have g0 : -(5073420859/1000000000) ≤ ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) + (ljPair (sqDist X 2 5) + (ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 4 5)))))) := s
  have g1 := crossing X 0 4 1 3 l04.1 l13.1
  rw [sym X 1 4,sym X 3 4] at g1
  unfold Five.loss at g1
  have g2 := crossing X 0 5 1 3 l05.1 l13.1
  rw [sym X 1 5,sym X 3 5] at g2
  unfold Five.loss at g2
  linarith only [cost,g0,g1,g2,
    ljPair_ge_neg_one (sqDist X 0 1),l02.2,ljPair_ge_neg_one (sqDist X 0 3),l04.2,l05.2,l12.2,l13.2,ljPair_ge_neg_one (sqDist X 1 4),ljPair_ge_neg_one (sqDist X 1 5),ljPair_ge_neg_one (sqDist X 2 3),ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude632 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 632) : False := by
  obtain ⟨_,_,_,b04,b05,b12,b13,_,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l13 := weak X h 1 3 (by decide) (b13.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 4 1 2 l04.1 l12.1
  rw [sym X 1 4,sym X 2 4] at g0
  unfold Five.loss at g0
  have g1 := crossing X 0 4 1 3 l04.1 l13.1
  rw [sym X 1 4,sym X 3 4] at g1
  unfold Five.loss at g1
  have g2 := crossing X 0 4 2 3 l04.1 l23.1
  rw [sym X 2 4,sym X 3 4] at g2
  unfold Five.loss at g2
  have g3 := crossing X 0 5 1 2 l05.1 l12.1
  rw [sym X 1 5,sym X 2 5] at g3
  unfold Five.loss at g3
  have g4 := crossing X 0 5 1 3 l05.1 l13.1
  rw [sym X 1 5,sym X 3 5] at g4
  unfold Five.loss at g4
  have g5 := crossing X 0 5 2 3 l05.1 l23.1
  rw [sym X 2 5,sym X 3 5] at g5
  unfold Five.loss at g5
  have g6 := triangle X 1 2 3 4 5 l12.1 l13.1 l23.1
    (by linarith only [(lj6_global_minimizer_bounds X h 4 5 (by decide)).1])
  unfold Five.loss at g6
  linarith only [cost,g0,g1,g2,g3,g4,g5,g6,
    ljPair_ge_neg_one (sqDist X 0 1),ljPair_ge_neg_one (sqDist X 0 2),ljPair_ge_neg_one (sqDist X 0 3),l04.2,l05.2,l12.2,l13.2,ljPair_ge_neg_one (sqDist X 1 4),ljPair_ge_neg_one (sqDist X 1 5),l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude662 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 662) : False := by
  obtain ⟨_,b02,b03,_,b05,_,_,b14,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l02 := weak X h 0 2 (by decide) (b02.symm.trans (by decide))
  have l03 := weak X h 0 3 (by decide) (b03.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 5 1 4 l05.1 l14.1
  rw [sym X 1 5,sym X 4 5] at g0
  unfold Five.loss at g0
  have g1 := crossing X 1 4 2 3 l14.1 l23.1
  rw [sym X 2 4,sym X 3 4] at g1
  unfold Five.loss at g1
  linarith only [cost,g0,g1,
    ljPair_ge_neg_one (sqDist X 0 1),l02.2,l03.2,ljPair_ge_neg_one (sqDist X 0 4),l05.2,ljPair_ge_neg_one (sqDist X 1 2),ljPair_ge_neg_one (sqDist X 1 3),l14.2,ljPair_ge_neg_one (sqDist X 1 5),l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude920 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 920) : False := by
  obtain ⟨_,_,_,b04,b05,_,_,b14,b15,b23,_,_,_,_,_⟩ := readMask X hm
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l15 := weak X h 1 5 (by decide) (b15.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 4 2 3 l04.1 l23.1
  rw [sym X 2 4,sym X 3 4] at g0
  unfold Five.loss at g0
  have g1 := crossing X 1 5 2 3 l15.1 l23.1
  rw [sym X 2 5,sym X 3 5] at g1
  unfold Five.loss at g1
  linarith only [cost,g0,g1,
    ljPair_ge_neg_one (sqDist X 0 1),ljPair_ge_neg_one (sqDist X 0 2),ljPair_ge_neg_one (sqDist X 0 3),l04.2,l05.2,ljPair_ge_neg_one (sqDist X 1 2),ljPair_ge_neg_one (sqDist X 1 3),l14.2,l15.2,l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]


end
end MorseAnd2DLJ.Six
