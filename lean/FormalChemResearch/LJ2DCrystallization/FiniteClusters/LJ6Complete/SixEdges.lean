module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cuts

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem exclude615 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 615) : False := by
  obtain ⟨b01,b02,b03,_,_,b12,b13,_,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l01 := weak X h 0 1 (by decide) (b01.symm.trans (by decide))
  have l02 := weak X h 0 2 (by decide) (b02.symm.trans (by decide))
  have l03 := weak X h 0 3 (by decide) (b03.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l13 := weak X h 1 3 (by decide) (b13.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := triangle X 0 1 2 4 5 l01.1 l02.1 l12.1
    (by linarith only [(lj6_global_minimizer_bounds X h 4 5 (by decide)).1])
  unfold Five.loss at g0
  linarith only [cost,g0,
    l01.2,l02.2,l03.2,ljPair_ge_neg_one (sqDist X 0 4),ljPair_ge_neg_one (sqDist X 0 5),l12.2,l13.2,ljPair_ge_neg_one (sqDist X 1 4),ljPair_ge_neg_one (sqDist X 1 5),l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude619 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 619) : False := by
  obtain ⟨b01,b02,_,b04,_,b12,b13,_,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l01 := weak X h 0 1 (by decide) (b01.symm.trans (by decide))
  have l02 := weak X h 0 2 (by decide) (b02.symm.trans (by decide))
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l13 := weak X h 1 3 (by decide) (b13.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := triangle X 1 2 3 4 5 l12.1 l13.1 l23.1
    (by linarith only [(lj6_global_minimizer_bounds X h 4 5 (by decide)).1])
  unfold Five.loss at g0
  linarith only [cost,g0,
    l01.2,l02.2,ljPair_ge_neg_one (sqDist X 0 3),l04.2,ljPair_ge_neg_one (sqDist X 0 5),l12.2,l13.2,ljPair_ge_neg_one (sqDist X 1 4),ljPair_ge_neg_one (sqDist X 1 5),l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude633 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 633) : False := by
  obtain ⟨b01,_,_,b04,b05,b12,b13,_,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l01 := weak X h 0 1 (by decide) (b01.symm.trans (by decide))
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l13 := weak X h 1 3 (by decide) (b13.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 4 2 3 l04.1 l23.1
  rw [sym X 2 4,sym X 3 4] at g0
  unfold Five.loss at g0
  linarith only [cost,g0,
    l01.2,ljPair_ge_neg_one (sqDist X 0 2),ljPair_ge_neg_one (sqDist X 0 3),l04.2,l05.2,l12.2,l13.2,ljPair_ge_neg_one (sqDist X 1 4),ljPair_ge_neg_one (sqDist X 1 5),l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude700 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 700) : False := by
  obtain ⟨_,_,b03,b04,b05,b12,_,b14,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l03 := weak X h 0 3 (by decide) (b03.symm.trans (by decide))
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 5 1 2 l05.1 l12.1
  rw [sym X 1 5,sym X 2 5] at g0
  unfold Five.loss at g0
  linarith only [cost,g0,
    ljPair_ge_neg_one (sqDist X 0 1),ljPair_ge_neg_one (sqDist X 0 2),l03.2,l04.2,l05.2,l12.2,ljPair_ge_neg_one (sqDist X 1 3),l14.2,ljPair_ge_neg_one (sqDist X 1 5),l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude760 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 760) : False := by
  obtain ⟨_,_,_,b04,b05,b12,b13,b14,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l13 := weak X h 1 3 (by decide) (b13.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 4 2 3 l04.1 l23.1
  rw [sym X 2 4,sym X 3 4] at g0
  unfold Five.loss at g0
  linarith only [cost,g0,
    ljPair_ge_neg_one (sqDist X 0 1),ljPair_ge_neg_one (sqDist X 0 2),ljPair_ge_neg_one (sqDist X 0 3),l04.2,l05.2,l12.2,l13.2,l14.2,ljPair_ge_neg_one (sqDist X 1 5),l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude694 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 694) : False := by
  obtain ⟨_,b02,b03,_,b05,b12,_,b14,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l02 := weak X h 0 2 (by decide) (b02.symm.trans (by decide))
  have l03 := weak X h 0 3 (by decide) (b03.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 3 1 4 l03.1 l14.1
  rw [sym X 1 3] at g0
  unfold Five.loss at g0
  linarith only [cost,g0,
    ljPair_ge_neg_one (sqDist X 0 1),l02.2,l03.2,ljPair_ge_neg_one (sqDist X 0 4),l05.2,l12.2,ljPair_ge_neg_one (sqDist X 1 3),l14.2,ljPair_ge_neg_one (sqDist X 1 5),l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude1880 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 1880) : False := by
  obtain ⟨_,_,_,b04,b05,_,b13,_,b15,b23,b24,_,_,_,_⟩ := readMask X hm
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l13 := weak X h 1 3 (by decide) (b13.symm.trans (by decide))
  have l15 := weak X h 1 5 (by decide) (b15.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have l24 := weak X h 2 4 (by decide) (b24.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 4 1 3 l04.1 l13.1
  rw [sym X 1 4,sym X 3 4] at g0
  unfold Five.loss at g0
  linarith only [cost,g0,
    ljPair_ge_neg_one (sqDist X 0 1),ljPair_ge_neg_one (sqDist X 0 2),ljPair_ge_neg_one (sqDist X 0 3),l04.2,l05.2,ljPair_ge_neg_one (sqDist X 1 2),l13.2,ljPair_ge_neg_one (sqDist X 1 4),l15.2,l23.2,l24.2,ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude922 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 922) : False := by
  obtain ⟨_,b02,_,b04,b05,_,_,b14,b15,b23,_,_,_,_,_⟩ := readMask X hm
  have l02 := weak X h 0 2 (by decide) (b02.symm.trans (by decide))
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l15 := weak X h 1 5 (by decide) (b15.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 1 4 2 3 l14.1 l23.1
  rw [sym X 2 4,sym X 3 4] at g0
  unfold Five.loss at g0
  linarith only [cost,g0,
    ljPair_ge_neg_one (sqDist X 0 1),l02.2,ljPair_ge_neg_one (sqDist X 0 3),l04.2,l05.2,ljPair_ge_neg_one (sqDist X 1 2),ljPair_ge_neg_one (sqDist X 1 3),l14.2,l15.2,l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude921 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 921) : False := by
  obtain ⟨b01,_,_,b04,b05,_,_,b14,b15,b23,_,_,_,_,_⟩ := readMask X hm
  have l01 := weak X h 0 1 (by decide) (b01.symm.trans (by decide))
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l15 := weak X h 1 5 (by decide) (b15.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 1 2 3 l01.1 l23.1
  unfold Five.loss at g0
  linarith only [cost,g0,
    l01.2,ljPair_ge_neg_one (sqDist X 0 2),ljPair_ge_neg_one (sqDist X 0 3),l04.2,l05.2,ljPair_ge_neg_one (sqDist X 1 2),ljPair_ge_neg_one (sqDist X 1 3),l14.2,l15.2,l23.2,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]

theorem exclude5905 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 5905) : False := by
  obtain ⟨b01,_,_,_,b05,_,_,_,b15,b23,b24,_,b34,_,_⟩ := readMask X hm
  have l01 := weak X h 0 1 (by decide) (b01.symm.trans (by decide))
  have l05 := weak X h 0 5 (by decide) (b05.symm.trans (by decide))
  have l15 := weak X h 1 5 (by decide) (b15.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have l24 := weak X h 2 4 (by decide) (b24.symm.trans (by decide))
  have l34 := weak X h 3 4 (by decide) (b34.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have g0 := crossing X 0 1 2 3 l01.1 l23.1
  unfold Five.loss at g0
  linarith only [cost,g0,
    l01.2,ljPair_ge_neg_one (sqDist X 0 2),ljPair_ge_neg_one (sqDist X 0 3),ljPair_ge_neg_one (sqDist X 0 4),l05.2,ljPair_ge_neg_one (sqDist X 1 2),ljPair_ge_neg_one (sqDist X 1 3),ljPair_ge_neg_one (sqDist X 1 4),l15.2,l23.2,l24.2,ljPair_ge_neg_one (sqDist X 2 5),l34.2,ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 4 5)]


end
end MorseAnd2DLJ.Six
