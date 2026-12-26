module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Bits
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Localization
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Diameter

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


theorem weak (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (i j : Fin 6) (ne : i ≠ j) (he : edge X i j = true) :
    268/100 ≤ sqDist X i j ∧ -1/10 ≤ ljPair (sqDist X i j) := by
  simp only [edge,decide_eq_true_eq] at he
  exact ⟨Five.longEdge (lj6_global_minimizer_bounds X h i j ne).1 (by linarith),he⟩

def defect (X : Config 2 6) (i j k : Fin 6) :=
  (X i 0+X k 0-X j 0-X 5 0)^2+(X i 1+X k 1-X j 1-X 5 1)^2

theorem reflect (X : Config 2 6) (i j k : Fin 6)
    (sq : Five.band (sqDist X j 5)) (sa : Five.band (sqDist X i 5))
    (sb : Five.band (sqDist X i j)) (sc : Five.band (sqDist X k 5))
    (sd : Five.band (sqDist X j k)) (l : 268/100 ≤ sqDist X i k) :
    defect X i j k ≤ 8/5*((sqDist X i 5-1)^2+(sqDist X i j-1)^2+
      (sqDist X k 5-1)^2+(sqDist X j k-1)^2) :=
  Five.reflect_bound ![X i,X j,X k,X 5,X 5] 0 1 2 sq sa sb sc sd l

def region (X : Config 2 6) : Prop :=
  let s := Set.Icc (936/1000:ℝ) (1064/1000);
  268/100 ≤ (sqDist X 0 1) ∧
  268/100 ≤ (sqDist X 0 3) ∧
  268/100 ≤ (sqDist X 0 4) ∧
  268/100 ≤ (sqDist X 1 2) ∧
  268/100 ≤ (sqDist X 1 4) ∧
  268/100 ≤ (sqDist X 2 3) ∧
  (sqDist X 0 2) ∈ s ∧
  (sqDist X 0 5) ∈ s ∧
  (sqDist X 1 3) ∈ s ∧
  (sqDist X 1 5) ∈ s ∧
  (sqDist X 2 4) ∈ s ∧
  (sqDist X 2 5) ∈ s ∧
  (sqDist X 3 4) ∈ s ∧
  (sqDist X 3 5) ∈ s ∧
  (sqDist X 4 5) ∈ s


theorem candidate_region (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 685) : region X ∧ distanceError X fan ≤ 2*(21/100:ℝ)^2 := by
  obtain ⟨b01,_,b03,b04,_,b12,_,b14,_,b23,_,_,_,_,_⟩ := readMask X hm
  have l01 := weak X h 0 1 (by decide) (b01.symm.trans (by decide))
  have l03 := weak X h 0 3 (by decide) (b03.symm.trans (by decide))
  have l04 := weak X h 0 4 (by decide) (b04.symm.trans (by decide))
  have l12 := weak X h 1 2 (by decide) (b12.symm.trans (by decide))
  have l14 := weak X h 1 4 (by decide) (b14.symm.trans (by decide))
  have l23 := weak X h 2 3 (by decide) (b23.symm.trans (by decide))
  have cost := lj6_minimum_upper X h
  norm_num [ljEnergy,pairs6,U6] at cost
  have p02 := ljPair_ge_neg_one (sqDist X 0 2)
  have p05 := ljPair_ge_neg_one (sqDist X 0 5)
  have p13 := ljPair_ge_neg_one (sqDist X 1 3)
  have p15 := ljPair_ge_neg_one (sqDist X 1 5)
  have p24 := ljPair_ge_neg_one (sqDist X 2 4)
  have p25 := ljPair_ge_neg_one (sqDist X 2 5)
  have p34 := ljPair_ge_neg_one (sqDist X 3 4)
  have p35 := ljPair_ge_neg_one (sqDist X 3 5)
  have p45 := ljPair_ge_neg_one (sqDist X 4 5)
  have n02 := narrow (h.1 0 2 (by decide))
    (by linarith only [cost,l01.2,l03.2,l04.2,l12.2,l14.2,l23.2,p02,p05,p13,p15,p24,p25,p34,p35,p45])
  have n05 := narrow (h.1 0 5 (by decide))
    (by linarith only [cost,l01.2,l03.2,l04.2,l12.2,l14.2,l23.2,p02,p05,p13,p15,p24,p25,p34,p35,p45])
  have n13 := narrow (h.1 1 3 (by decide))
    (by linarith only [cost,l01.2,l03.2,l04.2,l12.2,l14.2,l23.2,p02,p05,p13,p15,p24,p25,p34,p35,p45])
  have n15 := narrow (h.1 1 5 (by decide))
    (by linarith only [cost,l01.2,l03.2,l04.2,l12.2,l14.2,l23.2,p02,p05,p13,p15,p24,p25,p34,p35,p45])
  have n24 := narrow (h.1 2 4 (by decide))
    (by linarith only [cost,l01.2,l03.2,l04.2,l12.2,l14.2,l23.2,p02,p05,p13,p15,p24,p25,p34,p35,p45])
  have n25 := narrow (h.1 2 5 (by decide))
    (by linarith only [cost,l01.2,l03.2,l04.2,l12.2,l14.2,l23.2,p02,p05,p13,p15,p24,p25,p34,p35,p45])
  have n34 := narrow (h.1 3 4 (by decide))
    (by linarith only [cost,l01.2,l03.2,l04.2,l12.2,l14.2,l23.2,p02,p05,p13,p15,p24,p25,p34,p35,p45])
  have n35 := narrow (h.1 3 5 (by decide))
    (by linarith only [cost,l01.2,l03.2,l04.2,l12.2,l14.2,l23.2,p02,p05,p13,p15,p24,p25,p34,p35,p45])
  have n45 := narrow (h.1 4 5 (by decide))
    (by linarith only [cost,l01.2,l03.2,l04.2,l12.2,l14.2,l23.2,p02,p05,p13,p15,p24,p25,p34,p35,p45])
  have u := reflect X 0 2 4 n25.1 n05.1 n02.1 n45.1 n24.1 l04.1
  have m := reflect X 2 4 3 n45.1 n25.1 n24.1 n35.1
    (by rw [sym X 3 4]; exact n34.1) l23.1
  rw [sym X 3 4] at m
  have n := reflect X 1 3 4 n35.1 n15.1 n13.1 n45.1 n34.1 l14.1
  obtain ⟨q,t⟩ := localize
    (sqDist X 0 2) (sqDist X 0 5) (sqDist X 1 3) (sqDist X 1 5) (sqDist X 2 4) (sqDist X 2 5) (sqDist X 3 4) (sqDist X 3 5) (sqDist X 4 5) (sqDist X 0 1) (sqDist X 0 3) (sqDist X 0 4) (sqDist X 1 2) (sqDist X 1 4) (sqDist X 2 3)
    (defect X 0 2 4) (defect X 2 4 3) (defect X 1 3 4)
    (by unfold U6; linarith only [cost])
    ⟨h.1 0 2 (by decide),n02.2⟩
    ⟨h.1 0 5 (by decide),n05.2⟩
    ⟨h.1 1 3 (by decide),n13.2⟩
    ⟨h.1 1 5 (by decide),n15.2⟩
    ⟨h.1 2 4 (by decide),n24.2⟩
    ⟨h.1 2 5 (by decide),n25.2⟩
    ⟨h.1 3 4 (by decide),n34.2⟩
    ⟨h.1 3 5 (by decide),n35.2⟩
    ⟨h.1 4 5 (by decide),n45.2⟩
    l01.1 l03.1 l04.1 l12.1 l14.1 l23.1
    ⟨by unfold defect; positivity,by linarith only [u]⟩
    ⟨by unfold defect; positivity,by linarith only [m]⟩
    ⟨by unfold defect; positivity,by linarith only [n]⟩
    (by
      simp only [sqDist,defect,Fin.sum_univ_two]
      constructor
      · linarith only [sq_nonneg ((X 0 0+X 4 0-X 2 0-X 5 0)+(X 2 0+X 3 0-X 4 0-X 5 0)+(X 1 0+X 4 0-X 3 0-X 5 0)),sq_nonneg ((X 0 1+X 4 1-X 2 1-X 5 1)+(X 2 1+X 3 1-X 4 1-X 5 1)+(X 1 1+X 4 1-X 3 1-X 5 1))]
      · linarith only [sq_nonneg ((X 0 0+X 4 0-X 2 0-X 5 0)-(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 0 1+X 4 1-X 2 1-X 5 1)-(X 2 1+X 3 1-X 4 1-X 5 1)),sq_nonneg ((X 2 0+X 3 0-X 4 0-X 5 0)-(X 1 0+X 4 0-X 3 0-X 5 0)),sq_nonneg ((X 2 1+X 3 1-X 4 1-X 5 1)-(X 1 1+X 4 1-X 3 1-X 5 1)),sq_nonneg ((X 0 0+X 4 0-X 2 0-X 5 0)-(X 1 0+X 4 0-X 3 0-X 5 0)),sq_nonneg ((X 0 1+X 4 1-X 2 1-X 5 1)-(X 1 1+X 4 1-X 3 1-X 5 1))])
    (by
      simp only [sqDist,defect,Fin.sum_univ_two]
      constructor
      · linarith only [sq_nonneg ((X 0 0+X 4 0-X 2 0-X 5 0)+(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 0 1+X 4 1-X 2 1-X 5 1)+(X 2 1+X 3 1-X 4 1-X 5 1))]
      · linarith only [sq_nonneg ((X 0 0+X 4 0-X 2 0-X 5 0)-(X 2 0+X 3 0-X 4 0-X 5 0)),sq_nonneg ((X 0 1+X 4 1-X 2 1-X 5 1)-(X 2 1+X 3 1-X 4 1-X 5 1))])
    (by simp only [sqDist,defect,Fin.sum_univ_two]; ring)
    (by
      simp only [sqDist,defect,Fin.sum_univ_two]
      constructor
      · linarith only [sq_nonneg ((X 2 0+X 3 0-X 4 0-X 5 0)+(X 1 0+X 4 0-X 3 0-X 5 0)),sq_nonneg ((X 2 1+X 3 1-X 4 1-X 5 1)+(X 1 1+X 4 1-X 3 1-X 5 1))]
      · linarith only [sq_nonneg ((X 2 0+X 3 0-X 4 0-X 5 0)-(X 1 0+X 4 0-X 3 0-X 5 0)),sq_nonneg ((X 2 1+X 3 1-X 4 1-X 5 1)-(X 1 1+X 4 1-X 3 1-X 5 1))])
    (by simp only [sqDist,defect,Fin.sum_univ_two]; ring)
    (by simp only [sqDist,defect,Fin.sum_univ_two]; ring)
  have bound (x : ℝ) (p : (x-1)^2 ≤ 4/1000) :
      x ∈ Set.Icc (936/1000:ℝ) (1064/1000) := by constructor <;> nlinarith only [p]
  refine ⟨⟨l01.1,l03.1,l04.1,l12.1,l14.1,l23.1,bound _ ?_, bound _ ?_, bound _ ?_, bound _ ?_, bound _ ?_, bound _ ?_, bound _ ?_, bound _ ?_, bound _ ?_⟩,?_⟩
  all_goals first
    | (unfold deviation at q; linarith only [q,sq_nonneg ((sqDist X 0 2)-1),sq_nonneg ((sqDist X 0 5)-1),sq_nonneg ((sqDist X 1 3)-1),sq_nonneg ((sqDist X 1 5)-1),sq_nonneg ((sqDist X 2 4)-1),sq_nonneg ((sqDist X 2 5)-1),sq_nonneg ((sqDist X 3 4)-1),sq_nonneg ((sqDist X 3 5)-1),sq_nonneg ((sqDist X 4 5)-1)])
    | (norm_num [distanceError,pairs6]; linarith only [t])

end
end MorseAnd2DLJ.Six
