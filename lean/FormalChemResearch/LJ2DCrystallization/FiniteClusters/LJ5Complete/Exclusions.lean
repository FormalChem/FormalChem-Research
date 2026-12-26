module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Separation
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Census

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
open Five

theorem Five.longEdge {q : ℝ} (h : (2237/2500:ℝ)^2 ≤ q) (w : -(1/10) ≤ ljPair q) :
    268/100 ≤ q := by
  by_contra! hn
  rcases le_total q 1 with l|l
  · have t := ljPair_strictAntiOn.antitoneOn
      (show (2237/2500:ℝ)^2 ∈ Set.Ioc 0 1 by norm_num) ⟨by linarith,l⟩ h
    linarith [show ljPair ((2237/2500)^2) < -(1/10) by norm_num [ljPair]]
  · have t := ljPair_strictMonoOn l (show (1:ℝ) ≤ 268/100 by norm_num) hn
    linarith [show ljPair (268/100) < -(1/10) by norm_num [ljPair]]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight {q : ℝ} (hq : 0 < q) (he : ljPair q ≤ -877/1000) :
    89/100 ≤ q ∧ q ≤ 104/100 + 2*(ljPair q + 1) := by
  constructor
  · by_contra! h
    have a := ljPair_strictAntiOn (show q ∈ Set.Ioc (0:ℝ) 1 from ⟨hq,by linarith⟩)
      (show (89/100:ℝ) ∈ Set.Ioc 0 1 by norm_num) h
    linarith [show (-877:ℝ)/1000 < ljPair (89/100) by norm_num [ljPair]]
  rcases le_total q 1 with h|h
  · linarith [ljPair_ge_neg_one q]
  have b : q ≤ 116/100 := by
    by_contra! e
    have t := ljPair_strictMonoOn (show (1:ℝ) ≤ 116/100 by norm_num) h e
    linarith [show (-877:ℝ)/1000 < ljPair (116/100) by norm_num [ljPair]]
  have l : 2*(q-1) ≤ 1-q⁻¹^3 := by
    have c : 2*q^3 ≤ q^2+q+1 := by
      nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg q),
        mul_le_mul_of_nonneg_right b hq.le]
    have d := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr h)
    field_simp
    linarith
  unfold ljPair
  linarith [sq_nonneg (q⁻¹^3 - 1 + 1/8)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_variance (X : Config 2 5) (a b c d e : Fin 5) :
    4*(sqDist X a b + sqDist X a c + sqDist X b c) + 9*sqDist X d e ≤
      6*(sqDist X a d + sqDist X a e + sqDist X b d + sqDist X b e +
        sqDist X c d + sqDist X c e) := by
  simp only [sqDist,Fin.sum_univ_two]
  linarith [sq_nonneg (2*(X a 0+X b 0+X c 0)-3*(X d 0+X e 0)),
    sq_nonneg (2*(X a 1+X b 1+X c 1)-3*(X d 1+X e 1))]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_readEdges : ∀ a b c d e f g h i j : Bool,
    (code a b c d e f g h i j = 19 → a = true ∧ b = true ∧ e = true) ∧
    (code a b c d e f g h i j = 28 → c = true ∧ d = true ∧ e = true) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem lj5_exclude_19 (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (hm : mask X = 19) : False := by
  unfold mask at hm
  obtain ⟨a,b,c⟩ := (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_readEdges (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 2 3) (edge X 2 4) (edge X 3 4)).1 hm
  simp only [edge,decide_eq_true_eq] at a b c
  have e := lj5_minimum_upper X h
  norm_num [ljEnergy,pairs5] at e
  have l01 := Five.longEdge (lj5_global_minimizer_bounds X h 0 1 (by decide)).1 (by linarith only [a])
  have l02 := Five.longEdge (lj5_global_minimizer_bounds X h 0 2 (by decide)).1 (by linarith only [b])
  have l12 := Five.longEdge (lj5_global_minimizer_bounds X h 1 2 (by decide)).1 (by linarith only [c])
  have p03 := ljPair_ge_neg_one (sqDist X 0 3)
  have p04 := ljPair_ge_neg_one (sqDist X 0 4)
  have p13 := ljPair_ge_neg_one (sqDist X 1 3)
  have p14 := ljPair_ge_neg_one (sqDist X 1 4)
  have p23 := ljPair_ge_neg_one (sqDist X 2 3)
  have p24 := ljPair_ge_neg_one (sqDist X 2 4)
  have p34 := ljPair_ge_neg_one (sqDist X 3 4)
  have t03 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 0 3 (by decide)) (by linarith only [a,b,c,e,p03,p04,p13,p14,p23,p24,p34])
  have t04 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 0 4 (by decide)) (by linarith only [a,b,c,e,p03,p04,p13,p14,p23,p24,p34])
  have t13 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 1 3 (by decide)) (by linarith only [a,b,c,e,p03,p04,p13,p14,p23,p24,p34])
  have t14 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 1 4 (by decide)) (by linarith only [a,b,c,e,p03,p04,p13,p14,p23,p24,p34])
  have t23 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 2 3 (by decide)) (by linarith only [a,b,c,e,p03,p04,p13,p14,p23,p24,p34])
  have t24 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 2 4 (by decide)) (by linarith only [a,b,c,e,p03,p04,p13,p14,p23,p24,p34])
  have t34 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 3 4 (by decide)) (by linarith only [a,b,c,e,p03,p04,p13,p14,p23,p24,p34])
  have v := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_variance X 0 1 2 3 4
  linarith only [v,e,a,b,c,l01,l02,l12,p34,t34.1,t03.2,t04.2,t13.2,t14.2,t23.2,t24.2]

set_option maxHeartbeats 1500000 in
theorem lj5_exclude_28 (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (hm : mask X = 28) : False := by
  unfold mask at hm
  obtain ⟨a,b,c⟩ := (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_readEdges (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 2 3) (edge X 2 4) (edge X 3 4)).2 hm
  simp only [edge,decide_eq_true_eq] at a b c
  have e := lj5_minimum_upper X h
  norm_num [ljEnergy,pairs5] at e
  have l03 := Five.longEdge (lj5_global_minimizer_bounds X h 0 3 (by decide)).1 (by linarith only [a])
  have l04 := Five.longEdge (lj5_global_minimizer_bounds X h 0 4 (by decide)).1 (by linarith only [b])
  have l12 := Five.longEdge (lj5_global_minimizer_bounds X h 1 2 (by decide)).1 (by linarith only [c])
  have p01 := ljPair_ge_neg_one (sqDist X 0 1)
  have p02 := ljPair_ge_neg_one (sqDist X 0 2)
  have p13 := ljPair_ge_neg_one (sqDist X 1 3)
  have p14 := ljPair_ge_neg_one (sqDist X 1 4)
  have p23 := ljPair_ge_neg_one (sqDist X 2 3)
  have p24 := ljPair_ge_neg_one (sqDist X 2 4)
  have p34 := ljPair_ge_neg_one (sqDist X 3 4)
  have t01 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 0 1 (by decide)) (by linarith only [a,b,c,e,p01,p02,p13,p14,p23,p24,p34])
  have t02 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 0 2 (by decide)) (by linarith only [a,b,c,e,p01,p02,p13,p14,p23,p24,p34])
  have t13 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 1 3 (by decide)) (by linarith only [a,b,c,e,p01,p02,p13,p14,p23,p24,p34])
  have t14 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 1 4 (by decide)) (by linarith only [a,b,c,e,p01,p02,p13,p14,p23,p24,p34])
  have t23 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 2 3 (by decide)) (by linarith only [a,b,c,e,p01,p02,p13,p14,p23,p24,p34])
  have t24 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 2 4 (by decide)) (by linarith only [a,b,c,e,p01,p02,p13,p14,p23,p24,p34])
  have t34 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_tight (h.1 3 4 (by decide)) (by linarith only [a,b,c,e,p01,p02,p13,p14,p23,p24,p34])
  have v := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Exclusions_variance X 0 3 4 1 2
  rw [Five.sym X 1 3,Five.sym X 2 3,Five.sym X 1 4,Five.sym X 2 4] at v
  linarith only [v,e,a,b,c,l03,l04,l12,p34,t34.1,t01.2,t02.2,t13.2,t14.2,t23.2,t24.2]

end
end MorseAnd2DLJ
