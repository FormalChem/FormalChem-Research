import Stage7CClosure.RefinedGaussian

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def absE (t u : ℝ) (i j : Option EI) := |hermiteEntry6 certificate.p 1 t u i j|
def absY (t u : ℝ) (i j : Option (Fin 14)) := |yukawaEntry6 certificate.y 1 t u i j|

theorem entry_nonneg (t u : ℝ) (i j : Option EI) : 0 ≤ E i j * absE t u i j :=
  mul_nonneg (e_up _ _).1 (abs_nonneg _)

theorem gaussian_up {g l r a b c : ℕ} {t u : ℝ} (hG : amplitudesOK l r g = true)
    (hl : 0 < val l) (hlt : val l < t) (htr : t ≤ val r) (ha : 0 < val a)
    (ht : val a < t) (ht' : t ≤ val b) (hu : val c ≤ u) :
    Up (∑ d, ∑ i, ∑ j, cBlockAbsWeight (certificate.E d) i j * absE t u i j)
      (gaussianCost g a b c) := by
  rw [weighted_split (fun d => cBlockAbsWeight (certificate.E d)) (absE t u)
    (by change |(0:ℝ)| = 0; rw [abs_zero])]
  change Up ((∑ i : EI, E (some i) none * absE t u (some i) none) +
    (∑ j : EI, E none (some j) * absE t u none (some j)) +
    ∑ i : EI, ∑ j : EI, E (some i) (some j) * absE t u (some i) (some j)) _
  simp only [Fintype.sum_prod_type]
  have hp := ha.trans ht
  unfold gaussianCost
  refine Up.add (Up.add (Up.sum fun i => ?_) (Up.sum fun j => ?_)) (Up.sum fun i => ?_)
  · refine ((contact_up i).mul (gauss_up (pref_up i) (p_lo i) hu)).restrict
      (Finset.sum_nonneg fun _ _ => entry_nonneg _ _ _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (e_up _ _).1
    change |hermiteSingle6 (rateE i * 1^2) k.val u| ≤ _
    rw [one_pow,mul_one]
    exact single_le (certificate.p_pos i) u (by omega)
  · have hy : 0 < rateE j := certificate.p_pos j
    have hb : Up (s6Pi32 (rateE j * t^2)) (mul (prefactor j) (cube b)) := by
      rw [s6Pi32_mul_sq hy hp, mul_comm]
      exact (pref_up j).mul (Up.three (show Up t b from ⟨hp.le,ht'⟩))
    have hl := (p_lo j).mul (Lo.two (show Lo t a from ht.le))
    refine ((contact_up j).mul (gauss_up hb hl hu)).restrict
      (Finset.sum_nonneg fun _ _ => entry_nonneg _ _ _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [e_symm none, mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_le (mul_pos hy (pow_pos hp 2)) u (by omega))
      (e_up _ _).1
  · rw [Finset.sum_comm]
    apply Up.sum
    intro j
    have hx : 0 < rateE i := certificate.p_pos i
    have hy : 0 < rateE j * t^2 := mul_pos (certificate.p_pos j) (pow_pos hp 2)
    refine (((interaction_up i j hl hlt htr).weaken
      (of_decide_eq_true (each_lt (each_lt hG i.isLt) j.isLt))).mul (composite_up i j ha ht ht' hu)).restrict
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => entry_nonneg _ _ _ _) ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    change E _ _ * |hermitePair6 (rateE i * 1^2) (rateE j*t^2) k.val l.val u| ≤ _
    rw [one_pow, mul_one, hermitePair6, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (rateE j*t^2 / (rateE i + rateE j*t^2))^k.val *
        (rateE i / (rateE i + rateE j*t^2))^l.val)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (single_le (by positivity : 0 < rateE i * (rateE j*t^2) / (rateE i + rateE j*t^2))
        u (by omega : k.val+l.val ≤ 12)) (by positivity)) (e_up _ _).1).trans_eq ?_
    ring

end Stage7C.Dyad
