import Stage7CClosure.PhaseEnvelope
import Stage7CClosure.PhaseNodes

noncomputable section
namespace Stage7C.Phase.Envelope
open PerdewSunSchurPSD6
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem contact {u : ℝ} (hu : 0 ≤ u) (hh : 3/2*u ≤ 114/100) :
    s6EnvYukawaContact certificate u ≤ 500000000 := by
  rw [s6EnvYukawaContact,Finset.sum_comm]
  refine (sum_le (x := 30000000) fun i => ?_).trans ?_
  · simp only [← Finset.sum_div,← Finset.sum_mul]
    have hi : (certificate.y i)^2 ≤ 500^2 :=
      pow_le_pow_left₀ (certificate.y_pos i).le (y_max i) 2
    have h₂ := pow_le_pow_left₀ (show 0 ≤ 3/2*u by positivity) hh 2
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul (mul_le_mul (weightY (some i) none) hi (by positivity)
      (by norm_num)) (add_le_add (le_refl 1) h₂) (by positivity) (by norm_num)).trans ?_
    linarith only [Real.pi_gt_three]
  · change ((14:ℕ):ℝ)*_ ≤ _
    norm_num

theorem linear {u : ℝ} (hu : 0 ≤ u) (hh : 3/2*u ≤ 114/100) :
    s6EnvYukawaLinear certificate u ≤ 2000000000000 := by
  rw [s6EnvYukawaLinear,Finset.sum_comm]
  refine (sum_le (x := 14*6000000000) fun i => ?_).trans ?_
  · rw [Finset.sum_comm]
    apply (sum_le (x := 6000000000) _).trans
    · change ((14:ℕ):ℝ)*_ ≤ _
      norm_num
    intro j
    simp only [← Finset.sum_div,← Finset.sum_mul]
    have hi : certificate.y i ≤ 500 := y_max i
    have hj : certificate.y j ≤ 500 := y_max j
    have h0 := (certificate.y_pos i).le
    have h1 := (certificate.y_pos j).le
    have h₂ := pow_le_pow_left₀ (show 0 ≤ certificate.y j * (3/2*u) by positivity)
      (mul_le_mul hj hh (by positivity) (by norm_num)) 2
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul (mul_le_mul (weightY (some i) (some j)) hi h0 (by norm_num))
      h₂ (by positivity) (by norm_num)).trans ?_
    linarith only [Real.pi_gt_three]
  · change ((14:ℕ):ℝ)*_ ≤ _
    norm_num

def r : ℝ := 1/500

theorem large_radius {b : S6Band} {z : S6Box} (hb : b ∈ spec.bands) (hz : z ∈ b.boxes) :
    PhysEnvelope (complexScaledSmoothResidual certificate spec.alpha)
      z.ta z.tb z.uc z.ud (s6DctRt z.ta) (s6DctRu false r z.uc)
      (s6PanelM certificate spec.alpha z.tb z.ud z.uc r false) := by
  obtain ⟨ht,ht',ht1,hu,hu'⟩ := corners hb hz
  refine complexScaledSmoothResidual_holomorphic_envelope certificate false
    (by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le) ht ht' ht1 hu hu'
      (by norm_num [r]) ?_ ?_
  · intro i
    change 2 * rateE i * (1/500)^2 ≤ 1
    linarith only [(rateE_range i).2]
  · intro i
    change rateY i * (1/500) ≤ 1
    linarith only [y_max i]

theorem panel {u d : ℝ} (hu : 0 ≤ u) (hh : 3/2*u ≤ 114/100)
    (hd : 0 ≤ d)
    (he : s6EnvHermiteLinear certificate u ≤ 681000000000000) :
    s6PanelM certificate spec.alpha u d 0 r false ≤
      4000000000 + 5350000000000000*(d+1/500) := by
  have ht : 0 ≤ 3/2*u := by positivity
  have hp : 0 ≤ (spec.alpha:ℝ) := by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le
  have ha : (spec.alpha:ℝ) ≤ 1 := by
    change (damping:ℝ) ≤ 1
    norm_num [damping]
  have h₂ := pow_le_pow_left₀ ht hh 2
  have h₃ := pow_le_pow_left₀ ht hh 3
  have hc := contact hu hh
  have hc0 := s6EnvYukawaContact_nonneg certificate hu
  have hw := add_le_add (add_le_add (hermite_contact hu hh) he) (linear hu hh)
  have hw0 := add_nonneg (add_nonneg (s6EnvHermiteContact_nonneg certificate hu)
    (s6EnvHermiteLinear_nonneg certificate hu)) (s6EnvYukawaLinear_nonneg certificate hu)
  have hq := mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 6)
  have hb := add_le_add h₃ (mul_le_mul hq hc hc0 (by norm_num))
  have hl := add_le_add (mul_le_mul (mul_le_mul h₃ ha hp (by norm_num))
    (add_le_add (le_refl 1) hh) (by positivity) (by norm_num))
    (mul_le_mul hq hw hw0 (by norm_num))
  have h₄ : _ ≤ (4000000000:ℝ) := hb.trans (by norm_num)
  have h₅ : _ ≤ (5350000000000000:ℝ) := hl.trans (by norm_num)
  simp only [s6PanelM,s6EnvM,s6EnvOfSpec,s6DctRu,Bool.false_eq_true,ite_false,r,zero_div,
    max_eq_left (by norm_num : (0:ℝ) ≤ 1/500)]
  exact add_le_add h₄ (mul_le_mul_of_nonneg_right h₅ (by positivity))

end Stage7C.Phase.Envelope
