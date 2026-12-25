module

public import FormalChemResearch.PerdewSunFx.ExactEntry

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Real Set
noncomputable section
set_option maxHeartbeats 2200000

theorem harmonic_inverse (k : ℕ) {u : ℝ} (hu : 0 < u) :
    harmonic (k+1) u⁻¹ = (-1)^k * harmonic (k+1) u := by
  unfold harmonic
  rw [arctan_inv_of_pos hu,show (↑(k+1:ℕ):ℝ)*(2*(π/2-arctan u)) =
    ↑(k+1:ℕ)*π-↑(k+1:ℕ)*(2*arctan u) by ring,sin_nat_mul_pi_sub,pow_succ]
  ring

@[expose] def matrix (j k : ℕ) := (rounded j k:ℝ)/2^56

@[expose] def radialError : ℝ := 2101268/2^79 + 61*2^18/2^94 + 3/2^58
@[expose] def frequencyError : ℝ := 7836/2^79 + 61*2^18/2^94 + 3/2^58

private theorem sum_error {n : ℕ} {f g : ℕ → ℝ} {e : ℝ}
    (hs : ∀ i < n, |f i - g i| ≤ e) :
    |(∑ i ∈ range n, f i) - ∑ i ∈ range n, g i| ≤ n * e := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    (sum_le_sum (s := range n) fun i hi => hs i (mem_range.mp hi))

private theorem product_error {a b A B e f : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h₁ : |a-A| ≤ e) (h₂ : |b-B| ≤ f) :
    |a*b-A*B| ≤ e+f+e*f := by
  have h : |A| ≤ 1+e := by
    have := abs_sub_abs_le_abs_sub A a
    rw [abs_sub_comm A a] at this
    linarith
  rw [show a*b-A*B = (a-A)*b+A*(b-B) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb).trans h₁)
    (mul_le_mul h h₂ (abs_nonneg _) ((abs_nonneg _).trans h))).trans_eq (by ring)

/-- Error after both real axis interpolations, one rounded matrix product
and one final dot product. -/
theorem contraction_bound {r w g : ℝ} (hr : r ∈ Set.Ico 0 1)
    (bounded : ∀ j < 130, ∀ k < 258, |matrix j k| ≤ 10)
    (A B V : ℕ → ℝ)
    (ha : ∀ (j : ℕ), j < 130 → |cos (2*j*arccos r) - A j| ≤ radialError)
    (hb : ∀ k < 258, |harmonic (k+1) w - B k| ≤ frequencyError)
    (hv : ∀ j < 130, |(∑ k ∈ range 258, matrix j k * B k) - V j| ≤ 1/2^48)
    (hg : |(∑ j ∈ range 130, A j*V j) - g| ≤ 1/2^44) :
    seriesValue r w ≤ g + 220/2^44 := by
  let U := fun j : ℕ => cos (2*j*arccos r)
  let W := fun j => ∑ k ∈ range 258, matrix j k * B k
  let L := fun j => ∑ k ∈ range 258, matrix j k * U j * harmonic (k+1) w
  let ε := radialError + frequencyError + radialError*frequencyError
  have h₁ (j : ℕ) (hj : j < 130) : |L j - A j * W j| ≤ 258 * (10*ε) := by
    unfold L W
    rw [mul_sum]
    have h (k : ℕ) (hk : k < 258) :
        |matrix j k * U j * harmonic (k+1) w - A j * (matrix j k * B k)| ≤ 10*ε := by
      rw [show matrix j k * U j * harmonic (k+1) w - A j * (matrix j k * B k) =
        matrix j k * (U j * harmonic (k+1) w - A j * B k) by ring,abs_mul]
      exact mul_le_mul (bounded j hj k hk)
        (product_error (abs_cos_le_one _) (harmonic_bound _ _) (ha j hj) (hb k hk))
        (abs_nonneg _) (by norm_num)
    simpa only [Nat.cast_ofNat] using sum_error h
  have h₂ (j : ℕ) (hj : j < 130) :
      |A j*W j - A j*V j| ≤ (1+radialError)*(1/2^48) := by
    rw [← mul_sub,abs_mul]
    have hj' : |A j| ≤ 1+radialError := by
      have hh := abs_sub_abs_le_abs_sub (A j) (U j)
      rw [abs_sub_comm] at hh
      have hb' : |U j| ≤ 1 := abs_cos_le_one _
      have ha' : |U j - A j| ≤ radialError := ha j hj
      linarith
    exact mul_le_mul hj' (hv j hj) (abs_nonneg _) ((abs_nonneg _).trans hj')
  have h₃ : seriesValue r w ≤ (∑ j ∈ range 130, L j) + 33540/2^56 := by
    have hh := rounded_bound hr w
    unfold transform at hh
    simp only [sum_mul] at hh
    rw [sum_comm] at hh
    exact hh
  have u := (abs_le.mp (sum_error h₁)).2
  have v := (abs_le.mp (sum_error h₂)).2
  have t := (abs_le.mp hg).2
  norm_num [ε,radialError,frequencyError] at u v
  linarith only [u,v,t,h₃]

end
end FormalChemResearch.PerdewSunFx.D128
