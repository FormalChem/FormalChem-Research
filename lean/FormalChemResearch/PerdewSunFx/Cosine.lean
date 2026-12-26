module

public import FormalChemResearch.PerdewSunFx.AngularSeries

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Real
noncomputable section
set_option maxHeartbeats 1000000

@[expose] def bin (n i : ℕ) := ((i:ℤ)-n).natAbs

theorem bin_le {i n : ℕ} (hi : i ∈ range (2*n+1)) : bin n i ≤ n := by
  simp only [bin]
  have := mem_range.mp hi
  omega

private theorem phase (n i : ℕ) (φ : ℝ) (hi : i ∈ range (2*n+1)) :
    ((Complex.exp (φ*Complex.I))^i * (Complex.exp (-(φ*Complex.I)))^(2*n-i)).re =
      cos (2*bin n i*φ) := by
  have h : i ≤ 2*n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  have e : (i:ℂ)*(φ*Complex.I) + ↑(2*n-i:ℕ)*(-(φ*Complex.I)) =
      ((2*((i:ℝ)-n)*φ : ℝ):ℂ)*Complex.I := by
    rw [Nat.cast_sub h]
    push_cast
    ring
  rw [e,Complex.exp_ofReal_mul_I_re,bin,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast]
  rcases le_total (0:ℝ) (i-n) with hp|hp
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hp,mul_neg,neg_mul,cos_neg]

theorem cosine_power (n : ℕ) (φ : ℝ) :
    cos φ ^ (2*n) = ∑ i ∈ range (2*n+1),
      ((2*n).choose i:ℝ) / 2^(2*n) * cos (2*bin n i*φ) := by
  let z := φ*Complex.I
  have e : (↑(cos φ):ℂ) = (Complex.exp z + Complex.exp (-z))/2 := by
    rw [Complex.ofReal_cos]
    unfold z Complex.cos
    rw [neg_mul]
  have ep : (↑(cos φ^(2*n)):ℂ) =
      ∑ i ∈ range (2*n+1), (↑(((2*n).choose i:ℝ)/2^(2*n)):ℂ) *
        (Complex.exp z ^ i * Complex.exp (-z) ^ (2*n-i)) := by
    rw [Complex.ofReal_pow,e,div_pow,add_pow,sum_div]
    exact sum_congr rfl fun i _ => by push_cast; ring
  have er := congrArg Complex.re ep
  rw [Complex.ofReal_re,Complex.re_sum] at er
  refine er.trans (sum_congr rfl fun i hi => ?_)
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,phase n i φ hi]

@[expose] def cosineWeight (n j : ℕ) :=
  ∑ i ∈ range (2*n+1), if bin n i = j then ((2*n).choose i:ℝ) / 2^(2*n) else 0

theorem cosine_pad {n : ℕ} (hn : n < 130) (φ : ℝ) :
    cos φ^(2*n) = ∑ j ∈ range 130, cosineWeight n j * cos (2*j*φ) := by
  rw [cosine_power]
  unfold cosineWeight
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (bin n i) (mem_range.mpr ((bin_le hi).trans_lt hn))]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

@[expose] def entry (j k : ℕ) :=
  ∑ i ∈ range 130, (angularPoly factors k).coeff (2*i) * cosineWeight i j

theorem angular_expansion (k : ℕ) (φ : ℝ) :
    angularScale factors (cos φ) k = ∑ j ∈ range 130, entry j k * cos (2*j*φ) := by
  rw [even_expansion]
  unfold entry
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [cosine_pad (mem_range.mp hi),mul_sum]
  exact sum_congr rfl fun j _ => by ring

@[expose] def transform (coeff : ℕ → ℕ → ℝ) (φ w : ℝ) :=
  ∑ k ∈ range 258, (∑ j ∈ range 130, coeff j k * cos (2*j*φ)) * harmonic (k+1) w

theorem spectral_expansion (φ w : ℝ) :
    seriesValue (cos φ) w = transform entry φ w := by
  rw [radial_expansion]
  simp only [angular_expansion,transform]

theorem transform_error (coeff : ℕ → ℕ → ℝ) (φ w ε : ℝ)
    (he : ∀ j < 130, ∀ k < 258, |entry j k - coeff j k| ≤ ε) :
    |seriesValue (cos φ) w - transform coeff φ w| ≤ 258 * (130 * ε) := by
  rw [spectral_expansion,transform,transform,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  suffices h : ∀ k ∈ range 258,
      |(∑ j ∈ range 130, entry j k * cos (2*j*φ)) * harmonic (k+1) w -
       (∑ j ∈ range 130, coeff j k * cos (2*j*φ)) * harmonic (k+1) w| ≤ 130*ε by
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using sum_le_sum h
  intro k hk
  rw [← sub_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (harmonic_bound _ _)).trans ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (j : ℕ) (hj : j ∈ range 130) :
      |entry j k*cos (2*j*φ) - coeff j k*cos (2*j*φ)| ≤ ε := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (he j (mem_range.mp hj) k (mem_range.mp hk))
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using sum_le_sum h

theorem rounded_upper (C : ℕ → ℕ → ℤ) {r : ℝ} (hr : r ∈ Set.Ico 0 1) (w : ℝ)
    (he : ∀ j < 130, ∀ k < 258, |2^56*entry j k - C j k| ≤ 1) :
    seriesValue r w ≤ transform (fun j k => C j k / (2:ℝ)^56) (arccos r) w +
      33540 / 2^56 := by
  have e := transform_error (fun j k => C j k / (2:ℝ)^56) (arccos r) w (1/2^56)
    (by
      intro j hj k hk
      rw [← mul_div_cancel_left₀ (entry j k) (by norm_num : (2:ℝ)^56 ≠ 0),← sub_div,
        abs_div,abs_of_pos (by positivity : (0:ℝ)<2^56)]
      exact div_le_div_of_nonneg_right (he _ hj _ hk) (by positivity))
  rw [cos_arccos (by linarith [hr.1]) hr.2.le] at e
  linarith only [(abs_le.mp e).2]

end
end FormalChemResearch.PerdewSunFx.D128
