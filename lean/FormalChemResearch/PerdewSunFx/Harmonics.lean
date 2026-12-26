module

public import FormalChemResearch.PerdewSunFx.ChartSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Real
noncomputable section
set_option maxHeartbeats 1500000

private theorem unit_rotation (w : ℝ) :
    (1 - w*Complex.I : ℂ)⁻¹ =
      (Complex.exp (((2*arctan w:ℝ):ℂ)*Complex.I) + 1)/2 := by
  let θ := arctan w
  have s : sin θ = w*cos θ := by unfold θ; rw [sin_arctan,cos_arctan]; ring
  have e := sin_sq_add_cos_sq θ
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.mul_im,Complex.sub_im,
      Complex.I_re,Complex.I_im,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    rw [cos_two_mul,sin_two_mul]
    change sin (arctan w) = w * cos (arctan w) at s
    unfold θ at e
    rw [s] at e ⊢
    linarith only [e]
  · simp only [Complex.mul_im,Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.sub_im,
      Complex.I_re,Complex.I_im,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    rw [cos_two_mul,sin_two_mul]
    unfold θ at s
    rw [s]
    ring

@[expose] def harmonic (k : ℕ) (w : ℝ) := sin (k*(2*arctan w))

theorem sine_expansion (n : ℕ) (w : ℝ) :
    sineCoefficient n w =
      (n.factorial:ℝ) / 2^(n+1) *
      ∑ k ∈ range (n+2), ((n+1).choose k:ℝ) * harmonic k w := by
  let z := Complex.exp (((2*arctan w:ℝ):ℂ)*Complex.I)
  have he (k : ℕ) : (z^k).im = harmonic k w := by
    unfold z harmonic
    rw [← Complex.exp_nat_mul, ← mul_assoc,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im]
  have e : (n.factorial:ℂ) / (1-w*Complex.I)^(n+1) =
      (((n.factorial:ℝ)/2^(n+1):ℝ):ℂ) *
        ∑ k ∈ range (n+2), (((n+1).choose k:ℝ):ℂ) * z^k := by
    rw [div_eq_mul_inv,← inv_pow,unit_rotation,div_pow,add_pow]
    unfold z
    push_cast
    simp only [one_pow,mul_one]
    simp_rw [mul_comm (↑((n+1).choose _):ℂ)]
    ring
  rw [sineCoefficient,e,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
    Complex.im_sum]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,he]

theorem harmonic_bound (k : ℕ) (w : ℝ) : |harmonic k w| ≤ 1 := abs_sin_le_one _

end
end FormalChemResearch.PerdewSunFx.D128
