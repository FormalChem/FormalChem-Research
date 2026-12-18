import PerdewSunSchurPSD6.S6ComplexGram
import PerdewSunSchurPSD.M1ContactBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PerdewSunSchurPSD6

open MeasureTheory Complex
open scoped BigOperators ComplexConjugate

variable {ι : Type}

/-- Finite complex Schur pairing: `∑ᵢⱼ star (f i) * f j` is the squared modulus of the total
mass, hence has nonnegative real part. -/
theorem complex_pairing_re_nonneg [Fintype ι] (f : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, star (f i) * f j).re := by
  have h : (∑ i, ∑ j, star (f i) * f j) = star (∑ i, f i) * (∑ j, f j) := by
    rw [star_sum, Finset.sum_mul_sum]
  rw [h]
  exact star_mul_self_re _

/-- Real reduction: a complex number with vanishing imaginary part *is* its real part. -/
theorem real_of_complex_reduction (z : ℂ) (hz : z.im = 0) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (by simp) (by simpa using hz.symm)

/-- Block-level Schur–PSD pairing of a Hermitian Gram block. -/
theorem complex_block_psd_nonneg [Fintype ι] (B : CBlock ι) (l : Fin B.rank) (x : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, star (x i) * H B l i j * x j).re :=
  psd_gram B l x

/-- **Complex damped Schur–PSD pairing on a truncation set**: restricting the exchange-hole
pairing to `S` is the pairing of the indicated test function, so it inherits positivity. -/
theorem complex_damped_psd_on_truncation {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (S : Set PerdewSunSchurPSD.Space) (g : PerdewSunSchurPSD.Space → ℂ)
    (hg : PerdewSunSchurPSD.AdmissibleTest γ (S.indicator g)) :
    0 ≤ (∫ x, ∫ y, (PerdewSunSchurPSD.exchangeHole γ x y : ℂ) *
        S.indicator g x * conj (S.indicator g y)).re :=
  PerdewSunSchurPSD.schur_psd_rank1_nonneg (γ := γ) _ hg

end PerdewSunSchurPSD6
