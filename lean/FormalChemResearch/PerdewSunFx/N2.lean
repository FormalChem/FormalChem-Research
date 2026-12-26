module

public import FormalChemResearch.PerdewSunFx.Hole

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open Chemlib.QuantumChemistry.SpinHalf

noncomputable section

variable (φ : Fin 2 → Space → ℂ)

def localSpinor (x : Space) (i : Fin 2) : ℂ :=
  φ i x / (Real.sqrt (density φ x) : ℂ)

theorem spinor_pure {x : Space} (hx : 0 < density φ x) :
    IsPureState (localSpinor φ x) := by
  simp only [IsPureState, localSpinor, Complex.normSq_eq_norm_sq, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hx.le, ← Finset.sum_div]
  exact div_self hx.ne'

theorem bloch_hole {x y : Space} (hx : 0 < density φ x) (hy : 0 < density φ y) :
    2 * hole φ (x,y) = density φ x * density φ y *
      (1 + dot (blochVector (localSpinor φ x)) (blochVector (localSpinor φ y))) := by
  have hov : overlap (localSpinor φ x) (localSpinor φ y) =
      exchangeKernel φ x y / ((Real.sqrt (density φ x) : ℂ) * Real.sqrt (density φ y)) := by
    simp [overlap, localSpinor, exchangeKernel, add_div, div_mul_div_comm]
  rw [← overlap_normSq_eq_bloch _ _ (spinor_pure φ hx) (spinor_pure φ hy), hov,
    Complex.normSq_eq_norm_sq, norm_div, norm_mul, div_pow, mul_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, hole]
  field_simp

/-- Lagrange identity for the two occupied spatial orbitals. -/
theorem pair_density (x y : Space) :
    ‖φ 0 x * φ 1 y - φ 1 x * φ 0 y‖^2 + hole φ (x,y) =
      density φ x * density φ y := by
  apply Complex.ofReal_injective
  simp only [hole, density, exchangeKernel, Fin.sum_univ_two, Complex.ofReal_add,
    Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    Complex.star_def, map_add, map_sub, map_mul, starRingEnd_self_apply]
  ring

end
end FormalChemResearch.PerdewSunFx
