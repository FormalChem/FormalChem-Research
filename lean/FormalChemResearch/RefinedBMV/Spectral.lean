module

public import Mathlib
public import FormalChem.Foundations.SchurComplement
public import FormalChem.Foundations.SylvesterInertia
public import FormalChem.Foundations.Majorization
public import FormalChem.Foundations.WeylInequalities
public import FormalChem.Foundations.HoffmanWielandt

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix FormalChem.Foundations
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_pair_nonneg {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  rw [HoffmanWielandt.trace_mul_eq_overlap_sum ha.isHermitian hb.isHermitian]
  change 0 ≤ Complex.re (Complex.ofReal _)
  rw [Complex.ofReal_re]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg ?_
    (mul_nonneg (ha.eigenvalues_nonneg i) (hb.eigenvalues_nonneg j))
  exact sq_nonneg _

theorem schur_pair_nonneg {κ : Type} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ} {D T : Matrix κ κ ℂ}
    (hu : IsUnit A) (hp : (fromBlocks A B Bᴴ D).PosSemidef) (ht : T.PosSemidef) :
    0 ≤ (SchurComplement.schur A B Bᴴ D * T).trace.re :=
  trace_pair_nonneg ((SchurComplement.block_posSemidef_iff A B Bᴴ D hu).mp hp).2.2 ht

open SylvesterInertia in
theorem negative_count_congr {A P : Matrix ι ι ℝ} (ha : A.IsHermitian)
    (hp : IsUnit P) :
    {i | (isHermitian_conjTranspose_mul_mul P ha).eigenvalues i < 0}.ncard =
    {i | ha.eigenvalues i < 0}.ncard := by
  rw [← negativeIndex_eq_eigenvalueCount, ← negativeIndex_eq_eigenvalueCount,
    Matrix.conjTranspose_eq_transpose_of_trivial, inertia_congruence A hp]

theorem exp_sum_monotone {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.PosSemidef) :
    ∑ i, Real.exp (ha.eigenvalues₀ i) ≤
      ∑ i, Real.exp ((ha.add hb.isHermitian).eigenvalues₀ i) :=
  Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr (WeylInequalities.weyl_monotone ha hb i)

theorem exp_mean_le_sum {m : ℕ} (x : Fin m → ℝ) :
    m * Real.exp ((∑ i, x i) / m) ≤ ∑ i, Real.exp (x i) := by
  simpa using Majorization.karamata convexOn_exp (Majorization.majorizes_mean x)

end FormalChemResearch.RefinedBMV
