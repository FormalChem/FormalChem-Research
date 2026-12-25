module

public import FormalChemResearch.RefinedBMV.PhaseOrder.Inverse

@[expose] public section
namespace FormalChemResearch.RefinedBMV.PhaseOrder
open Matrix MvPolynomial Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

theorem content_surjective (a : Count) : ∃ (m : ℕ) (p : Fin m → Fin 3), content p = a := by
  induction a using Finsupp.induction₂ with
  | zero => exact ⟨0,Fin.elim0,by simp [content]⟩
  | add_single i k a _ hk0 ih =>
    clear hk0
    induction k with
    | zero => simpa using ih
    | succ k hk =>
      obtain ⟨m,p,hp⟩ := hk
      refine ⟨m+1,Fin.cons i p,?_⟩
      rw [content,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,Finsupp.single_add]
      unfold content at hp
      rw [hp]
      ac_rfl

def degree (a : Count) := univ.sum a

def inverseSeries (B : Mat 3) : PowerSeries Poly :=
  PowerSeries.mk fun k => ∑ a ∈ finsuppAntidiag univ k, monomial a (diagonalCoeff B a)

theorem inverse_coeff (B : Mat 3) (n : ℕ) (a : Count) :
    (PowerSeries.coeff n (inverseSeries B)).coeff a =
      if degree a = n then diagonalCoeff B a else 0 := by
  rw [inverseSeries,PowerSeries.coeff_mk,coeff_sum]
  simp [coeff_monomial,mem_finsuppAntidiag,degree]
  rfl

def Positive (s : PowerSeries Poly) : Prop :=
  ∀ n a, 0 ≤ (PowerSeries.coeff n s).coeff a

theorem positive_inverse {B : Mat 3} (hb : B.PosSemidef) : Positive (inverseSeries B) := by
  intro n a
  rw [inverse_coeff]
  split
  · obtain ⟨m,p,rfl⟩ := content_surjective a
    exact diagonalCoeff_nonneg hb p
  · exact le_rfl

theorem Positive.add {s t : PowerSeries Poly} (hs : Positive s) (ht : Positive t) :
    Positive (s+t) := by
  intro n a
  rw [map_add, AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact add_nonneg (hs n a) (ht n a)

theorem Positive.mul {s t : PowerSeries Poly} (hs : Positive s) (ht : Positive t) :
    Positive (s*t) := by
  intro n a
  rw [PowerSeries.coeff_mul,coeff_sum]
  refine sum_nonneg fun p _ => ?_
  rw [MvPolynomial.coeff_mul]
  exact sum_nonneg fun q _ => mul_nonneg (hs _ _) (ht _ _)

end
end FormalChemResearch.RefinedBMV.PhaseOrder
