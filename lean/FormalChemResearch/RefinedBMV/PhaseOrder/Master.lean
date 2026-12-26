module

public import FormalChemResearch.RefinedBMV.PhaseOrder.Shift

@[expose] public section
namespace FormalChemResearch.RefinedBMV.PhaseOrder
open MvPolynomial Finset
noncomputable section

def minor (B : Mat 3) (i j : Fin 3) := B i i * B j j - B i j * B j i

def residual (B : Mat 3) (a : Count) (i : Fin 3) := active B a i - linear B i

theorem missing (B : Mat 3) (a : Count) (i : Fin 3) (p : Poly) :
    (X i * (residual B a i * p)).coeff a = 0 := by
  rw [coeff_X_mul']
  split
  · rename_i h
    simp [residual,active,Finsupp.mem_support_iff.mp h]
  · rfl

def denominator (B : Mat 3) : PowerSeries Poly :=
    term 0 1 -
    term (Finsupp.single 0 1) (B 0 0) -
    term (Finsupp.single 1 1) (B 1 1) -
    term (Finsupp.single 2 1) (B 2 2) +
    term (Finsupp.single 0 1 + Finsupp.single 1 1) (minor B 0 1) +
    term (Finsupp.single 0 1 + Finsupp.single 2 1) (minor B 0 2) +
    term (Finsupp.single 1 1 + Finsupp.single 2 1) (minor B 1 2) -
    term (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) B.det

def expansion (B : Mat 3) (a : Count) : Poly :=
    monomial 0 1 * remaining B a 0 -
    monomial (Finsupp.single 0 1) (B 0 0) * remaining B a (Finsupp.single 0 1) -
    monomial (Finsupp.single 1 1) (B 1 1) * remaining B a (Finsupp.single 1 1) -
    monomial (Finsupp.single 2 1) (B 2 2) * remaining B a (Finsupp.single 2 1) +
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (minor B 0 1) * remaining B a (Finsupp.single 0 1 + Finsupp.single 1 1) +
    monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (minor B 0 2) * remaining B a (Finsupp.single 0 1 + Finsupp.single 2 1) +
    monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (minor B 1 2) * remaining B a (Finsupp.single 1 1 + Finsupp.single 2 1) -
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) B.det * remaining B a (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)


theorem denominator_coeff (B : Mat 3) (n : ℕ) (a : Count) :
    (PowerSeries.coeff n (denominator B * inverseSeries B)).coeff a =
      if degree a = n then (expansion B a).coeff a else 0 := by
  unfold denominator expansion
  simp only [add_mul,sub_mul,map_add,map_sub,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    MvPolynomial.coeff_sub,shifted]
  split <;> simp_all

private theorem pieceEmpty (B : Mat 3) (a : Count) (c : ℂ) :
    monomial 0 c * remaining B a 0 =
      C c * active B a 0 * active B a 1 * active B a 2 * base B a := by
  simp [remaining,base,Fin.prod_univ_three,
    ← C_apply]
  rw [split_factor B a 0, split_factor B a 1, split_factor B a 2]
  ring

private theorem piece0 (B : Mat 3) (a : Count) (c : ℂ) :
    monomial (Finsupp.single 0 1) c * remaining B a (Finsupp.single 0 1) =
      C c * X 0 * active B a 1 * active B a 2 * base B a := by
  simp [remaining,base,Fin.prod_univ_three,Finsupp.single_apply,
    ← C_mul_X_eq_monomial]
  rw [split_factor B a 1, split_factor B a 2]
  ring

private theorem piece1 (B : Mat 3) (a : Count) (c : ℂ) :
    monomial (Finsupp.single 1 1) c * remaining B a (Finsupp.single 1 1) =
      C c * active B a 0 * X 1 * active B a 2 * base B a := by
  simp [remaining,base,Fin.prod_univ_three,Finsupp.single_apply,
    ← C_mul_X_eq_monomial]
  rw [split_factor B a 0, split_factor B a 2]
  ring

private theorem piece2 (B : Mat 3) (a : Count) (c : ℂ) :
    monomial (Finsupp.single 2 1) c * remaining B a (Finsupp.single 2 1) =
      C c * active B a 0 * active B a 1 * X 2 * base B a := by
  simp [remaining,base,Fin.prod_univ_three,Finsupp.single_apply,
    ← C_mul_X_eq_monomial]
  rw [split_factor B a 0, split_factor B a 1]
  ring

private theorem piece01 (B : Mat 3) (a : Count) (c : ℂ) :
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1) c * remaining B a (Finsupp.single 0 1 + Finsupp.single 1 1) =
      C c * X 0 * X 1 * active B a 2 * base B a := by
  simp [remaining,base,Fin.prod_univ_three,Finsupp.single_apply,
    monomial_add_single,← C_mul_X_eq_monomial]
  rw [split_factor B a 2]
  ring

private theorem piece02 (B : Mat 3) (a : Count) (c : ℂ) :
    monomial (Finsupp.single 0 1 + Finsupp.single 2 1) c * remaining B a (Finsupp.single 0 1 + Finsupp.single 2 1) =
      C c * X 0 * active B a 1 * X 2 * base B a := by
  simp [remaining,base,Fin.prod_univ_three,Finsupp.single_apply,
    monomial_add_single,← C_mul_X_eq_monomial]
  rw [split_factor B a 1]
  ring

private theorem piece12 (B : Mat 3) (a : Count) (c : ℂ) :
    monomial (Finsupp.single 1 1 + Finsupp.single 2 1) c * remaining B a (Finsupp.single 1 1 + Finsupp.single 2 1) =
      C c * active B a 0 * X 1 * X 2 * base B a := by
  simp [remaining,base,Fin.prod_univ_three,Finsupp.single_apply,
    monomial_add_single,← C_mul_X_eq_monomial]
  rw [split_factor B a 0]
  ring

private theorem piece012 (B : Mat 3) (a : Count) (c : ℂ) :
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) c * remaining B a (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) =
      C c * X 0 * X 1 * X 2 * base B a := by
  simp [remaining,base,Fin.prod_univ_three,Finsupp.single_apply,
    monomial_add_single,← C_mul_X_eq_monomial]

def branch (B : Mat 3) (a : Count) (i j k : Fin 3) : Poly :=
  (X i * C (B j i) * C (B k i) + X j * C (B j i) * C (B k j) +
    X k * C (B j k) * C (B k i) + residual B a j * C (B k i) +
    residual B a k * C (B j i)) * base B a

set_option maxHeartbeats 1600000 in
theorem tree_identity (B : Mat 3) (a : Count) :
    expansion B a =
      X 0 * (residual B a 0 * branch B a 0 1 2) +
      X 1 * (residual B a 1 * branch B a 1 2 0) +
      X 2 * (residual B a 2 * branch B a 2 0 1) +
      residual B a 0 * residual B a 1 * residual B a 2 * base B a := by
  rw [expansion,pieceEmpty,piece0,piece1,piece2,piece01,piece02,piece12,piece012]
  simp only [branch,residual,linear,Fin.sum_univ_three,Matrix.det_fin_three,minor,
    map_sub,map_add,map_mul,map_one]
  ring

theorem expansion_coeff (B : Mat 3) (a : Count) :
    (expansion B a).coeff a = if a = 0 then 1 else 0 := by
  rw [tree_identity]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,missing,zero_add]
  by_cases h : a = 0
  · subst a
    rw [← constantCoeff_eq]
    simp [residual,active,base,linear,Fin.sum_univ_three]
  rw [ite_eq_right h]
  have hn : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra! he
    apply h
    ext i
    fin_cases i <;> simp [he]
  rcases hn with hi|hi|hi <;> simp [residual,active,hi]

theorem master (B : Mat 3) : denominator B * inverseSeries B = 1 := by
  ext n a
  rw [denominator_coeff,expansion_coeff,PowerSeries.coeff_one]
  by_cases h : a = 0
  · subst a
    cases n <;> simp [degree]
  · split_ifs <;> simp_all [coeff_one,Ne.symm h]

end
end FormalChemResearch.RefinedBMV.PhaseOrder
