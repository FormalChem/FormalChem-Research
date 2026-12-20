import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open MvPolynomial Finset
noncomputable section
variable {σ : Type*} [DecidableEq σ]
abbrev Exponents (σ : Type*) := σ →₀ ℕ

def mass (p : MvPolynomial σ ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

theorem mass_nonneg (p : MvPolynomial σ ℤ) : 0 ≤ mass p :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_le_mass (p : MvPolynomial σ ℤ) (i : Exponents σ) :
    |p.coeff i| ≤ mass p := by
  by_cases hi : i ∈ p.support
  · exact single_le_sum (fun j _ => abs_nonneg (p.coeff j)) hi
  · simpa [MvPolynomial.notMem_support_iff.mp hi] using mass_nonneg p

private theorem mass_on (p : MvPolynomial σ ℤ) (s : Finset (Exponents σ)) (hs : p.support ⊆ s) :
    mass p = ∑ i ∈ s, |p.coeff i| := by
  exact sum_subset hs fun j _ hj => by simp [notMem_support_iff.mp hj]

theorem mass_add_le (p q : MvPolynomial σ ℤ) : mass (p+q) ≤ mass p + mass q := by
  let s := p.support ∪ q.support
  have h : (p+q).support ⊆ s := support_add
  rw [mass_on _ s h,mass_on p s subset_union_left,mass_on q s subset_union_right,← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le (p.coeff i) (q.coeff i) 

theorem mass_sum_le {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℤ) :
    mass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, mass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (mass_add_le ..).trans (add_le_add le_rfl ih)

theorem mass_monomial (i : Exponents σ) (c : ℤ) : mass (monomial i c) = |c| := by
  by_cases hc : c = 0 <;> simp [mass,hc,support_monomial,coeff_monomial]

theorem mass_mul_le (p q : MvPolynomial σ ℤ) : mass (p*q) ≤ mass p * mass q := by
  classical
  have hpq : p*q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i+j) (p.coeff i*q.coeff j) := by
    calc
      _ = (∑ i ∈ p.support, monomial i (p.coeff i)) * (∑ j ∈ q.support, monomial j (q.coeff j)) :=
        congrArg₂ (·*·) p.as_sum q.as_sum
      _ = _ := by rw [sum_mul]; simp only [mul_sum,monomial_mul_monomial]
  rw [hpq]
  calc
    _ ≤ ∑ i ∈ p.support, mass (∑ j ∈ q.support, monomial (i+j) (p.coeff i*q.coeff j)) :=
      mass_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, mass (monomial (i+j) (p.coeff i*q.coeff j)) :=
      sum_le_sum fun _ _ => mass_sum_le _ _
    _ = _ := by
      simp only [mass_monomial,abs_mul]
      unfold mass
      rw [sum_mul]
      simp only [mul_sum]

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
