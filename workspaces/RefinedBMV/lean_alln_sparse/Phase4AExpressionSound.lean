import Phase4AIntegerExpression
import Phase4APositivePacking
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Expression
open Polynomial Finset
noncomputable section

def polynomial : Expression → Polynomial ℤ
  | .constant c => C c
  | .coord => X
  | .add a b => a.polynomial+b.polynomial
  | .sub a b => a.polynomial-b.polynomial
  | .mul a b => a.polynomial*b.polynomial
  | .pow a n => a.polynomial^n

def realValue (x : ℝ) : Expression → ℝ
  | .constant c => c
  | .coord => x
  | .add a b => a.realValue x+b.realValue x
  | .sub a b => a.realValue x-b.realValue x
  | .mul a b => a.realValue x*b.realValue x
  | .pow a n => a.realValue x^n

theorem realSum (x : ℝ) (xs : List Expression) :
    (listSum xs).realValue x = (xs.map (realValue x)).sum := by
  induction xs with
  | nil => simp [listSum,realValue]
  | cons a xs ih =>
    change a.realValue x+(listSum xs).realValue x = _
    simp [ih]

private def norm (p : Polynomial ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

private theorem norm_on (p : Polynomial ℤ) (s : Finset Nat) (hp : p.support⊆s) :
    norm p = ∑ i ∈ s, |p.coeff i| :=
  sum_subset hp fun i _ hi => by simp [notMem_support_iff.mp hi]

private theorem coeff_norm (p : Polynomial ℤ) (i : Nat) : |p.coeff i|≤norm p := by
  by_cases hi : i∈p.support
  · exact single_le_sum (fun j _ => abs_nonneg (p.coeff j)) hi
  · rw [notMem_support_iff.mp hi,abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _

private theorem norm_add (p q : Polynomial ℤ) : norm (p+q)≤norm p+norm q := by
  let s := p.support ∪ q.support
  rw [norm_on _ s support_add,norm_on p s subset_union_left,norm_on q s subset_union_right,← sum_add_distrib]
  exact sum_le_sum fun i _ => by simpa using abs_add_le (p.coeff i) (q.coeff i)

private theorem norm_mono (j : Nat) (c : Int) : norm (monomial j c)=|c| := by
  by_cases h : c=0 <;> simp [norm,h,support_monomial,coeff_monomial]

private theorem norm_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    norm (∑ i ∈ s,f i) ≤ ∑ i ∈ s,norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (norm_add ..).trans (add_le_add le_rfl ih)

private theorem norm_mul (p q : Polynomial ℤ) : norm (p*q)≤norm p*norm q := by
  have h : p*q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i+j) (p.coeff i*q.coeff j) := by
    calc
      _ = (∑ i ∈ p.support, monomial i (p.coeff i))*(∑ j ∈ q.support,monomial j (q.coeff j)) :=
        congrArg₂ (·*·) p.as_sum_support q.as_sum_support
      _ = _ := by rw [sum_mul]; simp only [mul_sum,monomial_mul_monomial]
  rw [h]
  apply (norm_sum ..).trans
  apply (sum_le_sum (fun i (_ : i∈p.support) => norm_sum q.support
    (fun j => monomial (i+j) (p.coeff i*q.coeff j)))).trans
  simp only [norm_mono,abs_mul]
  unfold norm
  rw [sum_mul]
  simp only [mul_sum] <;> exact le_rfl

private theorem norm_nonneg (p : Polynomial ℤ) : 0 ≤ norm p := sum_nonneg fun _ _ => abs_nonneg _

private theorem norm_pow (p : Polynomial ℤ) (n : Nat) : norm (p^n)≤(norm p)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,← Polynomial.C_1,← monomial_zero_left,norm_mono]
    decide +kernel
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul ..).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private theorem envelope (p : Expression) :
    p.polynomial.natDegree ≤ p.degree ∧ norm p.polynomial ≤ (p.bound:ℤ) := by
  induction p with
  | constant c =>
    refine ⟨by simp [polynomial,degree],?_⟩
    change norm (C c) ≤ (c.natAbs:ℤ)
    rw [← monomial_zero_left,norm_mono,Int.natCast_natAbs]
  | coord =>
    constructor
    · simp [polynomial,degree]
    · change norm (monomial 1 1) ≤ (1:ℤ); rw [norm_mono]; decide +kernel
  | add a b h j =>
    exact ⟨(natDegree_add_le ..).trans (max_le_max h.1 j.1),(norm_add ..).trans (by
      simpa [bound] using add_le_add h.2 j.2)⟩
  | sub a b h j =>
    refine ⟨(natDegree_sub_le ..).trans (max_le_max h.1 j.1),?_⟩
    change norm (a.polynomial-b.polynomial) ≤ _
    rw [sub_eq_add_neg]
    apply (norm_add ..).trans
    have neg (q : Polynomial ℤ) : norm (-q)=norm q := by simp [norm]
    rw [neg]; simpa [bound] using add_le_add h.2 j.2
  | mul a b h j =>
    refine ⟨natDegree_mul_le.trans (add_le_add h.1 j.1),(norm_mul ..).trans ?_⟩
    simpa [bound] using mul_le_mul h.2 j.2 (norm_nonneg _) (Int.natCast_nonneg _)
  | pow a n h =>
    refine ⟨natDegree_pow_le.trans (Nat.mul_le_mul_left n h.1),(norm_pow ..).trans ?_⟩
    simpa [bound] using pow_le_pow_left₀ (norm_nonneg _) h.2 n

theorem checked_value (p : Expression) (B : Int) (h : p.check B=true) (x : ℝ) (hx : 0≤x) :
    0 ≤ p.realValue x := by
  obtain ⟨small,checked⟩ := Bool.and_eq_true_iff.mp h
  have sm := of_decide_eq_true small
  have e1 (q : Expression) : q.polynomial.eval B=q.integer B := by
    induction q <;> simp_all [polynomial,integer]
  have e2 (q : Expression) : q.polynomial.eval₂ (Int.castRingHom ℝ) x=q.realValue x := by
    induction q <;> simp_all only [polynomial,realValue,eval₂_C,eval₂_X,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,Int.coe_castRingHom]
  rw [← e2]
  have en := envelope p
  apply positive_packed_polynomial p.polynomial B (by have := Int.natCast_nonneg p.bound; omega) p.degree en.1 _ _ x hx
  · intro i _
    have hn := (coeff_norm p.polynomial i).trans en.2
    omega
  · rw [e1]; exact checked

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Expression
