import Mathlib.Tactic
import Phase4APositiveDigits
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open Polynomial Finset
noncomputable section

private def pack (B : ℤ) : Nat → (Nat → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0+B*pack B n (fun i => f (i+1))

private theorem pack_eq (B : ℤ) (n : Nat) (f : Nat → ℤ) :
    pack B n f = ∑ i ∈ range n, f i*B^i := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ',ih,mul_sum]
    simp only [pow_zero,mul_one,pow_succ]
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intros; ring

private theorem positive_digit (B a : ℤ) (hb : 0<B) (small : 2*|a|<B) (read : 2*(a%B)<B) :
    0 ≤ a := by
  by_contra! h
  rw [abs_of_neg h] at small
  rw [Int.emod_eq_add_self_emod,Int.emod_eq_of_lt (by omega) (by omega)] at read
  omega

private theorem nonnegative_of_checked (B : ℤ) (hb : 0<B) (n : Nat) (f : Nat → ℤ)
    (bound : ∀ i<n,2*|f i|<B) (h : smallDigits B n (pack B n f)=true) :
    ∀ i<n, 0 ≤ f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨lo,rest⟩ := Bool.and_eq_true_iff.mp h
    have a : 2*((f 0 + B*pack B n (fun i => f (i+1)))%B)<B := of_decide_eq_true lo
    rw [Int.add_mul_emod_self_left] at a
    have ha := positive_digit B (f 0) hb (bound 0 (by omega)) a
    change smallDigits B n ((f 0+B*pack B n (fun i => f (i+1)))/B)=true at rest
    rw [Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt ha (by
      have u := bound 0 (by omega); rw [abs_of_nonneg ha] at u; omega),zero_add] at rest
    intro i hi
    cases i with
    | zero => exact ha
    | succ i => exact ih (fun j => f (j+1)) (fun j hj => bound (j+1) (by omega)) rest i (by omega)

theorem positive_packed_polynomial (p : Polynomial ℤ) (B : ℤ) (hb : 0<B) (D : Nat)
    (degree : p.natDegree ≤ D) (bound : ∀ i≤D, 2*|p.coeff i|<B)
    (checked : smallDigits B (D+1) (p.eval B)=true) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval₂ (Int.castRingHom ℝ) x := by
  have ep : p.eval B=pack B (D+1) p.coeff := by
    rw [eval_eq_sum_range' (by omega : p.natDegree<D+1) B,pack_eq]
  rw [ep] at checked
  have nonnegative := nonnegative_of_checked B hb _ _ (fun i hi => bound i (by omega)) checked
  intro x hx
  rw [eval₂_eq_sum_range' _ (by omega : p.natDegree<D+1)]
  apply sum_nonneg; intro i hi
  change 0 ≤ (p.coeff i:ℝ)*x^i
  exact mul_nonneg (by exact_mod_cast nonnegative i (mem_range.mp hi)) (pow_nonneg hx _)

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
