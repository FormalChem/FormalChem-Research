import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

namespace RefinedBMV.AllNCubic.Interior
open Polynomial

/-- Common offset added to each signed digit before radix extraction. -/
def boxBias (b h : ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => h + b*boxBias b h j

def boxPackedDigit (b h : ℤ) (j : ℕ) (n : ℤ) : ℤ :=
  ((n + boxBias b h (j+1)) / b^j) % b - h

private theorem eval_tail (p : Polynomial ℤ) (b : ℤ) :
    p.eval b = p.coeff 0 + b * (divX p).eval b := by
  simpa [mul_comm,add_comm] using congrArg (Polynomial.eval b) (divX_mul_X_add p).symm

/-- Signed q or ε lanes may be read from a packed polynomial by biasing the
lower lanes. Only the digit bounds through the requested index are needed. -/
theorem box_packed_digit (p : Polynomial ℤ) (b h : ℤ) (hb : 0 < b) (j : ℕ)
    (hc : ∀ i ≤ j, 0 ≤ p.coeff i + h ∧ p.coeff i + h < b) :
    boxPackedDigit b h j (p.eval b) = p.coeff j := by
  induction j generalizing p with
  | zero =>
    rw [boxPackedDigit,eval_tail,boxBias,boxBias,pow_zero,Int.ediv_one]
    have H := hc 0 (le_refl _)
    rw [show p.coeff 0 + b * (divX p).eval b + (h+b*0) =
          p.coeff 0+h + (divX p).eval b*b by ring,Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt H.1 H.2]
    ring
  | succ j ih =>
    have H := hc 0 (Nat.zero_le _)
    have htail := ih (divX p) (fun i hi => by
      simpa only [coeff_divX] using hc (i+1) (Nat.succ_le_succ hi))
    unfold boxPackedDigit at htail ⊢
    rw [eval_tail,show boxBias b h (j+1+1) = h+b*boxBias b h (j+1) from rfl,pow_succ',← Int.ediv_ediv_of_nonneg hb.le]
    rw [show p.coeff 0 + b * (divX p).eval b + (h + b * boxBias b h (j+1)) =
      p.coeff 0 + h + ((divX p).eval b + boxBias b h (j+1)) * b by ring]
    rw [Int.add_mul_ediv_right _ _ hb.ne',Int.ediv_eq_zero_of_lt H.1 H.2,zero_add]
    simpa only [coeff_divX] using htail
    all_goals positivity

/-- F1 multiplication can be checked with one integer product per pair of
packed rows, followed by extraction of the requested convolution coefficient. -/
theorem box_packed_mul_digit (p q : Polynomial ℤ) (b h : ℤ) (hb : 0 < b) (j : ℕ)
    (hc : ∀ i ≤ j, 0 ≤ (p*q).coeff i + h ∧ (p*q).coeff i + h < b) :
    boxPackedDigit b h j (p.eval b*q.eval b) = (p*q).coeff j := by
  simpa only [eval_mul] using box_packed_digit (p*q) b h hb j hc

end RefinedBMV.AllNCubic.Interior
