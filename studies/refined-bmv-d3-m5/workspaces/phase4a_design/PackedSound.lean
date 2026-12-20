import Mathlib.Tactic.LinearCombination

namespace Phase4A

/-- Little-endian signed digits viewed as a polynomial at the packing base. -/
def signedDigits (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + base * signedDigits base ds

private theorem lowDigit_eq {base a b x y : ℤ} (hb : 0 < base)
    (ha : -base ≤ 2*a ∧ 2*a < base) (hc : -base ≤ 2*b ∧ 2*b < base)
    (h : a + base*x = b + base*y) : a = b := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have hstep : 1 ≤ y-x := by omega
    have hbound := mul_le_mul_of_nonneg_left hstep hb.le
    have hdiff : a-b = base*(y-x) := by linear_combination h
    rw [← hdiff, mul_one] at hbound
    omega
  · simpa [heq] using h
  · have hstep : 1 ≤ x-y := by omega
    have hbound := mul_le_mul_of_nonneg_left hstep hb.le
    have hdiff : b-a = base*(x-y) := by linear_combination -h
    rw [← hdiff, mul_one] at hbound
    omega

theorem signedDigits_injective_of_bounds (base : ℤ) (hb : 0 < base) (xs ys : List ℤ)
    (hlen : xs.length = ys.length)
    (hx : ∀ c ∈ xs, -base ≤ 2*c ∧ 2*c < base)
    (hy : ∀ c ∈ ys, -base ≤ 2*c ∧ 2*c < base)
    (heq : signedDigits base xs = signedDigits base ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have h : a + base*signedDigits base as = b + base*signedDigits base bs := heq
      have hab := lowDigit_eq hb (hx a (by simp)) (hy b (by simp)) h
      have ht : signedDigits base as = signedDigits base bs := by
        rw [hab] at h
        exact mul_left_cancel₀ hb.ne' (add_left_cancel h)
      simpa only [List.cons.injEq] using
        And.intro hab (ih bs (by simpa using hlen) (fun c h => hx c (by simp [h]))
          (fun c h => hy c (by simp [h])) ht)

end Phase4A
