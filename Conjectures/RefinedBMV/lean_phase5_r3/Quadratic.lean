import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Scalar quadratic lower bound `Dm_lower`

Ported from `phase5_design/probes_5b/Quadratic.lean` to narrow imports. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase5R3

open Finset
noncomputable section

private theorem pair_sign {a b : ℝ} {j k : ℕ}
    (h : (0 ≤ a ∧ 0 ≤ b) ∨ Even (j+k)) :
    0 ≤ (a^j-b^j)*(a^k-b^k) := by
  have pos (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ (x^j-y^j)*(x^k-y^k) := by
    rcases le_total x y with hxy|hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy _))
        (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy _))
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _))
  rcases h with h|h
  · exact pos a b h.1 h.2
  rw [Nat.even_iff] at h
  by_cases hj : Even j
  · have hk : Even k := by rw [Nat.even_iff] at *; omega
    simpa only [hj.pow_abs, hk.pow_abs] using pos |a| |b| (abs_nonneg _) (abs_nonneg _)
  have hj' := Nat.not_even_iff_odd.mp hj
  have hk : Odd k := by rw [Nat.odd_iff] at hj' ⊢; omega
  rcases le_total a b with h1|h1
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hj'.pow_le_pow.mpr h1))
      (sub_nonpos.mpr (hk.pow_le_pow.mpr h1))
  exact mul_nonneg (sub_nonneg.mpr (hj'.pow_le_pow.mpr h1))
    (sub_nonneg.mpr (hk.pow_le_pow.mpr h1))

private theorem endpoint {a b : ℝ} {k : ℕ} (hab : |b| ≤ |a|)
    (h : (0 ≤ a ∧ 0 ≤ b) ∨ Odd (k+1)) :
    (a-b)^2 * |a|^k ≤ 2*((a-b)*(a^(k+1)-b^(k+1))) := by
  have left {x y : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ x) (hk : 0 ≤ y ∨ Odd (k+1)) :
      (x-y)^2*x^k ≤ 2*((x-y)*(x^(k+1)-y^(k+1))) := by
    have hxy := (le_abs_self y).trans hy
    have hxk := pow_nonneg hx k
    have hh : (x-y)*x^k ≤ 2*(x^(k+1)-y^(k+1)) := by
      by_cases hys : 0 ≤ y
      · have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hys hxy k) hys
        rw [pow_succ, pow_succ]
        nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hxy) hxk]
      · have ho := (hk.resolve_left hys).pow_nonpos_iff.mpr (le_of_not_ge hys)
        rw [pow_succ x]
        nlinarith only [ho, mul_le_mul_of_nonneg_right ((neg_le_abs y).trans hy) hxk]
    nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hxy)]
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at hab ⊢
    exact left ha hab (h.imp_left And.right)
  · have ho := h.resolve_left (fun hab => ha hab.1)
    rw [abs_of_neg (lt_of_not_ge ha)] at hab ⊢
    have ht := left (x := -a) (y := -b) (by linarith) (by rwa [abs_neg]) (Or.inr ho)
    rw [ho.neg_pow, ho.neg_pow] at ht
    nlinarith only [ht]

def Dm (m : ℕ) (a b : ℝ) :=
  (∑ j ∈ Icc 1 (m-1), (a^j-b^j)*(a^(m-j)-b^(m-j))) / 2

theorem Dm_lower (m : ℕ) (hm : 3 ≤ m) (a b : ℝ) (h : (0 ≤ a ∧ 0 ≤ b) ∨ Even m) :
    (a-b)^2 * max |a| |b| ^ (m-2) ≤ 2 * Dm m a b := by
  have h' : (0 ≤ a ∧ 0 ≤ b) ∨ Odd (m-2+1) :=
    h.imp_right (by intro he; rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega)
  have hs : (a-b)^2 * max |a| |b| ^ (m-2) ≤ 2*((a-b)*(a^(m-1)-b^(m-1))) := by
    rcases le_total |b| |a| with hba|hab
    · simpa only [max_eq_left hba, show m-2+1 = m-1 by omega] using endpoint hba h'
    · have hh := endpoint hab (h'.imp_left And.symm)
      rw [show m-2+1 = m-1 by omega] at hh
      rw [max_eq_right hab]
      nlinarith only [hh]
  let f := fun j : ℕ => (a^j-b^j)*(a^(m-j)-b^(m-j))
  have hp : ∑ j ∈ ({1,m-1} : Finset ℕ), f j ≤ ∑ j ∈ Icc 1 (m-1), f j := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp at hj; rw [mem_Icc]; omega
    · intro j hj _
      exact pair_sign (h.imp_right (by rw [Nat.add_sub_of_le ((mem_Icc.mp hj).2.trans (Nat.sub_le m 1))]; exact id))
  rw [sum_pair (show 1 ≠ m-1 by omega)] at hp
  simp only [f, pow_one, show m-(m-1) = 1 by omega] at hp
  unfold Dm
  linarith only [hp, hs]

end
end RefinedBMV.Phase5R3
