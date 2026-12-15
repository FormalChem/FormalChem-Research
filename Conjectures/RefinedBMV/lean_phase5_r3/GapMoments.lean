import CompositionMoments
import Mathlib.Data.Nat.Choose.Multinomial

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace RefinedBMV.Phase5R3
open Mirror Finset
noncomputable section
variable {m k : ℕ}

def monomial (a : Fin m → ℕ) (x : Fin m → ℝ) : ℝ :=
  ∏ i, x i ^ a i

def gapWeight (t : Fin m → ℝ) (a : Fin m → ℕ) : ℝ :=
  Nat.multinomial univ a * monomial a t

theorem composition_power (x : Fin m → ℝ) (k : ℕ) :
    (∑ i, x i)^k = ∑ a ∈ compositions k m, gapWeight x a := by
  have he : compositions k m = (univ : Finset (Fin m)).piAntidiag k := by
    ext a
    simp [mem_piAntidiag]
  rw [he]
  exact Finset.sum_pow_eq_sum_piAntidiag univ x k

theorem gapWeight_nonneg {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) (a : Fin m → ℕ) :
    0 ≤ gapWeight t a :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (ht i) _)

theorem gapWeight_sum {t : Fin m → ℝ} (ht : ∑ i, t i = 1) (k : ℕ) :
    ∑ a ∈ compositions k m, gapWeight t a = 1 := by
  rw [← composition_power, ht, one_pow]

theorem weighted_power (x t : Fin m → ℝ) (k : ℕ) :
    (∑ i, t i * x i)^k =
      ∑ a ∈ compositions k m, gapWeight t a * monomial a x := by
  rw [composition_power]
  refine sum_congr rfl fun a _ => ?_
  simp only [gapWeight, monomial, mul_pow, prod_mul_distrib, mul_assoc]

theorem monomial_single (x : Fin m → ℝ) (i : Fin m) (k : ℕ) :
    monomial (Pi.single i k) x = x i ^ k := by
  unfold monomial
  rw [prod_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
  intro j _ hj
  simp [hj]

private theorem single_of_full {a : Fin m → ℕ} (ha : a ∈ compositions k m)
    (i : Fin m) (hi : a i = k) : a = Pi.single i k := by
  funext j
  by_cases hj : j = i
  · simp [hj, hi]
  have h : a i + a j ≤ k := by
    rw [← mem_compositions.mp ha]
    have e := sum_le_sum_of_subset (f := a) (subset_univ ({i,j} : Finset (Fin m)))
    rwa [sum_pair (Ne.symm hj)] at e
  rw [Pi.single_eq_of_ne hj]
  omega

theorem second_polynomial (x : Fin m → ℝ) :
    2 * ∑ a ∈ compositions 2 m, monomial a x =
      (∑ i, x i)^2 + ∑ i, x i^2 := by
  rw [composition_power, ← sub_eq_iff_eq_add', mul_sum, ← sum_sub_distrib]
  let f := fun a : Fin m → ℕ => 2 * monomial a x - gapWeight x a
  have h (a : Fin m → ℕ) (ha : a ∈ compositions 2 m) (hf : f a ≠ 0) :
      ∃ i, a = Pi.single i 2 := by
    by_contra! hnone
    have hu (i : Fin m) : a i ≤ 1 := by
      have hi : a i ≤ 2 := (mem_compositions.mp ha) ▸
        single_le_sum (f := a) (fun j _ => Nat.zero_le _) (mem_univ i)
      have hne : a i ≠ 2 := fun he => hnone i (single_of_full ha i he)
      omega
    have he : Nat.multinomial univ a = 2 := by
      have e : ∏ i, (a i).factorial = 1 := by
        apply prod_eq_one
        intro i _
        rcases show a i = 0 ∨ a i = 1 by have := hu i; omega with hz|hz <;> simp [hz]
      rw [Nat.multinomial, e, mem_compositions.mp ha]
      decide
    exact hf (by simp [f, gapWeight, he])
  change ∑ a ∈ compositions 2 m, f a = _
  classical
  rw [← sum_filter_of_ne h]
  symm
  refine sum_bij (fun i _ => Pi.single i (2 : ℕ)) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_filter.mpr ⟨by simp, i, rfl⟩
  · intro i _ j _ heq
    by_contra hne
    have := congrFun heq i
    simp [hne] at this
  · intro a ha
    obtain ⟨i, hi⟩ := (mem_filter.mp ha).2
    exact ⟨i,mem_univ i,hi.symm⟩
  · intro i _
    simp [f, gapWeight, monomial_single, Nat.multinomial_single]
    ring

end
end RefinedBMV.Phase5R3
