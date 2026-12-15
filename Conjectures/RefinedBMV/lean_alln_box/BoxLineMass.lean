import BoxFlatBounds

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

private theorem mass_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    boxMassPoly (∑ a ∈ s, f a) ≤ ∑ a ∈ s, boxMassPoly (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boxMassPoly]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (box_mass_add ..).trans (add_le_add (le_refl _) ih)

def boxLineMass (k : ℕ) (a : ℕ → Polynomial ℤ) :=
  boxIntPrefix k (fun i => boxMassPoly (a i))

private theorem dominates_mul {a b : ℕ → Polynomial ℤ} {s t : Polynomial ℤ} {K : ℕ}
    (ha : ∀ k ≤ K, boxMassPoly (a k) ≤ s.coeff k)
    (hb : ∀ k ≤ K, boxMassPoly (b k) ≤ t.coeff k) (k : ℕ) (hk : k ≤ K) :
    boxMassPoly (boxLine a b k) ≤ (s*t).coeff k := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply (mass_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ K := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hk
  have hj : k-i ≤ K := (Nat.sub_le ..).trans hk
  exact (box_mass_mul ..).trans (mul_le_mul (ha i hi') (hb _ hj) (box_mass_nonneg _) ((box_mass_nonneg _).trans (ha i hi')))

private theorem pos_major (K : ℕ) (a : ℕ → Polynomial ℤ) :
    BoxMajorizes (boxLineMass K a) (boxLineMass K a) := by
  intro i
  rw [boxLineMass,box_int_prefix_coeff]
  by_cases hi : i ≤ K <;> simp [hi,abs_of_nonneg (box_mass_nonneg _)]

/-- The full beta-row absolute sums bound a selected triple convolution.
This bound uses the sums of the row masses, without a row-count multiplier. -/
theorem box_mass_triple_total (a b : ℕ → Polynomial ℤ) (K k : ℕ) (hk : k ≤ K) :
    boxMassPoly (boxLineTriple a b k) ≤
      (∑ i ∈ range (K+1), boxMassPoly (a i))^2 * (∑ i ∈ range (K+1), boxMassPoly (b i)) := by
  have self (f : ℕ → Polynomial ℤ) (i : ℕ) (hi : i≤K) :
      boxMassPoly (f i) ≤ (boxLineMass K f).coeff i := by simp [boxLineMass,box_int_prefix_coeff,hi]
  have h := dominates_mul (dominates_mul (self a) (self a)) (self b) k hk
  have H := box_majorant_bounds_coeff
    (box_majorizes_mul (box_majorizes_mul (pos_major K a) (pos_major K a)) (pos_major K b)) k
  apply h.trans
  apply (le_abs_self _).trans (H.trans_eq _)
  simp [boxLineMass,boxIntPrefix,eval_finsetSum,pow_two]

end
end RefinedBMV.AllNCubic.Interior
