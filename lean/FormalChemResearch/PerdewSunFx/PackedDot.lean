module

public import FormalChemResearch.PerdewSunFx.SignedLanes

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Lanes

@[expose] def productRow (n : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range n, if i ≤ k ∧ k-i < n then a i * b (k-i) else 0

theorem product_identity (s : ℤ) (n : ℕ) (a b : ℕ → ℤ) :
    encode s n a * encode s n b = encode s (2*n) (productRow n a b) := by
  unfold encode productRow
  rw [sum_mul]
  simp only [mul_sum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=range (2*n))]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [← sum_filter]
  refine sum_bij' (fun j _ => i+j) (fun k _ => k-i) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter,mem_range]; omega
  · simp only [mem_filter,mem_range]; omega
  · intro j _; omega
  · simp only [mem_filter,mem_range]; omega
  · intro j _
    rw [Nat.add_sub_cancel_left,pow_add]
    ring

@[expose] def reverse (n : ℕ) (b : ℕ → ℤ) (i : ℕ) := b (n-1-i)

theorem recover_dot {s : ℤ} (hs : 4 ≤ s) {n : ℕ} (hn : 0 < n)
    {a b : ℕ → ℤ} {A B : ℤ} (ha : ∀ i < n, |a i| ≤ A) (hb : ∀ i < n, |b i| ≤ B)
    (hlim : 4*((n:ℤ)*(A*B)) ≤ s) :
    lane s (n-1) (encode s n a * encode s n (reverse n b)) =
      ∑ i ∈ range n, a i * b i := by
  have hA := (abs_nonneg _).trans (ha 0 hn)
  have hB := (abs_nonneg _).trans (hb 0 hn)
  have he (k : ℕ) (_ : k < 2*n) : 4 * |productRow n a (reverse n b) k| ≤ s := by
    refine le_trans (mul_le_mul_of_nonneg_left (sum_abs_bound ?_) (by norm_num)) hlim
    intro i hi
    split
    · rw [abs_mul]
      exact mul_le_mul (ha i hi) (hb _ (by omega)) (abs_nonneg _) hA
    · rw [abs_zero]
      exact mul_nonneg hA hB
  rw [product_identity,lane_encode hs he (by omega),productRow]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [ite_eq_left (by omega : i ≤ n-1 ∧ n-1-i < n),reverse,
    show n-1-(n-1-i)=i by omega]

end Lanes

end FormalChemResearch.PerdewSunFx.D128
