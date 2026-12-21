import Stage8Universal.D512.Analytic.ProfileExpansion
noncomputable section
namespace Stage8Universal.D512.Candidate
open Finset Stage8Universal.Bernstein
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3100

theorem peel_row {m k : ℕ} {a : ℕ → ℤ} {v : ℤ}
    (hb : ∀ i, |a i| < 2^2047)
    (h : passes (k+m) ((∑ i ∈ range m, a i*X^i)+X^m*v) = true) :
    passes k v = true ∧ ∀ i < m, 0 ≤ a i := by
  induction m generalizing a with
  | zero =>
    simp only [Nat.add_zero,range_zero,sum_empty,pow_zero,one_mul,zero_add] at h
    exact ⟨h,by intros;omega⟩
  | succ m ih =>
    have e : (∑ i ∈ range (m+1), a i*X^i)+X^(m+1)*v =
        a 0 + X*((∑ i ∈ range m, a (i+1)*X^i)+X^m*v) := by
      rw [sum_range_succ',pow_succ,mul_add,mul_sum]
      simp only [pow_zero,pow_succ,mul_assoc,mul_comm,mul_left_comm]
      ring
    rw [e] at h
    have hh := peel (n := k+m) (abs_lt.mp (hb 0)) h
    obtain ⟨hp,ha⟩ := ih (a := fun i => a (i+1)) (fun i => hb _) hh.2
    refine ⟨hp,?_⟩
    intro i hi
    cases i with
    | zero => exact hh.1
    | succ i => exact ha i (by omega)

theorem peel_matrix {n : ℕ} {a : ℕ → ℕ → ℤ}
    (hb : ∀ i j, |a i j| < 2^2047)
    (h : passes (63*n)
      (∑ j ∈ range n, (∑ i ∈ range 63, a i j * X^i)*Y^j) = true) :
    ∀ i < 63, ∀ j < n, 0 ≤ a i j := by
  induction n generalizing a with
  | zero => intros;omega
  | succ n ih =>
    let v := ∑ j ∈ range n, (∑ i ∈ range 63, a i (j+1)*X^i)*Y^j
    have he : (∑ j ∈ range (n+1), (∑ i ∈ range 63, a i j * X^i)*Y^j) =
        (∑ i ∈ range 63, a i 0 * X^i)+X^63*v := by
      rw [sum_range_succ',pow_zero,mul_one,add_comm]
      unfold v
      rw [show X^63 = Y by decide +kernel,mul_sum]
      simp only [pow_succ,mul_assoc,mul_comm]
    rw [he,Nat.mul_succ] at h
    have hh := peel_row (a := fun i => a i 0) (fun i => hb i 0) h
    intro i hi j hj
    cases j with
    | zero => exact hh.2 i hi
    | succ j => exact ih (a := fun i j => a i (j+1)) (fun i l => hb _ _) hh.1 i hi j (by omega)

theorem pos_weight {n i : ℕ} (hi : i ≤ n) : 0 < weight n i := by
  unfold weight
  exact_mod_cast Nat.choose_pos hi

theorem six {z C : ℤ} {f : ℝ → ℝ → ℝ} (r : Represents 5 0 z C f)
    (hb : C < 2^2047) (h : passes 6 z = true) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ f x 0 := by
  obtain ⟨a,ha,hz,hf⟩ := decompose r
  simp only [Nat.zero_add,sum_range_one,pow_zero,mul_one] at hz
  have hh := peel_row (m := 6) (k := 0) (v := 0) (a := fun i => a i 0)
    (fun i => (ha _ _).trans_lt hb) (by simpa only [mul_zero,add_zero,hz] using h)
  rw [hf,of_expansion]
  refine sum_nonneg fun ⟨i,j⟩ hij => ?_
  have hi := mem_range.mp (mem_product.mp hij).1
  have hj := mem_range.mp (mem_product.mp hij).2
  obtain rfl : j = 0 := by omega
  have ht := hh.2 i hi
  have := sub_nonneg.mpr hx.2
  have := hx.1
  dsimp only [φ]
  positivity

end Stage8Universal.D512.Candidate
