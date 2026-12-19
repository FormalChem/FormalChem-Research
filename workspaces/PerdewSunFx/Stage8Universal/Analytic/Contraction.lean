import Mathlib
import Stage8Universal.Core.Contraction

namespace Stage8Universal.Core.Contraction
open Finset
set_option maxHeartbeats 1200000

/-- Extract a coefficient from the evaluation of a polynomial of naturals
    when no coefficient can carry into the following one. -/
theorem extract {b k n : ℕ} (f : ℕ → ℕ) (hk : k < n) (hf : ∀ j < n, f j < b) :
    ((∑ i ∈ range n, f i * b^i) / b^k) % b = f k := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hf k hk)
  have hl (j : ℕ) (hj : j ≤ n) : (∑ i ∈ range j, f i * b^i) < b^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, pow_succ]
      have hl' := ih (by omega)
      have h := Nat.mul_le_mul_left (b^j) (hf j hj)
      rw [Nat.mul_succ] at h
      rw [Nat.mul_comm (f j)]
      omega
  let t := ∑ i ∈ range (n-(k+1)), f (k+1+i) * b^i
  have he : (∑ i ∈ range n, f i * b^i) =
      (∑ i ∈ range k, f i * b^i) + b^k*(f k + b*t) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, sum_range_add, sum_range_succ]
    rw [mul_add, ← add_assoc, Nat.mul_comm (b^k) (f k)]
    congr 1
    unfold t
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_succ]
    ring
  rw [he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (hl k hk.le),
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf k hk)]

def forward (w n : ℕ) (a : ℕ → ℕ) := ∑ i ∈ range n, a i * ((2:ℕ)^w)^i
def backward (w n : ℕ) (a : ℕ → ℕ) := ∑ i ∈ range n, a i * ((2:ℕ)^w)^(n-1-i)

theorem middle_eq {w n A B : ℕ} {x y : ℕ → ℕ}
    (hn : 0 < n) (hx : ∀ i < n, x i ≤ A) (hy : ∀ j < n, y j ≤ B)
    (hsize : n*n*(A*B) < 2^w) :
    middle w n (forward w n x) (backward w n y) = ∑ i ∈ range n, x i * y i := by
  let f (k : ℕ) := ∑ i ∈ range n, ∑ j ∈ range n,
    if i + (n-1-j) = k then x i * y j else 0
  have bound (k : ℕ) (_ : k < 2*n) : f k < 2^w := by
    apply lt_of_le_of_lt _ hsize
    rw [mul_assoc]
    unfold f
    apply sum_le_card_nsmul _ _ (n*(A*B)) ?_ |>.trans
    · simp
    intro i hi
    apply sum_le_card_nsmul _ _ (A*B) ?_ |>.trans
    · simp
    intro j hj
    split
    · exact Nat.mul_le_mul (hx i (mem_range.mp hi)) (hy j (mem_range.mp hj))
    · omega
  have eq : forward w n x * backward w n y = ∑ k ∈ range (2*n), f k * ((2:ℕ)^w)^k := by
    unfold forward backward f
    simp only [sum_mul]
    rw [sum_comm (s := range (2*n))]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm (s := range (2*n)), mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hi
    have := mem_range.mp hj
    have h : i+(n-1-j) ∈ range (2*n) := mem_range.mpr (by omega)
    simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left h, pow_add]
    ring
  change (((forward w n x * backward w n y) >>> (w*(n-1))) &&& (2^w-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, eq,
    extract f (by omega) bound]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [sum_eq_single_of_mem i hi]
  · rw [ite_eq_left (by omega)]
  · intro j hj hji
    have := mem_range.mp hj
    rw [ite_eq_right (by omega)]

/-- Correction for the two offsets, including the constant cross term.
    Keeping the sum of the corrections explicit permits an asymmetric split. -/
theorem entry_eq {w n A B s p q : ℕ} {x y : ℕ → ℕ} {a b : ℕ → ℤ} {u v : ℤ}
    (hn : 0 < n) (hx : ∀ i < n, x i ≤ A) (hy : ∀ j < n, y j ≤ B)
    (hsize : n*n*(A*B) < 2^w)
    (ha : ∀ i < n, (x i : ℤ) = a i + u) (hb : ∀ i < n, (y i : ℤ) = b i + v)
    (hc : (p:ℤ) + q = ∑ i ∈ range n, (a i*v + b i*u + u*v))
    (hl : -(2:ℤ)^(s+63) ≤ ∑ i ∈ range n, a i*b i) :
    (entry w n s (forward w n x) p (backward w n y) q : ℤ) - 2^63 =
      (∑ i ∈ range n, a i*b i) / (2:ℤ)^s := by
  have eq : ((∑ i ∈ range n, x i * y i : ℕ):ℤ) =
      (∑ i ∈ range n, a i*b i) + ((p:ℤ)+q) := by
    rw [hc, ← sum_add_distrib, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_mul, ha _ (mem_range.mp hi), hb _ (mem_range.mp hi)]
    ring
  have h : p+q ≤ (∑ i ∈ range n, x i*y i) + 2^(s+63) := by
    rw [← Int.ofNat_le, Int.natCast_add, Int.natCast_add, Int.natCast_pow, Nat.cast_ofNat]
    linarith only [hl,eq]
  unfold entry
  dsimp only
  rw [middle_eq hn hx hy hsize]
  change (((((∑ i ∈ range n, x i*y i) + 2^(s+63) - (p+q)) >>> s : ℕ):ℤ) - (2:ℤ)^63) = _
  rw [Nat.shiftRight_eq_div_pow,
    Int.natCast_ediv, Int.natCast_sub h, Nat.cast_add, Nat.cast_add, eq,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add, add_right_comm,
    add_sub_cancel_right, mul_comm ((2:ℤ)^s), Int.add_mul_ediv_right _ _ (by positivity)]
  ring

/-- Give each row a distinct least significant digit. The two extra
    positions meet zero digits in the opposite operand. -/
def padded (n l r : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then l else if i = n+1 then r else f (i-1)

theorem pad_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (n+2), f i) = f 0 + (∑ i ∈ range n, f (i+1)) + f (n+1) := by
  rw [sum_range_succ, sum_range_succ', add_comm _ (f 0)]

theorem padded_forward (w n l : ℕ) (x : ℕ → ℕ) :
    forward w (n+2) (padded n l 0 x) = l + 2^w * forward w n x := by
  unfold forward
  rw [pad_sum]
  simp only [padded, ↓reduceIte, pow_zero, mul_one, Nat.succ_ne_zero, zero_mul,
    add_zero, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [ite_eq_right (by omega), Nat.add_sub_cancel, pow_succ]
  ring

theorem padded_backward (w n r : ℕ) (y : ℕ → ℕ) :
    backward w (n+2) (padded n 0 r y) = r + 2^w * backward w n y := by
  unfold backward
  rw [pad_sum]
  rw [show n+2-1-(n+1) = 0 by omega]
  simp only [padded, ↓reduceIte, Nat.succ_ne_zero, zero_mul,
    zero_add, Finset.mul_sum, Nat.add_sub_cancel, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [ite_eq_right (by omega), show n+2-1-(j+1) = (n-1-j)+1 by omega, pow_succ]
  ring

theorem padded_middle {w n A B l r : ℕ} {x y : ℕ → ℕ}
    (hl : l ≤ A) (hr : r ≤ B) (hx : ∀ i < n, x i ≤ A) (hy : ∀ j < n, y j ≤ B)
    (hsize : (n+2)*(n+2)*(A*B) < 2^w) :
    middle w (n+2) (l + 2^w * forward w n x) (r + 2^w * backward w n y) =
      ∑ i ∈ range n, x i * y i := by
  have h1 (i : ℕ) (hi : i < n+2) : padded n l 0 x i ≤ A := by
    unfold padded; split_ifs <;> first | omega | exact hx _ (by omega)
  have h2 (i : ℕ) (hi : i < n+2) : padded n 0 r y i ≤ B := by
    unfold padded; split_ifs <;> first | omega | exact hy _ (by omega)
  rw [← padded_forward, ← padded_backward, middle_eq (by omega) h1 h2 hsize, pad_sum]
  simp only [padded, ↓reduceIte, Nat.succ_ne_zero, zero_mul, mul_zero,
    zero_add, add_zero, Nat.add_sub_cancel]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp [show i ≠ n by omega]

end Stage8Universal.Core.Contraction
