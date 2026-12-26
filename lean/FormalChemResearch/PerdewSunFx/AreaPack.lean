module

public import FormalChemResearch.PerdewSunFx.BiForm


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    rw [bin,ih,mul_comm,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

theorem horner_sum (m : ℕ) (f : ℕ → ℤ) (z : ℤ) (g : ℕ → ℕ)
    (h₀ : g 0 = 0)
    (hs : ∀ k < m+1, (g (k+1):ℤ) = f (m-k) + z*(g k:ℤ)) :
    (g (m+1):ℤ) = ∑ j ∈ range (m+1), f j * z^j := by
  have H (n l : ℕ) (hl : l+n=m+1) : (g n:ℤ) = ∑ j ∈ range n, f (l+j)*z^j := by
    induction n generalizing l with
    | zero => simp [h₀]
    | succ n ih =>
      rw [hs _ (by omega),ih (l+1) (by omega),sum_range_succ',mul_sum,
        show m-n=l by omega,add_zero,pow_zero,mul_one,add_comm]
      refine congrArg (· + f l) (sum_congr rfl fun k _ => ?_)
      rw [show l+1+k=l+(k+1) by omega,pow_succ]
      ring
  simpa using H (m+1) 0 (by omega)

theorem row_eq (w : ℕ) :
    (rowPack w 62:ℤ) = ∑ j ∈ range 62, (read64 w j:ℤ) * (61:ℕ).choose j * Y^j := by
  apply horner_sum 61 (fun j => (read64 w j:ℤ)*(61:ℕ).choose j) Y (rowPack w) rfl
  intro j _
  rw [rowPack,Nat.add_eq,Nat.mul_eq,bin_eq]
  change (↑(read64 w (61-j)*Nat.choose 61 (61-j)+(rowPack w j <<< bits)):ℤ) = _
  rw [Nat.shiftLeft_eq]
  push_cast
  unfold Y
  ring

theorem area_eq (w : ℕ) :
    (areaPack w 63:ℤ) = ∑ i ∈ range 63, ∑ j ∈ range 62,
      ((read64 w (62*i+j):ℤ) * Nat.choose 62 i * Nat.choose 61 j) * X^i * Y^j := by
  let f (i : ℕ) := (rowPack (w >>> (64*(62*i))) 62:ℤ)*Nat.choose 62 i
  have h (k : ℕ) (_ : k < 62+1) : (areaPack w (k+1):ℤ) = f (62-k)+X*areaPack w k := by
    rw [areaPack,Nat.add_eq,Nat.mul_eq,bin_eq]
    change (↑(rowPack (w >>> (64*(62*(62-k)))) 62*Nat.choose 62 (62-k)+
      (areaPack w k <<< (bits*70))):ℤ) = _
    rw [Nat.shiftLeft_eq]
    push_cast
    unfold X f
    rw [mul_comm bits 70]
    ring
  rw [horner_sum 62 f X (areaPack w) rfl h]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  rw [row_eq,sum_mul,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [drop_read]
  ring

theorem binomial_weights (n : ℕ) (t : ℤ) :
    (1+t)^n = ∑ i ∈ range (n+1), (Nat.choose n i:ℤ)*t^i := by
  rw [add_comm,add_pow]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem packed_eq (w : ℕ) :
    packed w = ∑ i ∈ range 63, ∑ j ∈ range 62,
      (at64 w i j * Nat.choose 62 i * Nat.choose 61 j)*X^i*Y^j := by
  rw [packed,area_eq,binomial_weights,binomial_weights,mul_assoc ((2:ℤ)^62),sum_mul_sum,mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold at64; ring

end Replay

end FormalChemResearch.PerdewSunFx.D128
