import Stage7CClosure.AdaptivePacking
import Stage7CClosure.GeneralTranslate

noncomputable section
namespace Stage7C.Adaptive.Packed
open Signed Factored
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem nat_total (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Fin.sum_univ_castSucc,ih]
    rfl

def low (x y : ℕ → ℕ) (i j : Fin 70) :=
  if i < j then x i.val * y j.val * base^(i.val + (69-j.val)) else 0

def high (x y : ℕ → ℕ) (i j : Fin 70) :=
  if j < i then x i.val * y j.val * base^(i.val-j.val-1) else 0

theorem split_term (x y : ℕ → ℕ) (i j : Fin 70) :
    x i.val * base^i.val * (y j.val * base^(69-j.val)) =
    low x y i j + ((if i = j then x i.val * y j.val else 0) + high x y i j * base)*base^69 := by
  rw [mul_mul_mul_comm,← pow_add]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [low,high,h,h.ne,h.not_gt]
  · simp [low,high,show i.val+(69-i.val) = 69 by omega]
  · rw [show i.val+(69-j.val) = i.val-j.val-1+1+69 by omega,pow_add,pow_succ]
    simp only [low,high,h,h.ne',h.not_gt,↓reduceIte,zero_add]
    ring

theorem split_total (x y : ℕ → ℕ) :
    left x * right y =
      (∑ i, ∑ j, low x y i j) + ((∑ i : Fin 70, x i.val * y i.val) +
       (∑ i, ∑ j, high x y i j)*base)*base^69 := by
  rw [left,right,nat_total,nat_total,Finset.sum_mul]
  simp_rw [Finset.mul_sum,split_term]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem base_pos : 0 < base := by decide +kernel

theorem convolution {x y : ℕ → ℕ} (hx : ∀ i : Fin 70, x i.val ≤ width)
    (hy : ∀ i : Fin 70, y i.val ≤ width) :
    product (left x) (right y) = ∑ i : Fin 70, (x i.val : ℤ) * (y i.val : ℤ) := by
  have hb : 70*70*(width*width) < base := by decide +kernel
  have hs : (∑ i : Fin 70, x i.val*y i.val) < base := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hx i) (hy i)) ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    decide +kernel
  have hl : (∑ i, ∑ j, low x y i j) < base^69 := by
    have h (i j : Fin 70) : low x y i j ≤ width * width * base^68 := by
      rw [low]
      split
      · exact Nat.mul_le_mul (Nat.mul_le_mul (hx i) (hy j)) (Nat.pow_le_pow_right base_pos (by omega))
      · exact Nat.zero_le _
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j) ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc]
    rw [pow_succ' base 68]
    exact Nat.mul_lt_mul_of_pos_right (by rw [← mul_assoc] at hb; exact hb) (pow_pos base_pos _)
  rw [product,split_total,Nat.add_mul_div_right _ _ (pow_pos base_pos _),Nat.div_eq_of_lt hl,
    zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hs, Nat.cast_sum]
  simp only [Nat.cast_mul]

end Stage7C.Adaptive.Packed
