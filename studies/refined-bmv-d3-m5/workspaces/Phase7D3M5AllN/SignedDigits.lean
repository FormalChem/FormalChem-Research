import Mask

namespace RefinedBMV.Phase7H.Newton.Code
open Finset
set_option maxHeartbeats 1500000


def signed (B bias x : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℤ :=
  (digit B x i : ℤ) - ↑(bias * p i)

/-- Reading the balanced digits is valid even when individual terms in the
uncarried expansion have opposite signs. A zero bit in the pattern forces
the corresponding coefficient to vanish. -/
theorem decode {bits bias n h x : ℕ} {f : ℕ → ℝ} {z : ℤ} {v : ℝ}
    (l : Expansion (2^bits) f n h z v) (bh : h < bias) (bb : 4*bias ≤ 2^bits)
    (p : ℕ → ℕ) (hp : ∀ i, p i ≤ 1)
    (he : z + ↑(bias * pack (2^bits) n p) = (x:ℤ))
    (hm : x &&& ((2*bias-1) * pack (2^bits) n p) = x) :
    v = ∑ i ∈ range n, (signed (2^bits) bias x p i : ℝ) * f i ∧
      ∀ i < n, p i = 0 → signed (2^bits) bias x p i = 0 := by
  have hb : 0 < 2^bits := by positivity
  induction n generalizing f x p z v with
  | zero => simp [l.empty]
  | succ n ih =>
    obtain ⟨c,q,t,hc,eq,ev,ht⟩ := l.pop
    let tail := fun i => p (i+1)
    let B := 2^bits
    have hp0 := hp 0
    have hk : (2*bias-1)*p 0 < 2^bits := by
      rcases show p 0 = 0 ∨ p 0 = 1 by omega with e|e <;> simp [e]; omega
    rw [pack, Nat.mul_add, Nat.mul_left_comm (2*bias-1) (2^bits)] at hm
    have hu := congrArg (· / 2^bits) hm
    have hl := congrArg (· % 2^bits) hm
    simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hk,
      Nat.zero_add] at hu
    simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk] at hl
    have h0 : x % B ≤ (2*bias-1)*p 0 := hl ▸ Nat.and_le_right (n:=x%2^bits)
    have hp' : bias * p 0 ≤ bias := by rcases show p 0 = 0 ∨ p 0 = 1 by omega with e|e <;> simp [e]
    have hk' : (2*bias-1)*p 0 ≤ 2*bias-1 := by rcases show p 0 = 0 ∨ p 0 = 1 by omega with e|e <;> simp [e]
    have hx : ((x%B:ℕ):ℤ) + B * (↑(x/B):ℤ) = x := by exact_mod_cast Nat.mod_add_div x B
    have e : (B:ℤ) * ((↑(x/B):ℤ) - (q + ↑(bias * pack B n tail))) =
        c + ↑(bias*p 0) - ↑(x%B) := by
      rw [eq, pack, Nat.mul_add, Nat.mul_left_comm bias (2^bits), Nat.cast_add,
        Nat.cast_mul (2^bits)] at he
      change c + (B:ℤ) * q + (↑(bias*p 0) + (B:ℤ) * ↑(bias * pack B n tail)) = x at he
      rw [mul_sub, mul_add]
      linarith only [he, hx]
    have et : q + ↑(bias * pack B n tail) = (↑(x/B):ℤ) := by
      by_contra hn
      have hh := congrArg Int.natAbs e
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hh
      have := Nat.le_mul_of_pos_right B (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))
      change 4*bias ≤ B at bb
      omega
    rw [et, sub_self, mul_zero] at e
    have ec : signed (2^bits) bias x p 0 = c := by
      simp only [signed, digit, pow_zero, Nat.div_one]
      change (↑(x%B):ℤ) - ↑(bias*p 0) = c
      omega
    have shift (i : ℕ) : signed B bias x p (i+1) = signed B bias (x/B) tail i := by
      simp only [signed, digit, pow_succ' B, Nat.div_div_eq_div_mul, tail]
    obtain ⟨ht',hz⟩ := ih ht tail (fun i => hp (i+1)) et hu
    constructor
    · rw [sum_range_succ', ev, ht', ec, add_comm]
      exact congrArg (· + (c:ℝ)*f 0) (sum_congr rfl fun i _ => by rw [shift])
    intro i hi hpi
    cases i with
    | zero =>
      rw [hpi, mul_zero] at h0
      have : x % 2^bits = 0 := Nat.eq_zero_of_le_zero h0
      simp [signed, digit, hpi, this]
    | succ i => rw [shift]; exact hz i (by omega) hpi

theorem pack_join (B m n : ℕ) (a : ℕ → ℕ) :
    pack B (m+n) a = pack B m a + B^m * pack B n (fun i => a (i+m)) := by
  induction m generalizing a with
  | zero => simp [pack]
  | succ m ih =>
    rw [Nat.succ_add, pack, pack, ih, pow_succ']
    simp only [Nat.add_succ]
    ring

theorem pack_product (B m n : ℕ) (hm : 0 < m) (a b : ℕ → ℕ) :
    pack B m a * pack (B^m) n b =
      pack B (m*n) (fun i => a (i%m) * b (i/m)) := by
  induction n generalizing b with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.mul_succ, Nat.add_comm (m*n), pack_join, Nat.mul_add,
      Nat.mul_left_comm (pack B m a) (B^m), ih, Nat.mul_comm _ (b 0), pack_mul]
    have aux (k : ℕ) (f g : ℕ → ℕ) (e : ∀ i < k, f i = g i) :
        pack B k f = pack B k g := by
      induction k generalizing f g with
      | zero => rfl
      | succ k h =>
        rw [pack, pack, e 0 (by omega), h _ (fun i => g (i+1)) (fun i hi => e _ (by omega))]
    congr 1
    · apply aux; intro i hi; rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.mul_comm]
    · simp [Nat.add_div_right _ hm]

end RefinedBMV.Phase7H.Newton.Code
