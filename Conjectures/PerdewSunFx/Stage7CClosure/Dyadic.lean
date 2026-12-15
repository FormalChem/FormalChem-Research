import Stage7CClosure.TailData
import Stage7CClosure.Coordinates
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace Stage7C.Dyad

def val (n : ℕ) : ℝ := (n : ℝ) / D

theorem dpos : 0 < (D : ℝ) := by unfold D; positivity

theorem nn (n : ℕ) : 0 ≤ val n := div_nonneg (Nat.cast_nonneg _) dpos.le

def Up (x : ℝ) (n : ℕ) : Prop := 0 ≤ x ∧ x ≤ val n
def Lo (x : ℝ) (n : ℕ) : Prop := val n ≤ x

variable {a b : ℕ} {x y : ℝ}

theorem Lo.nonneg (h : Lo x a) : 0 ≤ x := (nn a).trans h

theorem up_spec (a b : ℕ) (hb : 0 < (b : ℝ)) : (a : ℝ) ≤ (up a b : ℝ) * b := by
  exact_mod_cast (Nat.lt_div_mul_add (a := a) (Nat.cast_pos.mp hb : 0 < b)).le.trans_eq
    (show a/b*b + b = up a b * b by rw [up, Nat.add_mul, one_mul])

theorem down_spec (a b : ℕ) : ((a / b : ℕ) : ℝ) * b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

theorem Up.add (hx : Up x a) (hy : Up y b) : Up (x+y) (a+b) := by
  refine ⟨add_nonneg hx.1 hy.1, (add_le_add hx.2 hy.2).trans_eq ?_⟩
  rw [val, val, val, Nat.cast_add, add_div]

theorem Lo.add (hx : Lo x a) (hy : Lo y b) : Lo (x+y) (a+b) := by
  unfold Lo
  rw [val, Nat.cast_add, add_div]
  exact add_le_add hx hy

theorem Up.mul (hx : Up x a) (hy : Up y b) : Up (x*y) (mul a b) := by
  refine ⟨mul_nonneg hx.1 hy.1, (mul_le_mul hx.2 hy.2 hy.1 (nn a)).trans ?_⟩
  have h := up_spec (a*b) D dpos
  rw [Nat.cast_mul] at h
  rw [val, val, val, div_mul_div_comm, ← div_div, Dyad.mul]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ dpos).mpr h) dpos.le

theorem Lo.mul (hx : Lo x a) (hy : Lo y b) : Lo (x*y) (lowMul a b) := by
  refine le_trans ?_ (mul_le_mul hx hy (nn b) hx.nonneg)
  have h := down_spec (a*b) D
  rw [Nat.cast_mul] at h
  rw [val, val, val, div_mul_div_comm, ← div_div, lowMul]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ dpos).mpr h) dpos.le

theorem Up.div (hx : Up x a) (hy : Lo y b) (hb : 0 < val b) : Up (x/y) (div a b) := by
  refine ⟨div_nonneg hx.1 hy.nonneg, (div_le_div₀ (nn a) hx.2 hb hy).trans ?_⟩
  have hb' : 0 < (b : ℝ) := (div_pos_iff_of_pos_right dpos).mp hb
  have h := up_spec (a*D) b hb'
  rw [Nat.cast_mul] at h
  rw [val, val, div_div_div_cancel_right₀ dpos.ne', val, Dyad.div, div_le_div_iff₀ hb' dpos]
  exact h

theorem Lo.div (hx : Lo x a) (hy : Up y b) (hy' : 0 < y) : Lo (x/y) (lowDiv a b) := by
  refine le_trans ?_ (div_le_div₀ hx.nonneg hx hy' hy.2)
  have hb : 0 < (b : ℝ) := (div_pos_iff_of_pos_right dpos).mp (hy'.trans_le hy.2)
  have h := down_spec (a*D) b
  rw [Nat.cast_mul] at h
  rw [val, val, val, div_div_div_cancel_right₀ dpos.ne', lowDiv, div_le_div_iff₀ dpos hb]
  exact h

theorem Up.two (hx : Up x a) : Up (x^2) (Dyad.mul a a) := by rw [sq]; exact hx.mul hx
theorem Lo.two (hx : Lo x a) : Lo (x^2) (lowMul a a) := by rw [sq]; exact hx.mul hx

theorem Up.three (hx : Up x a) : Up (x^3) (Dyad.mul (Dyad.mul a a) a) := by
  rw [pow_succ]; exact hx.two.mul hx

theorem Up.min (hx : Up x a) (hy : Up y b) : Up (min x y) (min a b) := by
  refine ⟨le_min hx.1 hy.1, (min_le_min hx.2 hy.2).trans_eq ?_⟩
  rw [val, val, val, Nat.cast_min, min_div_div_right dpos.le]

theorem Lo.min (hx : Lo x a) (hy : Lo y b) : Lo (min x y) (min a b) := by
  unfold Lo
  rw [val, Nat.cast_min, ← min_div_div_right dpos.le]
  exact min_le_min hx hy

theorem Up.sum {n : ℕ} {f : Fin n → ℝ} {g : ℕ → ℕ}
    (h : ∀ i, Up (f i) (g i.val)) : Up (∑ i, f i) (total g n) := by
  refine ⟨Finset.sum_nonneg fun i _ => (h i).1, ?_⟩
  rw [val, total_fin, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by simpa only [val, div_eq_mul_inv] using (h i).2

theorem exact_up (n : ℕ) : Up (val n) n := ⟨nn n, le_rfl⟩
theorem exact_lo (n : ℕ) : Lo (val n) n := le_rfl

theorem nat_val (n : ℕ) : val (n*D) = n := by
  rw [val, Nat.cast_mul, mul_div_cancel_right₀ _ dpos.ne']

theorem sq_exp (h : Up (Real.exp (-x)) a) (n : ℕ) :
    Up (Real.exp (-(x * 2^n))) (squares a n) := by
  induction n with
  | zero => simpa [squares] using h
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_two, neg_add, Real.exp_add, squares]
    exact ih.mul ih

set_option exponentiation.threshold 1024

theorem Lo.exp (hx : Lo x a) : Up (Real.exp (-x)) (decay a) := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  unfold decay
  split
  · rename_i h
    have hn : ((260:ℕ) : ℝ) ≤ x := by
      rw [← nat_val]
      exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) dpos.le) hx
    rw [Real.exp_neg, val, Nat.cast_one, one_div]
    apply inv_anti₀ dpos
    calc
      (D:ℝ) ≤ (27/10 : ℝ)^260 := by norm_num [D]
      _ ≤ Real.exp 1 ^ 260 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) _
      _ ≤ Real.exp x := by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr hn
  · let t := val a / 2^160
    have ht : 0 ≤ t := div_nonneg (nn a) (by positivity)
    have h0 : Up (Real.exp (-t)) (up (D*D*2^160) (D*2^160+a)) := by
      refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity : 0 < t+1) (Real.add_one_le_exp t)).trans ?_
      have hd := dpos
      have hu := up_spec (D*D*2^160) (D*2^160+a) (by push_cast; positivity)
      generalize up (D*D*2^160) (D*2^160+a) = q at hu ⊢
      push_cast at hu
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      unfold t val
      field_simp
      linarith only [hu]
    have hs := (sq_exp h0 160).2
    rw [show t * 2^160 = val a by unfold t; field_simp] at hs
    exact (Real.exp_le_exp.mpr (neg_le_neg hx)).trans hs

end Stage7C.Dyad
