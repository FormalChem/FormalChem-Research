import Stage8Universal.Analytic.Axis
import Stage8Universal.Core.AxisWeights
import Stage8Universal.Analytic.Contraction

namespace Stage8Universal.D128.Basis.AxisCheck
open Stage8Universal.Core Contraction Finset Bernstein
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem pack_front (n : ℕ) (f : ℕ → ℤ) :
    pack (vec n f) = forward 216 n (fun i => bias (f i)) := by
  induction n generalizing f with
  | zero => simp [vec,pack,forward]
  | succ n ih =>
    have hv : vec (n+1) f = f 0 :: vec n (fun i => f (i+1)) := by
      simp [vec,List.range_succ_eq_map,Function.comp_def]
    rw [hv, show pack (f 0 :: vec n (fun i => f (i+1))) =
        bias (f 0) + (pack (vec n (fun i => f (i+1))) <<< (216:ℕ)) by rfl,
      ih,Nat.shiftLeft_eq]
    unfold forward
    rw [sum_range_succ',sum_mul]
    simp only [pow_zero,mul_one,pow_succ,mul_assoc]
    exact add_comm _ _

private theorem pack_back (n : ℕ) (f : ℕ → ℤ) :
    pack (vec n f).reverse = backward 216 n (fun i => bias (f i)) := by
  induction n with
  | zero => simp [vec,pack,backward]
  | succ n ih =>
    have hv : (vec (n+1) f).reverse = f n :: (vec n f).reverse := by
      simp [vec,List.range_succ]
    rw [hv,show pack (f n :: (vec n f).reverse) =
        bias (f n) + (pack (vec n f).reverse <<< (216:ℕ)) by rfl,ih,Nat.shiftLeft_eq]
    unfold backward
    rw [sum_range_succ,sum_mul,add_comm]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n-i = n-1-i+1 by omega, pow_succ (2^216:ℕ) (n-1-i), mul_assoc]

theorem bounded_le {f : ℕ → ℤ} {n m i : ℕ} (h : bounded f n m = true) (hi : i < n) :
    |f i| ≤ (m:ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast (of_decide_eq_true (every_of_lt h hi) : (f i).natAbs ≤ m)

private theorem bias_ok {a : ℤ} (ha : |a| ≤ 2^97) :
    bias a ≤ 2^98 ∧ (bias a:ℤ) = a + 2^97 := by
  unfold bias
  rw [abs_le] at ha
  omega

private theorem dot_eq (f : ℕ → ℤ) (p : ℕ)
    (hf : ∀ k < 61, |f k| ≤ 2^97) (hp : ∀ k < 61, |bern p k| ≤ 2^97) :
    dot (taylor f) (weights p) = (∑ k ∈ range 61, f k*bern p k) / 2^115 := by
  have sm (g : ℕ → ℤ) : (vec 61 g).sum = ∑ i ∈ range 61, g i := by
    rw [vec, ← List.sum_toFinset g List.nodup_range,List.toFinset_range]
  simp only [dot,taylor,weights,pack_front,pack_back,sm]
  rw [middle_eq (by decide +kernel) (fun i hi => (bias_ok (hf i hi)).1)
    (fun i hi => (bias_ok (hp i hi)).1) (by decide +kernel)]
  congr 1
  rw [sub_eq_iff_eq_add, Nat.cast_sum]
  have h : ∑ i ∈ range 61, ((bias (f i) * bias (bern p i) : ℕ):ℤ) =
      ∑ i ∈ range 61, (f i * bern p i + f i * 2^97 + bern p i * 2^97 + (2:ℤ)^97 * 2^97) := by
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_mul,(bias_ok (hf i (mem_range.mp hi))).2,
      (bias_ok (hp i (mem_range.mp hi))).2]
    ring
  rw [h]
  simp only [sum_add_distrib, ← sum_mul, sum_const,card_range,nsmul_eq_mul]
  ring

theorem projection (f : Table) (k : ℕ) (hf : ∀ i < 61, |f k i| ≤ 2^97) :
    Conversion (f k) (project ws f k) := by
  intro p hp
  have hw := every_of_lt weights_ok (show p < 61 by omega)
  simp only [weightOK,Bool.and_eq_true,beq_iff_eq] at hw
  have hb (j : ℕ) (hj : j < 61) : |bern p j| ≤ 2^97 := by
    exact_mod_cast bounded_le hw.2 hj
  unfold project
  rw [hw.1,Option.getD_some]
  have hd := dot_error 61 79 94 115 58 (f k) (bern p) _ (dot_eq _ _ hf hb) rfl
  rw [abs_sub_comm]
  exact hd.trans (by norm_num)

end Stage8Universal.D128.Basis.AxisCheck
