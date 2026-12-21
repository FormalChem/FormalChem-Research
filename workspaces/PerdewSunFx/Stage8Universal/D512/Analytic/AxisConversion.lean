import Stage8Universal.D512.Analytic.Axis
import Stage8Universal.D512.Core.AxisWeights
import Stage8Universal.Analytic.Contraction

namespace Stage8Universal.D512.Basis.AxisCheck
open Stage8Universal.Core Contraction Finset Stage8Universal.Bernstein Stage8Universal.D512.Bernstein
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

theorem dot_eq (f : ℕ → ℤ) (p : ℕ)
    (hf : ∀ k < 61, |f k| ≤ 2^97) (hp : ∀ k < 61, |bern p k| ≤ 2^97) :
    dot (taylor f) (weights p) = (∑ k ∈ range 61, f k*bern p k) / 2^115 := by
  have sm (g : ℕ → ℤ) : (vec 61 g).sum = ∑ i ∈ range 61, g i := by
    rw [vec, ← List.sum_toFinset g List.nodup_range,List.toFinset_range]
  let A := ∑ i ∈ range 61, f i
  let B := ∑ i ∈ range 61, bern p i
  let S := ∑ i ∈ range 61, f i * bern p i
  have hbA : 0 ≤ A + 61*2^97 := by
    have h : ∑ i ∈ range 61, (-(2^97:ℤ)) ≤ A := by
      apply sum_le_sum
      intro i hi
      exact (abs_le.mp (hf i (mem_range.mp hi))).1
    have h2 : ∑ i ∈ range 61, (-(2^97:ℤ)) = -(61 * (2^97:ℤ)) := by
      simp [sum_const, card_range]
    omega
  have hbB : 0 ≤ B + 61*2^97 := by
    have h : ∑ i ∈ range 61, (-(2^97:ℤ)) ≤ B := by
      apply sum_le_sum
      intro i hi
      exact (abs_le.mp (hp i (mem_range.mp hi))).1
    have h2 : ∑ i ∈ range 61, (-(2^97:ℤ)) = -(61 * (2^97:ℤ)) := by
      simp [sum_const, card_range]
    omega
  have hAcast : (((A + 61*2^97).toNat : ℕ) : ℤ) = A + 61*2^97 := Int.toNat_of_nonneg hbA
  have hBcast : (((B + 61*2^97).toNat : ℕ) : ℤ) = B + 61*2^97 := Int.toNat_of_nonneg hbB
  let V := pack (vec 61 f)
  let W := pack (vec 61 (bern p)).reverse
  let X := middle 216 61 V W + 61 * 2^194
  let Y := 2^97 * (((A + 61*2^97).toNat) + ((B + 61*2^97).toNat))
  have hmid : (middle 216 61 V W : ℤ) =
      S + 2^97 * (A + B) + 61 * ((2:ℤ)^97 * 2^97) := by
    have hv : V = forward 216 61 (fun i => bias (f i)) := pack_front 61 f
    have hw : W = backward 216 61 (fun i => bias (bern p i)) := pack_back 61 (bern p)
    rw [show middle 216 61 V W = middle 216 61 (forward 216 61 (fun i => bias (f i)))
      (backward 216 61 (fun i => bias (bern p i))) by rw [hv,hw]]
    rw [middle_eq (by decide +kernel) (fun i hi => (bias_ok (hf i hi)).1)
      (fun i hi => (bias_ok (hp i hi)).1) (by decide +kernel)]
    rw [Nat.cast_sum]
    have hterm : ∀ i ∈ range 61,
        ((bias (f i) * bias (bern p i) : ℕ) : ℤ) =
        (f i * bern p i + f i * 2^97 + bern p i * 2^97 + (2:ℤ)^97 * 2^97) := by
      intro i hi
      rw [Nat.cast_mul, (bias_ok (hf i (mem_range.mp hi))).2,
        (bias_ok (hp i (mem_range.mp hi))).2]
      ring
    rw [sum_congr rfl hterm]
    simp only [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
    unfold A B S
    ring
  have hX : (X : ℤ) = S + 2^97 * (A + B) + 122 * ((2:ℤ)^97 * 2^97) := by
    unfold X
    rw [Nat.cast_add, hmid]
    push_cast
    ring
  have hY : (Y : ℤ) = 2^97 * (A + B) + 122 * ((2:ℤ)^97 * 2^97) := by
    unfold Y
    rw [Nat.cast_mul, Nat.cast_add, hAcast, hBcast]
    ring
  have hXY : (X : ℤ) - (Y : ℤ) = S := by rw [hX,hY]; ring
  unfold dot dotParts taylor weights
  simp only [sm]
  by_cases hle : Y ≤ X
  · have hS : 0 ≤ S := by
      have h : (X : ℤ) - (Y : ℤ) = S := hXY
      exact_mod_cast (by omega : (0:ℤ) ≤ S)
    rw [ite_eq_left hle]
    have hsub : X - Y = S.toNat := by
      have hc : ((X - Y : ℕ) : ℤ) = S := by rw [Nat.cast_sub hle, hXY]
      have hc2 : ((X - Y : ℕ) : ℤ) = (S.toNat : ℤ) :=
        hc.trans (Int.toNat_of_nonneg hS).symm
      exact_mod_cast hc2
    rw [hsub, Nat.shiftRight_eq_div_pow]
    have hden : (2^115 : ℤ) = ((2^115 : ℕ) : ℤ) := by norm_cast
    have hSc : S = ((S.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hS).symm
    have h1 : S / 2^115 = ((S.toNat : ℕ) : ℤ) / ((2^115 : ℕ) : ℤ) :=
      congrArg₂ (fun x y : ℤ => x / y) hSc hden
    have hR : S / 2^115 = ((S.toNat / 2^115 : ℕ) : ℤ) :=
      h1.trans (Int.natCast_ediv _ _).symm
    rw [hR]
    simp
  · have hlt' : X < Y := by
      have hgt : (X : ℤ) < (Y : ℤ) := by
        have hYle : ¬ (Y:ℤ) ≤ (X:ℤ) := by
          intro h; exact hle (by exact_mod_cast h)
        omega
      exact_mod_cast hgt
    have hS : S < 0 := by
      have hgt : (X : ℤ) < (Y : ℤ) := by exact_mod_cast hlt'
      omega
    rw [ite_eq_right hle]
    have hdiff : Y - X = (-S).toNat := by
      have hc : ((Y - X : ℕ) : ℤ) = -S := by
        rw [Nat.cast_sub hlt'.le]; omega
      have hcast : ((-S).toNat : ℤ) = -S := Int.toNat_of_nonneg (by omega : 0 ≤ -S)
      have hc2 : ((Y - X : ℕ) : ℤ) = ((-S).toNat : ℤ) := hc.trans hcast.symm
      exact_mod_cast hc2
    rw [hdiff, Nat.shiftRight_eq_div_pow]
    have hnpos : 0 < (-S).toNat := by omega
    have hneg : S = Int.negSucc ((-S).toNat - 1) := by
      have hcast : ((-S).toNat : ℤ) = -S := Int.toNat_of_nonneg (by omega)
      have hsub : ((-S).toNat - 1 : ℕ) + 1 = (-S).toNat := by omega
      rw [Int.negSucc_eq]
      have hc : ((↑((-S).toNat - 1) : ℤ) + 1) = ((-S).toNat : ℤ) := by exact_mod_cast hsub
      rw [hc, hcast]
      ring
    have hR : S / 2^115 = -(((((-S).toNat - 1) / 2^115) + 1 : ℕ) : ℤ) := by
      have hdiv := Int.negSucc_ediv_ofNat_succ (a := (-S).toNat - 1) (b := 2^115 - 1)
      have hb : (2^115 - 1 : ℕ).succ = 2^115 := by decide +kernel
      have h2 : (2^115 : ℤ) = ↑((2^115 - 1 : ℕ) + 1) := by
        rw [show (2^115 - 1 : ℕ) + 1 = 2^115 by decide +kernel]; rfl
      calc S / 2^115 = S / ↑((2^115 - 1 : ℕ) + 1) := by rw [← h2]
        _ = Int.negSucc ((-S).toNat - 1) / ↑((2^115 - 1 : ℕ) + 1) :=
            congrArg (fun x : ℤ => x / ↑((2^115 - 1 : ℕ) + 1)) hneg
        _ = Int.negSucc (((-S).toNat - 1) / (2^115 - 1).succ) := hdiv
        _ = Int.negSucc (((-S).toNat - 1) / 2^115) := by rw [hb]
        _ = -(((((-S).toNat - 1) / 2^115) + 1 : ℕ) : ℤ) := by
            rw [Int.negSucc_eq]; push_cast; ring
    rw [hR]
    simp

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

theorem projection_le (f : Table) (k : ℕ) (hf : ∀ i < 61, |f k i| ≤ 2^97) :
    ∀ p ≤ 60, |(project ws f k p : ℝ)/2^58 -
      ∑ i ∈ Finset.range 61, (f k i:ℝ)/2^79 * ((bern p i:ℝ)/2^94)| ≤ 1/2^58 := by
  intro p hp
  have hw := every_of_lt weights_ok (show p < 61 by omega)
  simp only [weightOK,Bool.and_eq_true,beq_iff_eq] at hw
  have hb (j : ℕ) (hj : j < 61) : |bern p j| ≤ 2^97 := by
    exact_mod_cast bounded_le hw.2 hj
  unfold project
  rw [hw.1,Option.getD_some]
  have hd := dot_error 61 79 94 115 58 (f k) (bern p) _ (dot_eq _ _ hf hb) rfl
  rw [abs_sub_comm]
  exact hd

end Stage8Universal.D512.Basis.AxisCheck
