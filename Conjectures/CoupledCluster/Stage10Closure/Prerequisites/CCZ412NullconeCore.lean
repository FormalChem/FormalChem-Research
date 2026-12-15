import Mathlib.Algebra.BigOperators.ModEq
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412NullconeCerts
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412GradedJM

namespace W4_CoupledCluster.CCZ412NullconeCore

open W4_CoupledCluster.CCZ412NilpotentOrbits
open W4_CoupledCluster.CCZ412NilpotentOrbits.Certificates
open W4_CoupledCluster.CCZ412CompleteIntersection
open W4_CoupledCluster.CCZ412CoordBridge
open W4_CoupledCluster.CCZ412AGReduction
open W4_CoupledCluster.CCZ412CasimirInvariants
open W4_CoupledCluster.CCZ412E7Lie
open W4_CoupledCluster.CCZ412GradedJM
open Matrix

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
noncomputable section

/- The packed operations only use bounded sums. This ensures that every
   field has the same value as the corresponding scalar operation. -/
private theorem lane_div (w i : ℕ) : lane w i = w / 4096^i % 4096 := by
  change (w >>> (12*i)) % 4096 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; rfl

private theorem lane_sum {n : ℕ} (u v : Fin n → ℕ) (j : ℕ)
    (bound : ∀ s ≤ j, ∑ k, u k * lane (v k) s < 4096) :
    lane (∑ k, u k * v k) j = ∑ k, u k * lane (v k) j := by
  have splitSum (s : ℕ) : (∑ k, u k * (v k / 4096^s)) =
      (∑ k, u k * lane (v k) s) + 4096 * ∑ k, u k * (v k / 4096^(s+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [lane_div, pow_succ, ← Nat.div_div_eq_div_mul]
    nlinarith [congrArg (u k * ·) (Nat.mod_add_div (v k / 4096^s) 4096)]
  have divSum (s : ℕ) (hs : s ≤ j) : (∑ k, u k * v k) / 4096^s =
      ∑ k, u k * (v k / 4096^s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), splitSum,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (bound s (by omega)), Nat.zero_add]
      simp only [pow_succ]
  rw [lane_div, divSum j le_rfl, splitSum j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound j le_rfl)]

private theorem lane_pair (x u y j : ℕ)
    (hb : ∀ s ≤ j, lane x s + u * lane y s < 4096) :
    lane (x + u*y) j = lane x j + u * lane y j := by
  simpa [Fin.sum_univ_two] using lane_sum (![1,u] : Fin 2 → ℕ) ![x,y] j
    (by simpa [Fin.sum_univ_two] using hb)

private theorem lane_and (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  change ((x &&& y) >>> (12*i)) % 2^12 = _
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]; rfl

private theorem lane_land (x y i : ℕ) : lane (Nat.land x y) i = lane x i &&& lane y i :=
  lane_and x y i

private theorem lane_xor (x y i : ℕ) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  change ((x ^^^ y) >>> (12*i)) % 2^12 = _
  rw [Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]; rfl

private theorem lane_ones {n : ℕ} (hn : n = 8 ∨ n = 64 ∨ n = 70) (i : Fin n) :
    lane (ones n) i = 1 := by
  rcases hn with rfl | rfl | rfl <;> revert i <;> decide +kernel

private theorem marker (a t : ℕ) (ha : a < 2048) (ht : t < 2048) :
    2048 &&& (a + (2048-t) ^^^ a + (2047-t)) = if a = t then 2048 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_xor]
  have hbit : Nat.testBit 2048 i = decide (11 = i) := Nat.testBit_two_pow (n := 11)
  by_cases hi : 11 = i
  · subst i
    rw [hbit, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    simp only [show (2:ℕ)^11 = 2048 by decide, decide_true, Bool.true_and]
    split_ifs <;> simp only [hbit, decide_true, Nat.zero_testBit]
    all_goals
      by_cases h₁ : (a + (2048 - t)) / 2048 % 2 = 1 <;>
        by_cases h₂ : (a + (2047 - t)) / 2048 % 2 = 1 <;> simp [h₁, h₂] <;> omega
  · split <;> simp [hbit, hi]

private theorem lane_eqBits {n : ℕ} (hn : n = 64 ∨ n = 70) (x t : ℕ)
    (hx : ∀ i : Fin n, lane x i < 2048) (ht : t < 2048) (i : Fin n) :
    lane (eqBits n x t) i = if lane x i = t then 2048 else 0 := by
  have add (a c : ℕ) (ha : ∀ j : Fin n, lane a j < 2048) (hc : c ≤ 2048) :
      lane (a + c * ones n) i = lane a i + c := by
    rw [lane_pair, lane_ones (.inr hn) i, mul_one]
    intro s hs
    let j : Fin n := ⟨s, lt_of_le_of_lt hs i.isLt⟩
    rw [show lane (ones n) s = 1 from lane_ones (.inr hn) j, mul_one]
    have : lane a s < 2048 := ha j
    omega
  have m := add 0 2048 (by intro j; rw [lane_div]; simp) le_rfl
  simp only [zero_add, show lane 0 i = 0 by rw [lane_div]; simp] at m
  change lane (2048 * ones n &&& (x + (2048-t) * ones n ^^^ x + (2047-t) * ones n)) i = _
  rw [lane_and, lane_xor, m, add x _ hx (by omega), add x _ hx (by omega)]
  exact marker _ _ (hx i) ht

private theorem pack_mod (x n : ℕ) :
    x % 4096^n = ∑ i ∈ Finset.range n, lane x i * 4096^i := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, lane_div, pow_succ, Nat.mod_mul, mul_comm (4096^n)]

private theorem pop_count {n : ℕ} (hn : n = 64 ∨ n = 70) (x t : ℕ)
    (hx : ∀ i : Fin n, lane x i < 2048) (ht : t < 2048) :
    pop n (eqBits n x t) = (Finset.univ.filter fun i : Fin n => lane x i = t).card := by
  let y := eqBits n x t
  change (2 * (y % (1 <<< (12*n)))) % 4095 = _
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  change (2 * (y % 4096^n)) % 4095 = _
  rw [pack_mod, ← Fin.sum_univ_eq_sum_range (fun i => lane y i * 4096^i), Finset.mul_sum]
  have he : (∑ i : Fin n, 2 * (lane y i * 4096^i.val)) ≡
      (∑ i : Fin n, if lane x i = t then 1 else 0) [MOD 4095] := by
    apply Nat.ModEq.sum
    intro i _
    dsimp only [y]
    rw [lane_eqBits hn _ _ hx ht, ← mul_assoc]
    split
    · exact (show 2 * 2048 ≡ 1 [MOD 4095] by decide).mul
        ((show 4096 ≡ 1 [MOD 4095] by decide).pow i.val) |>.trans (by simp [Nat.ModEq])
    · simp [Nat.ModEq]
  rw [he, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp; omega)

private theorem sumN8_eq (f : ℕ → ℕ) : sumN8 f = ∑ i : Fin 8, f i := by
  simp only [sumN8, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  change (f 0 + f 1 + (f 2 + f 3)) + (f 4 + f 5 + (f 6 + f 7)) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0)))))))
  omega

private theorem sumN7_eq (f : ℕ → ℕ) : sumN7 f = ∑ i : Fin 7, f i := by
  simp only [sumN7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  change (f 0 + f 1 + (f 2 + f 3)) + (f 4 + f 5 + f 6) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + 0))))))
  omega

private theorem coord_lt (w i : ℕ) : coord w i < 512 := Nat.mod_lt _ (by decide)

private theorem pull_coord (f : ℕ → ℕ) (h : ∀ i, f i ≤ 512) (b : ℕ → ℕ)
    (p : Fin 64 → Fin 8)
    (hb : ∀ (j : Fin 64) (i : Fin 8), lane (b i) j = if i = p j then 1 else 0)
    (j : Fin 64) : lane (∑ i : Fin 8, f i * b i) j = f (p j) := by
  have he (l : Fin 64) : (∑ i : Fin 8, f i * lane (b i) l) = f (p l) := by simp [hb]
  rw [lane_sum (fun i : Fin 8 => f i) (fun i => b i), he]
  intro s hs
  exact (he ⟨s, hs.trans_lt j.isLt⟩).trans_lt (lt_of_le_of_lt (h _) (by decide))

private abbrev pairs : Fin 8 × Fin 8 ≃ Fin 64 := finProdFinEquiv
private theorem word0_at (w : ℕ) (j : Fin 64) :
    lane (word0 w) j = coord w (pairs.symm j).1 + (512 - coord w (pairs.symm j).2) := by
  have hl := pull_coord (coord w) (fun i => (coord_lt w i).le) leftBits
    (fun l => (pairs.symm l).1) (by decide +kernel)
  have hr := pull_coord (fun i => 512 - coord w i) (fun _ => Nat.sub_le ..) rightBits
    (fun l => (pairs.symm l).2) (by decide +kernel)
  rw [word0, sumN8_eq]
  change lane (∑ i : Fin 8, (coord w i * leftBits i + (512 - coord w i) * rightBits i)) j = _
  rw [Finset.sum_add_distrib, ← one_mul (∑ i : Fin 8, (512 - coord w i) * rightBits i),
    lane_pair, one_mul, hl, hr]
  intro s hs
  let l : Fin 64 := ⟨s, hs.trans_lt j.isLt⟩
  rw [one_mul, hl l, hr l]
  have := coord_lt w (pairs.symm l).1
  omega

private theorem word1_at (w : ℕ) (j : Fin 70) :
    lane (word1 w) j = ∑ a : Fin 4, coord w (bridgeRowDigit j a) := by
  have hq : ∀ (q : Fin 70) (i : Fin 8), lane (quadBits i) q =
      (if i = bridgeRowDigit q 0 then 1 else 0) + (if i = bridgeRowDigit q 1 then 1 else 0) +
      (if i = bridgeRowDigit q 2 then 1 else 0) + (if i = bridgeRowDigit q 3 then 1 else 0) := by
    decide +kernel
  have he (q : Fin 70) : (∑ i : Fin 8, coord w i * lane (quadBits i) q) =
      ∑ a : Fin 4, coord w (bridgeRowDigit q a) := by
    simp [hq, mul_add, Finset.sum_add_distrib, Fin.sum_univ_four]
  rw [word1, sumN8_eq]
  change lane (∑ i : Fin 8, coord w i * quadBits i) j = _
  rw [lane_sum (fun i : Fin 8 => coord w i) (fun i => quadBits i), he]
  intro s hs
  let l : Fin 70 := ⟨s, hs.trans_lt j.isLt⟩
  rw [he l, Fin.sum_univ_four]
  have h (a : Fin 4) := coord_lt w (bridgeRowDigit l a)
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  omega

private def decode (w : ℕ) (i : Fin 8) : ℚ := (valZ w i : ℚ) / 4

private theorem word0_lt (w : ℕ) (j : Fin 64) : lane (word0 w) j < 2048 := by
  rw [word0_at]
  have := coord_lt w (pairs.symm j).1
  omega

private theorem word1_lt (w : ℕ) (j : Fin 70) : lane (word1 w) j < 2048 := by
  rw [word1_at]
  apply lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun a _ => coord_lt w (bridgeRowDigit j a)))
  simp

private theorem weight0_iff (w k : ℕ) (a b : Fin 8) :
    lane (word0 w) (pairs (a,b)) = 512 + 4*k ↔ decode w a - decode w b = k := by
  rw [word0_at, Equiv.symm_apply_apply]
  simp only [decode, valZ, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  have := coord_lt w b
  rw [← sub_div, div_eq_iff (by norm_num), sub_sub_sub_cancel_right, sub_eq_iff_eq_add]
  norm_cast
  omega

private theorem weight1_iff (w k : ℕ) (q : Fin 70) :
    lane (word1 w) q = 1024 + 4*k ↔ (∑ i, decode w (bridgeRowDigit q i)) = k := by
  rw [word1_at]
  simp only [decode, valZ, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_iff (by norm_num), sub_eq_iff_eq_add]
  norm_cast
  omega

private theorem count1_eq (w k : ℕ) (hk : k < 128) :
    count1 w k = g1WeightDim (decode w) k := by
  change pop 70 (eqBits 70 (word1 w) (1024+4*k)) = _
  rw [pop_count (.inr rfl) _ _ (word1_lt w) (by omega)]
  simp only [weight1_iff, g1WeightDim, Int.cast_natCast]

private theorem count0_eq (w k : ℕ) (hk : k < 128) :
    count0 w k = g0WeightDim (decode w) k := by
  let P (p : Fin 8 × Fin 8) := decode w p.1 - decode w p.2 = k
  let S := Finset.univ.filter P
  have card : (Finset.univ.filter fun i : Fin 64 => lane (word0 w) i = 512 + 4*k).card =
      S.card := by
    symm
    exact Finset.card_equiv pairs (by rintro ⟨a,b⟩; simp [S, P, weight0_iff])
  have diag : (S.filter fun p => p.1 = p.2).card = if k = 0 then 8 else 0 := by
    by_cases h : k = 0
    · have he : (S.filter fun p => p.1 = p.2) =
          (Finset.univ : Finset (Fin 8)).image (fun i => (i,i)) := by
        ext ⟨a,b⟩
        by_cases e : a = b <;> simp [S, P, h, e]
      rw [he, Finset.card_image_of_injective _ (by intro a b e; exact (Prod.mk.inj e).1)]
      simp [h]
    · have he : (S.filter fun p => p.1 = p.2) = ∅ := by
        ext ⟨a,b⟩
        by_cases e : a = b <;> simp [S, P, e]
        exact Ne.symm (by exact_mod_cast h)
      simp [he,h]
  have parts := Finset.card_filter_add_card_filter_not (s := S) (fun p => p.1 = p.2)
  rw [diag] at parts
  change pop 64 (eqBits 64 (word0 w) (512+4*k)) - (Nat.beq k 0).toNat = _
  rw [pop_count (.inl rfl) _ _ (word0_lt w) (by omega), card]
  simp only [g0WeightDim, Int.cast_natCast, Nat.cast_eq_zero]
  rw [show (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 ≠ p.2 ∧ P p) =
      S.filter (fun p => ¬p.1 = p.2) by ext p; simp [S, and_comm]]
  have he : (Nat.beq k 0).toNat = if k = 0 then 1 else 0 := by
    cases e : Nat.beq k 0 <;> simp [← Nat.beq_eq, e]
  rw [he]
  by_cases h : k = 0 <;> simp [h] at parts ⊢ <;> omega

/- The 72 left cosets are represented on the fundamental coweight basis.
   Row zero of the table is the unsorted identity. Right multiplication by
   a simple reflection changes only the corresponding column before the
   permutation of coordinates. -/
private def colWord (j i : ℕ) := columns (Nat.add (Nat.mul j 7) i)
private def coeffZ (j : ℕ) (l : Fin 7) (a : Fin 8) : ℤ :=
  (lane (colWord j l) a : ℤ) - 16

private def move (j : Fin 72) (i : Fin 7) := transition (Nat.add (Nat.mul (Nat.add j 1) 7) i)
private def nextState (j : Fin 72) (i : Fin 7) : Fin 72 :=
  Fin.ofNat 72 ((move j i % 128) - 1)
private def permAt (j : Fin 72) (i : Fin 7) (a : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (Nat.shiftRight (move j i) (Nat.add 7 (Nat.mul 3 a)))
private theorem perm_inj : ∀ (j : Fin 72) (i : Fin 7), Function.Injective (permAt j i) := by
  have inv : ∀ (j : Fin 72) (i : Fin 7) (a : Fin 8),
      permAt (nextState j i) i (permAt j i a) = a := by decide +kernel
  exact fun j i => Function.LeftInverse.injective (g := permAt (nextState j i) i) (inv j i)

private def perm (j : Fin 72) (i : Fin 7) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card (permAt j i)).mpr ⟨perm_inj j i, rfl⟩)

private theorem cartan_pair : ∀ i k, innerQ (simpleRoot k) (simpleRoot i) =
    (e7CartanMatrix k i : ℚ) := by
  simp only [innerQ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  decide +kernel

private def corootZ (j : Fin 72) (i : Fin 7) (a : Fin 8) : ℤ :=
  let f := fun k => e7CartanMatrix k i * coeffZ (j.val+1) k a
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

private theorem reflection_table : ∀ (j : Fin 72) (i : Fin 7) (a : Fin 8) (l : Fin 7),
    coeffZ ((nextState j i).val+1) l (permAt j i a) =
    coeffZ (j.val+1) l a - (if l = i then corootZ j i a else 0) := by
  decide +kernel

private def acted (j : ℕ) (h : Fin 8 → ℚ) (a : Fin 8) : ℚ :=
  (∑ l : Fin 7, innerQ (simpleRoot l) h * (coeffZ j l a : ℚ)) / 4

private theorem acted_zero (h : Fin 8 → ℚ) (hh : ∑ a, h a = 0) : acted 0 h = h := by
  have h0 : ∀ l a, coeffZ 0 l a = coweight4Z l a := by decide +kernel
  funext a
  nth_rw 2 [cartan_eq_sum_coweights h hh]
  simp only [acted, h0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coweight,
    Finset.sum_div, mul_div_assoc]

private theorem acted_step (j : Fin 72) (i : Fin 7) (h : Fin 8 → ℚ) (a : Fin 8) :
    acted (j.val+1) (simpleReflect i h) a = acted ((nextState j i).val+1) h (perm j i a) := by
  have hsum : corootZ j i a =
      ∑ k : Fin 7, e7CartanMatrix k i * coeffZ (j.val+1) k a := by
    simp only [corootZ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
    rfl
  change _ = acted ((nextState j i).val+1) h (permAt j i a)
  simp only [acted, simpleReflect, innerQ_sub_right, innerQ_smul_right, cartan_pair,
    reflection_table, Int.cast_sub, Int.cast_ite, Int.cast_zero, sub_mul, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hsum, Int.cast_sum, Int.cast_mul]
  rw [innerQ_comm h, Finset.mul_sum]
  simp only [mul_assoc]

private theorem acted_word (w : List (Fin 7)) (j : Fin 72) (h : Fin 8 → ℚ) :
    ∃ (k : Fin 72) (σ : Equiv.Perm (Fin 8)), acted (j.val+1) (weylAct w h) =
      acted (k.val+1) h ∘ σ := by
  induction w generalizing j with
  | nil => exact ⟨j, Equiv.refl _, rfl⟩
  | cons i w ih =>
    obtain ⟨k, σ, he⟩ := ih (nextState j i)
    refine ⟨k, (perm j i).trans σ, ?_⟩
    funext a
    rw [weylAct_cons, acted_step, he]
    rfl

private theorem acted_sorted (j : Fin 72) (h : Fin 8 → ℚ)
    (hd : ∀ l, 0 ≤ innerQ (simpleRoot l) h) : Antitone (acted (j.val+1) h) := by
  have hs : ∀ (k : Fin 72) (l : Fin 7) (i : Fin 7),
      coeffZ (k.val+1) l i.succ ≤ coeffZ (k.val+1) l i.castSucc := by decide +kernel
  apply Fin.antitone_iff_succ_le.mpr
  intro a
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ) ≤ 4)
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hs j l a) (hd l)

private theorem orbit_sorted (w : List (Fin 7)) (h : Fin 8 → ℚ) (hh : ∑ a, h a = 0)
    (hs : Antitone h) (hd : ∀ l, 0 ≤ innerQ (simpleRoot l) (weylAct w h)) :
    ∃ j : Fin 72, h = acted (j.val+1) (weylAct w h) := by
  let τ := finRotate 8
  have ht : ∀ l a, coeffZ 0 l a = coeffZ 1 l (τ a) := by unfold τ; decide +kernel
  have e : h = acted 1 h ∘ τ := by
    calc
      _ = acted 0 h := (acted_zero h hh).symm
      _ = _ := by funext a; simp only [acted, Function.comp_apply, ht]
  obtain ⟨j,σ,hj⟩ := acted_word w.reverse 0 (weylAct w h)
  rw [weylAct_reverse_left] at hj
  let π := τ.trans σ
  have e' : h = acted (j.val+1) (weylAct w h) ∘ π := e.trans (congrArg (· ∘ τ) hj)
  refine ⟨j, e'.trans ?_⟩
  exact Tuple.unique_antitone (σ := π) (τ := Equiv.refl _) (e' ▸ hs) (acted_sorted j _ hd)

private theorem decode_transform (n : ℕ) (j : Fin 73) (h : Fin 8 → ℚ)
    (hd : ∀ l : Fin 7, innerQ (simpleRoot l) h = trit n l) :
    decode (transform n j) = acted j h := by
  have hb : ∀ (p : Fin 73) (l : Fin 7) (a : Fin 8), lane (colWord p l) a ≤ 28 := by
    decide +kernel
  let t (l : Fin 7) := trit n l
  let c (l : Fin 7) := colWord j l
  let x := ∑ l, t l * c l
  let s := ∑ l, t l
  have ht (l : Fin 7) : t l ≤ 2 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 3))
  have hs : s ≤ 14 := by
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i).trans (by simp)
  have he (a : Fin 8) : ∑ l, t l * lane (c l) a ≤ 28 * s := by
    rw [show 28 * s = ∑ l, 28 * t l from Finset.mul_sum ..]
    exact Finset.sum_le_sum fun i _ => by rw [mul_comm (t i)]; exact Nat.mul_le_mul_right _ (hb j i a)
  have hx (a : Fin 8) : lane x a = ∑ l, t l * lane (c l) a := by
    apply lane_sum
    intro b hba
    exact lt_of_le_of_lt (he ⟨b,hba.trans_lt a.isLt⟩) (by omega)
  have hform : transform n j = x + ((16 - s) * 16) * ones 8 := by
    unfold transform
    rw [sumN7_eq, sumN7_eq]
    change (16 - s) * (16 * ones 8) + x = _
    rw [← mul_assoc, add_comm]
  have hval (a : Fin 8) : lane (transform n j) a =
      (∑ l, t l * lane (c l) a) + (16 - s) * 16 := by
    rw [hform, lane_pair, hx, lane_ones (.inl rfl) a, mul_one]
    intro i hi
    let b : Fin 8 := ⟨i,hi.trans_lt a.isLt⟩
    rw [hx b, lane_ones (.inl rfl) b, mul_one]
    have := he b
    omega
  funext a
  have hv : coord (transform n j) a = lane (transform n j) a := by
    apply Nat.mod_eq_of_lt
    rw [hval]
    have := he a
    omega
  unfold decode acted valZ
  rw [hv, hval]
  simp only [hd, coeffZ, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  push_cast [Nat.cast_sub (show s ≤ 16 by omega)]
  dsimp only [s,t,c]
  push_cast
  ring

private theorem diagram_exists (h : Fin 8 → ℚ)
    (hd : ∀ l, innerQ (simpleRoot l) h = 0 ∨ innerQ (simpleRoot l) h = 1 ∨
        innerQ (simpleRoot l) h = 2) :
    ∃ n < 2187, ∀ l : Fin 7, innerQ (simpleRoot l) h = trit n l := by
  have hD (l : Fin 7) : ∃ a : ℕ, a ≤ 2 ∧ innerQ (simpleRoot l) h = a := by
    rcases hd l with he|he|he
    · exact ⟨0, by decide, by simpa⟩
    · exact ⟨1, by decide, by simpa⟩
    · exact ⟨2, by decide, by simpa⟩
  choose d bd ed using hD
  let n := d 0 + 3*d 1 + 9*d 2 + 27*d 3 + 81*d 4 + 243*d 5 + 729*d 6
  have h0 := bd 0
  have h1 := bd 1
  have h2 := bd 2
  have h3 := bd 3
  have h4 := bd 4
  have h5 := bd 5
  have h6 := bd 6
  refine ⟨n, by unfold n; omega, fun l => (ed l).trans ?_⟩
  congr 1
  change d l = (n / 3^l.val) % 3
  fin_cases l <;> norm_num [n] <;> omega

private theorem diag_bad (w v : ℕ) (hb : diagBad w v = true) :
    (∑ a, decode v a) = 0 ∧ innerQ (decode v) (decode w) ≠ 0 ∧
    (∀ q : Fin 70, (∑ i, decode w (bridgeRowDigit q i)) = 2 →
      (∑ i, decode v (bridgeRowDigit q i)) = 0) := by
  simp only [diagBad, Bool.and_eq_true, decide_eq_true_eq, included, Nat.beq_eq] at hb
  obtain ⟨⟨hs,hne⟩,hm⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · simp only [decode, ← Finset.sum_div, ← Int.cast_sum, hs, Int.cast_zero, zero_div]
  · have he : innerQ (decode v) (decode w) =
        ((∑ i : Fin 8, valZ v i * valZ w i : ℤ) : ℚ) / (4*4) := by
      simp only [innerQ, decode, div_mul_div_comm, ← Finset.sum_div, Int.cast_sum, Int.cast_mul]
    rw [he]
    exact div_ne_zero (by exact_mod_cast hne) (by norm_num)
  · intro q hq
    have h2 : lane (word1 w) q = 1032 := (weight1_iff w 2 q).mpr (by simpa using hq)
    have hc := congrArg (fun x => lane x q) hm
    rw [lane_land, lane_eqBits (.inr rfl) _ _ (word1_lt w) (by decide),
      lane_eqBits (.inr rfl) _ _ (word1_lt v) (by decide), ite_eq_left h2] at hc
    split at hc
    · rename_i ht; simpa using (weight1_iff v 0 q).mp ht
    · exact absurd hc (by decide : (2048 : ℕ) &&& 0 ≠ 2048)

private theorem ungraded_bad (w v : ℕ) (hb : diagBad w v = true)
    (hm : included (eqBits 64 (word0 w) 520) (eqBits 64 (word0 v) 512) = true)
    (hs : ∑ a, decode w a = 0) :
    ∃ u : Fin 8 → ℚ, (∑ a, u a) = 0 ∧
      (∀ r : E7RootIdx, innerQ (rootVec r) (decode w) = 2 → innerQ (rootVec r) u = 0) ∧
      innerQ u (decode w) ≠ 0 := by
  obtain ⟨hu,hn,hq⟩ := diag_bad w v hb
  refine ⟨decode v, hu, ?_, hn⟩
  rintro (⟨a,b,hab⟩ | ⟨q⟩)
  · rw [rootVec_g0_pairing, rootVec_g0_pairing]
    intro he
    have h2 : lane (word0 w) (pairs (a,b)) = 520 :=
      (weight0_iff w 2 a b).mpr (by simpa using he)
    have hc := congrArg (fun x => lane x (pairs (a,b))) (Nat.eq_of_beq_eq_true hm)
    rw [lane_land, lane_eqBits (.inl rfl) _ _ (word0_lt w) (by decide),
      lane_eqBits (.inl rfl) _ _ (word0_lt v) (by decide), ite_eq_left h2] at hc
    split at hc
    · rename_i ht; simpa using (weight0_iff v 0 a b).mp ht
    · exact absurd hc (by decide : (2048 : ℕ) &&& 0 ≠ 2048)
  · rw [rootVec_g1_pairing q _ hs, rootVec_g1_pairing q _ hu]
    exact hq q

/- Signed coordinate lookup for the infinitesimal action. The slot reduction
   follows CCZ412OrbitDimension, here with the positive action convention. -/
open W4_CoupledCluster.CCZ412OrbitDimension
open W4_CoupledCluster.CCInfiniteFamiliesAndPfaffian

private def index8 : Fin 8 × Fin 8 ≃ Fin 64 := finProdFinEquiv
private def infinitesimal {K : Type} [Field K] (H : Mat8 K) (x : Fin 70 → K) (r : Fin 70) :=
  epsilon K r.rev * ((dWedge2 H)ᵀ * wedgeMatrix48 x + wedgeMatrix48 x * dWedge2 H)
    (bridgeSlot r.rev 0) (bridgeSlot r.rev 5)
private def basisDir (K : Type) [Field K] (a b : Fin 8) : Mat8 K :=
  if a = b then single a b 1 - single 7 7 1 else single a b 1

private def pairIdx (i j : Fin 8) : Fin 28 :=
  Fin.ofNat 28 (i.val * (15-i.val) / 2 + (j.val-i.val-1))

private abbrev Slot := Option (Fin 70 × Bool)

private def readSlot (n : ℕ) : Slot :=
  if n = 0 then none else some (Fin.ofNat 70 (n%128-1), decide (128 ≤ n))

private def negSlot (c : Slot) : Slot := c.map fun p => (p.1, !p.2)

private def slotVal {K : Type} [Field K] (x : Fin 70 → K) : Slot → K
  | none => 0
  | some (r,s) => if s then -x r else x r

private def pairSlot (i j : Fin 8) (q : Fin 28) : Slot :=
  if i < j then readSlot (wedgeCode (pairIdx i j) q)
  else if j < i then negSlot (readSlot (wedgeCode (pairIdx j i) q)) else none

private def halfSlot (a b : Fin 8) (p q : Fin 28) : Slot :=
  if b = lo p then pairSlot a (hi p) q
  else if b = hi p then pairSlot (lo p) a q else none

private def bothSlot (a b : Fin 8) (r : Fin 70) : Slot :=
  let p := bridgeSlot r.rev 0
  let q := bridgeSlot r.rev 5
  let c := (halfSlot a b p q).or (halfSlot a b q p)
  if complementNegative r.rev then negSlot c else c

private def actSlot (a b : Fin 8) (r : Fin 70) : Slot :=
  let c := bothSlot a b r
  let d := bothSlot 7 7 r
  if a = b then if d = c then none else d.or (negSlot c)
  else negSlot c

private theorem half_disjoint : ∀ (a b : Fin 8) (r : Fin 70),
    let p := bridgeSlot r.rev 0
    let q := bridgeSlot r.rev 5
    halfSlot a b p q = none ∨ halfSlot a b q p = none := by decide +kernel

private theorem diag_disjoint : ∀ (a : Fin 8) (r : Fin 70),
    bothSlot 7 7 r = bothSlot a a r ∨ bothSlot 7 7 r = none ∨
      bothSlot a a r = none := by decide +kernel

private theorem action_slots : ∀ (a b : Fin 8) (r : Fin 70),
    actSlot a b r = readSlot (actionCode (index8 (b,a)) r) := by decide +kernel

section Slots

variable {K : Type} [Field K]

private theorem slot_neg (x : Fin 70 → K) (c : Slot) :
    slotVal x (negSlot c) = -slotVal x c := by
  rcases c with _ | ⟨q,s⟩
  · simp [negSlot, slotVal]
  · cases s <;> simp [negSlot, slotVal]

private theorem slot_or (x : Fin 70 → K) (c d : Slot) (h : c = none ∨ d = none) :
    slotVal x (c.or d) = slotVal x c + slotVal x d := by
  rcases h with rfl | rfl <;> simp [slotVal]

private theorem slot_read (x : Fin 70 → K) (n : ℕ) :
    slotVal x (readSlot n) = coefficient x n := by
  unfold readSlot coefficient
  split_ifs <;> simp_all [slotVal]

private theorem sum_pairIdx (f : Fin 28 → K) (i j : Fin 8) :
    (∑ s, if lo s = i ∧ hi s = j then f s else 0) =
      if i < j then f (pairIdx i j) else 0 := by
  have h : ∀ (s : Fin 28) (i j : Fin 8),
      (lo s = i ∧ hi s = j) ↔ i < j ∧ s = pairIdx i j := by decide +kernel
  simp only [h, ite_and]
  split <;> simp

private def alt (i j : Fin 8) (s : Fin 28) : K :=
  (if lo s = i ∧ hi s = j then 1 else 0) - (if lo s = j ∧ hi s = i then 1 else 0)

private theorem alt_sum (x : Fin 70 → K) (i j : Fin 8) (q : Fin 28) :
    (∑ s, alt i j s * wedgeMatrix48 x s q) = slotVal x (pairSlot i j q) := by
  simp only [alt, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, sum_pairIdx,
    wedgeMatrix48_eq_bridgeWedge, bridgeWedge, Matrix.of_apply, pairSlot]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h,h.not_gt,slot_read]
  · simp [slotVal]
  · simp [h,h.not_gt,slot_neg,slot_read]

private theorem pair_single (a b : Fin 8) (s p : Fin 28) :
    dWedge2 (single a b (1 : K)) s p =
    if b = lo p then alt a (hi p) s else if b = hi p then alt (lo p) a s else 0 := by
  have hlt : ∀ p : Fin 28, lo p < hi p := by decide +kernel
  have hn := (hlt p).ne
  simp only [dWedge2, Matrix.of_apply, Matrix.single_apply, Matrix.one_apply, alt]
  by_cases h : b = lo p
  · subst b
    simp [hn, eq_comm (a := a), and_comm, ite_and, mul_ite]
    split_ifs <;> rfl
  · by_cases h' : b = hi p
    · subst b
      simp [hn.symm, eq_comm (a := a), and_comm, ite_and, mul_ite]
      split_ifs <;> rfl
    · simp [h,h']

private theorem half_entry (x : Fin 70 → K) (a b : Fin 8) (p q : Fin 28) :
    ((dWedge2 (single a b (1 : K)))ᵀ * wedgeMatrix48 x) p q = slotVal x (halfSlot a b p q) := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, pair_single, halfSlot]
  split_ifs <;> simp [alt_sum, slotVal]

private theorem single_entry (x : Fin 70 → K) (a b : Fin 8) (r : Fin 70) :
    infinitesimal (single a b (1 : K)) x r = slotVal x (bothSlot a b r) := by
  let p := bridgeSlot r.rev 0
  let q := bridgeSlot r.rev 5
  have hr : (wedgeMatrix48 x * dWedge2 (single a b (1 : K))) p q =
      slotVal x (halfSlot a b q p) := by
    rw [← half_entry]
    change _ = ((dWedge2 _ )ᵀ * wedgeMatrix48 x)ᵀ p q
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, wedge_symmK]
  rw [infinitesimal, Matrix.add_apply, half_entry, hr]
  simp only [bothSlot, epsilon]
  split <;> simp [slot_neg, slot_or x _ _ (half_disjoint a b r), p, q]

private theorem infinitesimal_sub (A B : Mat8 K) (x : Fin 70 → K) (r : Fin 70) :
    infinitesimal (A-B) x r = infinitesimal A x r - infinitesimal B x r := by
  have he : dWedge2 (A-B) = dWedge2 A - dWedge2 B := by
    ext; simp only [dWedge2, Matrix.of_apply, Matrix.sub_apply]; ring
  simp only [infinitesimal, he, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_apply, Matrix.sub_apply]
  ring

private theorem infinitesimal_basis (a b : Fin 8) (x : Fin 70 → K) (r : Fin 70) :
    infinitesimal (-basisDir K a b) x r = slotVal x (readSlot (actionCode (index8 (b,a)) r)) := by
  rw [← action_slots, basisDir]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, neg_sub, infinitesimal_sub, single_entry, single_entry]
    simp only [actSlot, ite_true]
    rcases diag_disjoint a r with h | h | h
    · rw [h, ite_eq_left rfl, sub_self]; rfl
    · split
      · rename_i he
        rw [he, sub_self]; rfl
      · rw [h, slot_or _ _ _ (Or.inl rfl), slot_neg, sub_eq_add_neg]
    · rw [h]
      split
      · rename_i he
        rw [he]; simp [slotVal]
      · simp [negSlot, slotVal]
  · have hz : dWedge2 (0 : Mat8 K) = 0 := by ext; simp [dWedge2]
    rw [ite_eq_right h, ← zero_sub, infinitesimal_sub, single_entry]
    simp [actSlot, h, slot_neg, infinitesimal, hz]

end Slots

private theorem basis_trace (a b : Fin 8) : (basisDir ℂ a b).trace = 0 := by
  by_cases h : a = b
  · subst b; simp [basisDir]
  · simp [basisDir, h, trace_single_eq_of_ne _ _ _ h]

private theorem basis_action (a b : Fin 8) (x : Fin 70 → ℤ) (q : Fin 70) :
    sl8InfAct (basisDir ℂ a b) (fun i => (x i : ℂ)) q =
      ((coefficient x (actionCode (8*b.val + a.val) q) : ℤ) : ℂ) := by
  let y : Z412Alpha := fun i => (x i : ℂ)
  have h : sl8InfAct (basisDir ℂ a b) y q = infinitesimal (-basisDir ℂ a b) y q := by
    simp only [sl8InfAct, basis_trace, zero_mul, infinitesimal, dWedge2_neg, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.add_apply, Matrix.neg_apply]
    ring
  rw [h, infinitesimal_basis, slot_read]
  have hi : (index8 (b,a)).val = 8*b.val + a.val := by
    change a.val + 8*b.val = _
    omega
  rw [hi]
  simp only [coefficient, y]
  split_ifs <;> simp

private theorem basis_mem (h : Fin 8 → ℚ) (a b : Fin 8) (hab : h a = h b) :
    basisDir ℂ a b ∈ g0Weight h 0 := by
  refine ⟨basis_trace a b, fun i j he => ?_⟩
  have h₁ : ¬ (a = i ∧ b = j) := by rintro ⟨rfl,rfl⟩; simp [hab] at he
  have h₂ : ¬ ((7 : Fin 8) = i ∧ 7 = j) := by rintro ⟨rfl,rfl⟩; simp at he
  simp only [basisDir]
  split <;> simp [h₁, h₂]

private theorem basis_pairing (h : Fin 8 → ℚ) (a b : Fin 8) :
    (diagC h * basisDir ℂ a b).trace = if a = b then (h a : ℂ) - h 7 else 0 := by
  have aux (i j : Fin 8) : (diagC h * Matrix.single i j 1).trace =
      if i = j then (h i : ℂ) else 0 := by
    rw [Matrix.trace]
    by_cases he : i = j
    · subst j
      simp [Matrix.diag, diagC, Matrix.diagonal_mul, Matrix.single_apply]
    · have hne (k : Fin 8) : ¬(i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; contradiction
      simp [Matrix.diag, diagC, Matrix.diagonal_mul, hne, he]
  by_cases he : a = b <;> simp [basisDir, he, Matrix.mul_sub, aux]

private def point (t : ℕ) : Z412Alpha := fun q => (minorVec (minorData t) q : ℂ)
private def charQ (t : ℕ) := decode (finalWord t)
private def col (t j : ℕ) := basisDir ℂ (colA (minorData t) j) (colB (minorData t) j)

private theorem minor_facts (t : ℕ) (ht : t < 123) :
    0 < (minorData t).n ∧
    (∀ j : Fin (minorData t).n, col t j ∈ g0Weight (charQ t) 0) ∧
    point t ∈ g1Weight (charQ t) 2 ∧
    (∀ q : Fin 70, (∑ i, charQ t (bridgeRowDigit q i)) = 2 →
      ∃ i : Fin (minorData t).n, isTrace t i = false ∧ rowAt (minorData t) i = q) ∧
    (∀ h : t < 94, point t = z412Rep ⟨t,h⟩) := by
  have hc := minorChecked t ht
  simp only [minorOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hn,_⟩,hc⟩,hr⟩,hrp⟩,_⟩ := hc
  have he (q : Fin 70) : lane (eqBits 70 (word1 (finalWord t)) 1032) q = 2048 ↔
      (∑ i, charQ t (bridgeRowDigit q i)) = 2 := by
    rw [lane_eqBits (.inr rfl) _ _ (word1_lt _) (by decide)]
    have hx := weight1_iff (finalWord t) 2 q
    norm_num [charQ] at hx ⊢
    exact hx
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · intro j
    have hij := Nat.eq_of_beq_eq_true (allBelow_iff.mp hc j j.isLt)
    apply basis_mem
    simp only [charQ, decode, valZ, hij]
  · intro q hq
    have hne : ¬(∑ i, charQ t (bridgeRowDigit q i)) = 2 := by simpa using hq
    have h := hr q
    rw [ite_eq_right (mt (he q).mp hne)] at h
    simp only [point, h, Int.cast_zero]
  · intro q hq
    have h := hr q
    rwa [ite_eq_left ((he q).mpr hq)] at h
  · intro h
    rw [dite_eq_left h] at hrp
    funext q
    exact congrArg (Int.cast : ℤ → ℂ) (of_decide_eq_true hrp q)

private def measurement (t i : ℕ) : Mat8 ℂ →ₗ[ℂ] ℂ where
  toFun X := if isTrace t i then 4 * (diagC (charQ t) * X).trace
             else sl8InfAct X (point t) (rowAt (minorData t) i)
  map_add' X Y := by
    split <;> simp [Matrix.trace_add, mul_add, sl8InfAct_add_left]
  map_smul' c X := by
    split <;> simp [Matrix.trace_smul, sl8InfAct_smul_left, mul_left_comm]

private theorem measurement_col (t i j : ℕ) :
    measurement t i (col t j) = (entry t i j : ℂ) := by
  simp only [measurement, LinearMap.coe_mk, AddHom.coe_mk, entry, col]
  split
  · rw [basis_pairing]
    split
    · simp only [charQ, decode, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, Int.cast_sub, show (7 : Fin 8).val = 7 from rfl]
      ring
    · simp
  · exact basis_action _ _ _ _

private theorem solve_minor (t : ℕ) (ht : t < 123) (v : Fin (minorData t).n → ℂ) :
    ∃ X ∈ g0Weight (charQ t) 0, ∀ i : Fin (minorData t).n, measurement t i X = v i := by
  have hc := minorChecked t ht
  simp only [minorOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨_,hn⟩,_⟩,_⟩,_⟩,hp⟩ := hc
  let A := Matrix.of (fun i j : Fin (minorData t).n => entry t i j)
  have hd := det_ne_zero_of_zmod_right_inv A _ (packed_right_inverse hn hp)
  rw [← RingHom.map_det] at hd
  let B := (Int.castRingHom ℂ).mapMatrix A
  have hb : B.det ≠ 0 := by
    unfold B
    rw [← RingHom.map_det]
    change (A.det : ℚ) ≠ 0 at hd
    change (A.det : ℂ) ≠ 0
    exact_mod_cast hd
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr (B.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hb))
  obtain ⟨c,he⟩ := hs v
  refine ⟨∑ j, c j • col t j, Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ ((minor_facts t ht).2.1 j)), ?_⟩
  intro i
  rw [map_sum, ← he]
  simp only [map_smul, smul_eq_mul, measurement_col, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem minor_onto (t : ℕ) (ht : t < 123) (hh : ∑ i, charQ t i = 0)
    (β : Z412Alpha) (hβ : β ∈ g1Weight (charQ t) 2) (z : ℂ) :
    ∃ X ∈ g0Weight (charQ t) 0, sl8InfAct X (point t) = β ∧
      (94 ≤ t → 4 * (diagC (charQ t) * X).trace = z) := by
  obtain ⟨hn,_,hx,hr,_⟩ := minor_facts t ht
  obtain ⟨X,hX,he⟩ := solve_minor t ht
    (fun i => if isTrace t i then z else β (rowAt (minorData t) i))
  refine ⟨X,hX,?_,?_⟩
  · funext q
    by_cases hq : (∑ i, charQ t (bridgeRowDigit q i)) = 2
    · obtain ⟨i,hi,rfl⟩ := hr q hq
      simpa [measurement, hi] using he i
    · have hq' : (∑ i, charQ t (bridgeRowDigit q i)) ≠ ((2:ℤ) : ℚ) := by simpa using hq
      have hmem : sl8InfAct X (point t) ∈ g1Weight (charQ t) 2 :=
        (ad01 _ hh ⟨point t,hx⟩ ⟨X,hX⟩).2
      rw [hmem q hq', hβ q hq']
  · intro h
    let i : Fin (minorData t).n := ⟨(minorData t).n-1, by omega⟩
    have hi : isTrace t i = true := decide_eq_true ⟨h, by dsimp [i]; omega⟩
    simpa [measurement, hi] using he i

private theorem conj_comm {n : ℕ} (g u A B : Matrix (Fin n) (Fin n) ℂ)
    (h : u * g = 1) (he : A * B = B * A) :
    (g * A * u) * (g * B * u) = (g * B * u) * (g * A * u) := by
  have hm (X Y : Matrix (Fin n) (Fin n) ℂ) :
      (g * X * u) * (g * Y * u) = g * (X * Y) * u := by
    calc
      _ = g * X * (u * g) * Y * u := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc g X Y]
  rw [hm, hm, he]

private theorem transport_kernel (h : Fin 8 → ℚ) (x : Z412Alpha)
    (g X : Mat8 ℂ) (hg : g.det = 1) (hcomm : g * diagC h = diagC h * g)
    (hX : X ∈ g0Weight h 0) (he : sl8InfAct X x = 0) :
    g * X * g⁻¹ ∈ g0Weight h 0 ∧ sl8InfAct (g * X * g⁻¹) (sl8Wedge4Action g x) = 0 ∧
    (diagC h * (g * X * g⁻¹)).trace = (diagC h * X).trace := by
  have hi := Matrix.nonsing_inv_mul g (show IsUnit g.det from hg ▸ isUnit_one)
  have hx : g * X * g⁻¹ ∈ g0Weight h 0 := by
    rw [mem_g0Weight_iff_bracket, Int.cast_zero, zero_smul, sub_eq_zero]
    refine ⟨by rw [Matrix.trace_mul_cycle, hi, Matrix.one_mul, hX.1], ?_⟩
    have hc := ((mem_g0Weight_iff_bracket h 0 X).mp hX).2
    rw [Int.cast_zero, zero_smul, sub_eq_zero] at hc
    have e := conj_comm g g⁻¹ _ _ hi hc
    rwa [hcomm, Matrix.mul_assoc (diagC h), Matrix.mul_nonsing_inv g (hg ▸ isUnit_one),
      Matrix.mul_one] at e
  refine ⟨hx, ?_, ?_⟩
  · have hc := bracket_phi0_phi1 X hX.1 x
    rw [he, phi1_zero, sub_eq_zero] at hc
    have e := conj_comm _ _ _ _ (groupEmb56_inv_mul g hg) hc
    rw [groupEmb56_conj_phi0 g hg, groupEmb56_conj_phi1 g hg] at e
    apply phi1_injective
    rw [← bracket_phi0_phi1 _ hx.1, e, sub_self, phi1_zero]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc, hi, Matrix.one_mul]

private theorem match_orbit (t : ℕ) (ht : t < 123) (hh : ∑ i, charQ t i = 0)
    (β : Z412Alpha) (hβ : β ∈ g1Weight (charQ t) 2)
    (hs : ∀ y ∈ g1Weight (charQ t) 2, ∃ X ∈ g0Weight (charQ t) 0, sl8InfAct X β = y)
    (ho : ∀ X ∈ g0Weight (charQ t) 0, sl8InfAct X β = 0 → (diagC (charQ t) * X).trace = 0) :
    ∃ i : Fin 94, β ∈ sl8Orbit i := by
  obtain ⟨_,_,hx,_,hr⟩ := minor_facts t ht
  have h1 : Function.Surjective (ad01 _ hh ⟨point t,hx⟩) := by
    intro y
    obtain ⟨X,hX,he,_⟩ := minor_onto t ht hh y y.2 0
    exact ⟨⟨X,hX⟩, Subtype.ext he⟩
  have h2 : Function.Surjective (ad01 _ hh ⟨β,hβ⟩) := by
    intro y
    obtain ⟨X,hX,he⟩ := hs y y.2
    exact ⟨⟨X,hX⟩, Subtype.ext he⟩
  obtain ⟨g,hg,hcomm,he⟩ := graded_open_orbit_unique _ hh _ _ hx hβ h1 h2
  by_cases h : t < 94
  · exact ⟨⟨t,h⟩,g,hg,by rw [← hr h]; exact he⟩
  · obtain ⟨X,hX,hk,hz⟩ := minor_onto t ht hh 0 (Submodule.zero_mem _) 1
    obtain ⟨hm,he',hp⟩ := transport_kernel _ _ g X hg hcomm hX hk
    rw [he] at he'
    have hu := hz (le_of_not_gt h)
    rw [← hp, ho _ hm he', mul_zero] at hu
    exact (zero_ne_one hu).elim

/- Connect the integer eliminations to the weight inequalities and the
   two trace identities of the graded triple. -/
private theorem first_filter (n : ℕ) (hn : n < 2187) (hne : n ≠ 0)
    (x : Fin 8 → ℚ) (hw : decode (transform n 0) = x) (hx : ∑ i, x i = 0)
    (hm : ∀ k : ℤ, 0 ≤ k → e7WeightDim x (k+2) ≤ e7WeightDim x k)
    (ho : ∀ u : Fin 8 → ℚ, (∑ i, u i) = 0 →
      (∀ r : E7RootIdx, innerQ (rootVec r) x = 2 → innerQ (rootVec r) u = 0) →
      innerQ u x = 0) (j : Fin 72) :
    ∃ i < 2711, transform n (j.val+1) = s8CandTable i := by
  have hc : firstOK n = true := by
    obtain _ | n := n
    · contradiction
    exact firstChecked n (by omega)
  simp only [firstOK] at hc
  split at hc
  · have h := allBelow_iff.mp hc j j.isLt
    simp only [checkImage, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    exact ⟨_,Nat.lt_succ_of_le h.1,h.2⟩
  split at hc
  · rename_i hlt
    let k := firstCode n - 131
    let w := transform n 0
    have hk : k + 2 < 128 := by unfold k; omega
    have he : count0 w k + count1 w k < count0 w (k+2) + count1 w (k+2) :=
      Nat.le_of_ble_eq_true hc
    rw [count0_eq w k (by omega), count1_eq w k (by omega), count0_eq _ _ hk, count1_eq _ _ hk,
      show decode w = x from hw, Nat.cast_add, Nat.cast_ofNat] at he
    exact (not_lt_of_ge (hm k (by omega)) he).elim
  · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨u,hu,hp,hnz⟩ := ungraded_bad _ _ h1 h2 (hw.symm ▸ hx)
    rw [hw] at hp hnz
    exact (hnz (ho u hu hp)).elim

private theorem graded_filter (i : ℕ) (hi : i < 2711)
    (h : Fin 8 → ℚ) (hw : decode (s8CandTable i) = h)
    (h01 : ∀ k : ℤ, 0 ≤ k → g1WeightDim h (k+2) ≤ g0WeightDim h k)
    (h10 : ∀ k : ℤ, 0 ≤ k → g0WeightDim h (k+2) ≤ g1WeightDim h k)
    (ho : ∀ u : Fin 8 → ℚ, (∑ a, u a) = 0 →
      (∀ q : Fin 70, (∑ a, h (bridgeRowDigit q a)) = 2 →
        ∑ a, u (bridgeRowDigit q a) = 0) → innerQ u h = 0) :
    ∃ t < 123, h = charQ t := by
  have hc := thirdChecked i hi
  let w := s8CandTable i
  simp only [thirdOK] at hc
  split at hc
  · rename_i ht
    exact ⟨thirdCode i, ht, hw.symm.trans (congrArg decode (Nat.eq_of_beq_eq_true hc))⟩
  split at hc
  · rename_i hlt
    let k := thirdCode i - 128
    have hk : k + 2 < 128 := by unfold k; omega
    have he : count0 w k < count1 w (k+2) := Nat.le_of_ble_eq_true hc
    rw [count0_eq w k (by omega), count1_eq _ _ hk, show decode w = h from hw,
      Nat.cast_add, Nat.cast_ofNat] at he
    exact (not_lt_of_ge (h01 k (by omega)) he).elim
  split at hc
  · rename_i hlt
    let k := thirdCode i - 192
    have hk : k + 2 < 128 := by unfold k; omega
    have he : count1 w k < count0 w (k+2) := Nat.le_of_ble_eq_true hc
    rw [count1_eq w k (by omega), count0_eq _ _ hk, show decode w = h from hw,
      Nat.cast_add, Nat.cast_ofNat] at he
    exact (not_lt_of_ge (h10 k (by omega)) he).elim
  · obtain ⟨hu,hnz,hp⟩ := diag_bad _ _ hc
    rw [hw] at hnz hp
    exact (hnz (ho _ hu hp)).elim

/-- Every nonzero four-vector whose two contraction products are nilpotent
belongs to one of the 94 specified special linear orbits. -/
theorem z412_nullcone_classification_of_nilpotent (α : Z412Alpha)
    (hWC : (wedgeMatrix48 α * contractMatrix48 α) ^ 28 = 0)
    (hCW : (contractMatrix48 α * wedgeMatrix48 α) ^ 28 = 0) :
    α = 0 ∨ ∃ i : Fin 94, α ∈ sl8Orbit i := by
  by_cases hα : α = 0
  · exact .inl hα
  right
  obtain ⟨_,_,_,_,_,_,g,h,hg,hh,hs,_,hβ⟩ :=
    e7_graded_jacobson_morozov α hα (phi1_nilpotent_of_wc_cw α hWC hCW)
  let β := sl8Wedge4Action g α
  obtain ⟨hne,h2,hint,hm,h01,h10,hsur,hker,ho,ht⟩ := hβ
  obtain ⟨w,hh',hd,_,_⟩ := e7_characteristic_in_012 h hh β h2 hint hker
  let x := weylAct w h
  obtain ⟨n,hn,hdn⟩ := diagram_exists x hd
  have hw : decode (transform n 0) = x :=
    (decode_transform n 0 x hdn).trans (acted_zero x hh')
  obtain ⟨j,hj⟩ := orbit_sorted w h hh (fun _ _ he => hs _ _ he) (by
    intro l
    rw [hdn l]
    positivity)
  have hn0 : n ≠ 0 := by
    intro he
    subst n
    have he0 : ∀ l : Fin 7, trit 0 l = 0 := by decide +kernel
    have hz : h = 0 := by
      change h = acted (j.val+1) x at hj
      rw [hj]
      funext a
      simp [acted, hdn, he0]
    apply hne
    funext q
    exact h2 q (by simp [hz])
  have hmx (k : ℤ) (hk : 0 ≤ k) : e7WeightDim x (k+2) ≤ e7WeightDim x k := by
    rw [e7WeightDim_weylAct w h hh, e7WeightDim_weylAct w h hh]
    exact hm k hk
  obtain ⟨i,hi,he⟩ := first_filter n hn hn0 x hw hh' hmx
    (e7_ungraded_trace_orth_dominant w h hh β h2 ht) j
  have hwi : decode (s8CandTable i) = h := by
    rw [← he]
    exact (decode_transform n j.succ x hdn).trans hj.symm
  obtain ⟨t,htt,rfl⟩ := graded_filter i hi h hwi h01 h10 (by
    intro u hu hu2
    apply ht u hu
    intro q hq
    exact hu2 q (by simpa using of_not_not (fun hne' => hq (h2 q hne'))))
  obtain ⟨r,k,hk,hact⟩ := match_orbit t htt hh β h2 hsur ho
  refine ⟨r, g⁻¹ * k, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, hg, Ring.inverse_one, hk, mul_one]
  · rw [sl8Wedge4Action_mul, hact, show β = sl8Wedge4Action g α from rfl,
      ← sl8Wedge4Action_mul, Matrix.nonsing_inv_mul g (hg ▸ isUnit_one), sl8Wedge4Action_one]

end
end W4_CoupledCluster.CCZ412NullconeCore
