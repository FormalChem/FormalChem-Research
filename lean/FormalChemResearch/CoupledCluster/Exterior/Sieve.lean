module

public import FormalChemResearch.CoupledCluster.Exterior.OpenOrbit
public import FormalChemResearch.CoupledCluster.Exterior.Minors
public import Mathlib.Algebra.BigOperators.ModEq

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Nullcone
open Cartan Chart Certificates Invariants
open Reduction hiding lo hi
open FormalChemResearch.CoupledCluster.Exterior.Lie
open FormalChemResearch.CoupledCluster.Exterior.Graded

noncomputable section

/- The packed operations only use bounded sums. This ensures that every
   field has the same value as the corresponding scalar operation. -/
theorem lane_div (w i : ℕ) : lane w i = w / 4096^i % 4096 := by
  change (w >>> (12*i)) % 4096 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; rfl

theorem lane_sum {n : ℕ} (u v : Fin n → ℕ) (j : ℕ)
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

theorem lane_pair (x u y j : ℕ)
    (hb : ∀ s ≤ j, lane x s + u * lane y s < 4096) :
    lane (x + u*y) j = lane x j + u * lane y j := by
  simpa [Fin.sum_univ_two] using lane_sum (![1,u] : Fin 2 → ℕ) ![x,y] j
    (by simpa [Fin.sum_univ_two] using hb)

theorem lane_and (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  change ((x &&& y) >>> (12*i)) % 2^12 = _
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]; rfl

theorem lane_land (x y i : ℕ) : lane (Nat.land x y) i = lane x i &&& lane y i :=
  lane_and x y i

theorem lane_xor (x y i : ℕ) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  change ((x ^^^ y) >>> (12*i)) % 2^12 = _
  rw [Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]; rfl

theorem lane_ones {n : ℕ} (hn : n = 8 ∨ n = 64 ∨ n = 70) (i : Fin n) :
    lane (ones n) i = 1 := by
  rcases hn with rfl | rfl | rfl <;> revert i <;> decide +kernel

theorem marker (a t : ℕ) (ha : a < 2048) (ht : t < 2048) :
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

theorem lane_eqBits {n : ℕ} (hn : n = 64 ∨ n = 70) (x t : ℕ)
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

theorem pack_mod (x n : ℕ) :
    x % 4096^n = ∑ i ∈ Finset.range n, lane x i * 4096^i := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, lane_div, pow_succ, Nat.mod_mul, mul_comm (4096^n)]

theorem pop_count {n : ℕ} (hn : n = 64 ∨ n = 70) (x t : ℕ)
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

theorem sumN8_eq (f : ℕ → ℕ) : sumN8 f = ∑ i : Fin 8, f i := by
  simp only [sumN8, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  change (f 0 + f 1 + (f 2 + f 3)) + (f 4 + f 5 + (f 6 + f 7)) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0)))))))
  omega

theorem sumN7_eq (f : ℕ → ℕ) : sumN7 f = ∑ i : Fin 7, f i := by
  simp only [sumN7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  change (f 0 + f 1 + (f 2 + f 3)) + (f 4 + f 5 + f 6) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + 0))))))
  omega

theorem coord_lt (w i : ℕ) : coord w i < 512 := Nat.mod_lt _ (by decide)

theorem pull_coord (f : ℕ → ℕ) (h : ∀ i, f i ≤ 512) (b : ℕ → ℕ)
    (p : Fin 64 → Fin 8)
    (hb : ∀ (j : Fin 64) (i : Fin 8), lane (b i) j = if i = p j then 1 else 0)
    (j : Fin 64) : lane (∑ i : Fin 8, f i * b i) j = f (p j) := by
  have he (l : Fin 64) : (∑ i : Fin 8, f i * lane (b i) l) = f (p l) := by simp [hb]
  rw [lane_sum (fun i : Fin 8 => f i) (fun i => b i), he]
  intro s hs
  exact (he ⟨s, hs.trans_lt j.isLt⟩).trans_lt (lt_of_le_of_lt (h _) (by decide))

abbrev pairs : Fin 8 × Fin 8 ≃ Fin 64 := finProdFinEquiv
theorem word0_at (w : ℕ) (j : Fin 64) :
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

theorem word1_at (w : ℕ) (j : Fin 70) :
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

def decode (w : ℕ) (i : Fin 8) : ℚ := (valZ w i : ℚ) / 4

theorem word0_lt (w : ℕ) (j : Fin 64) : lane (word0 w) j < 2048 := by
  rw [word0_at]
  have := coord_lt w (pairs.symm j).1
  omega

theorem word1_lt (w : ℕ) (j : Fin 70) : lane (word1 w) j < 2048 := by
  rw [word1_at]
  apply lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun a _ => coord_lt w (bridgeRowDigit j a)))
  simp

theorem weight0_iff (w k : ℕ) (a b : Fin 8) :
    lane (word0 w) (pairs (a,b)) = 512 + 4*k ↔ decode w a - decode w b = k := by
  rw [word0_at, Equiv.symm_apply_apply]
  simp only [decode, valZ, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  have := coord_lt w b
  rw [← sub_div, div_eq_iff (by norm_num), sub_sub_sub_cancel_right, sub_eq_iff_eq_add]
  norm_cast
  omega

theorem weight1_iff (w k : ℕ) (q : Fin 70) :
    lane (word1 w) q = 1024 + 4*k ↔ (∑ i, decode w (bridgeRowDigit q i)) = k := by
  rw [word1_at]
  simp only [decode, valZ, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_iff (by norm_num), sub_eq_iff_eq_add]
  norm_cast
  omega

theorem count1_eq (w k : ℕ) (hk : k < 128) :
    count1 w k = g1WeightDim (decode w) k := by
  change pop 70 (eqBits 70 (word1 w) (1024+4*k)) = _
  rw [pop_count (.inr rfl) _ _ (word1_lt w) (by omega)]
  simp only [weight1_iff, g1WeightDim, Int.cast_natCast]

theorem count0_eq (w k : ℕ) (hk : k < 128) :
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
def colWord (j i : ℕ) := columns (Nat.add (Nat.mul j 7) i)
def coeffZ (j : ℕ) (l : Fin 7) (a : Fin 8) : ℤ :=
  (lane (colWord j l) a : ℤ) - 16

def move (j : Fin 72) (i : Fin 7) := transition (Nat.add (Nat.mul (Nat.add j 1) 7) i)
def nextState (j : Fin 72) (i : Fin 7) : Fin 72 :=
  Fin.ofNat 72 ((move j i % 128) - 1)
def permAt (j : Fin 72) (i : Fin 7) (a : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (Nat.shiftRight (move j i) (Nat.add 7 (Nat.mul 3 a)))
theorem perm_inj : ∀ (j : Fin 72) (i : Fin 7), Function.Injective (permAt j i) := by
  have inv : ∀ (j : Fin 72) (i : Fin 7) (a : Fin 8),
      permAt (nextState j i) i (permAt j i a) = a := by decide +kernel
  exact fun j i => Function.LeftInverse.injective (g := permAt (nextState j i) i) (inv j i)

def perm (j : Fin 72) (i : Fin 7) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card (permAt j i)).mpr ⟨perm_inj j i, rfl⟩)

theorem cartan_pair : ∀ i k, innerQ (simpleRoot k) (simpleRoot i) =
    (e7CartanMatrix k i : ℚ) := by
  simp only [innerQ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  decide +kernel

def corootZ (j : Fin 72) (i : Fin 7) (a : Fin 8) : ℤ :=
  let f := fun k => e7CartanMatrix k i * coeffZ (j.val+1) k a
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem reflection_table : ∀ (j : Fin 72) (i : Fin 7) (a : Fin 8) (l : Fin 7),
    coeffZ ((nextState j i).val+1) l (permAt j i a) =
    coeffZ (j.val+1) l a - (if l = i then corootZ j i a else 0) := by
  decide +kernel

def acted (j : ℕ) (h : Fin 8 → ℚ) (a : Fin 8) : ℚ :=
  (∑ l : Fin 7, innerQ (simpleRoot l) h * (coeffZ j l a : ℚ)) / 4

theorem acted_zero (h : Fin 8 → ℚ) (hh : ∑ a, h a = 0) : acted 0 h = h := by
  have h0 : ∀ l a, coeffZ 0 l a = coweight4Z l a := by decide +kernel
  funext a
  nth_rw 2 [cartan_eq_sum_coweights h hh]
  simp only [acted, h0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coweight,
    Finset.sum_div, mul_div_assoc]

theorem acted_step (j : Fin 72) (i : Fin 7) (h : Fin 8 → ℚ) (a : Fin 8) :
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

theorem acted_word (w : List (Fin 7)) (j : Fin 72) (h : Fin 8 → ℚ) :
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

theorem acted_sorted (j : Fin 72) (h : Fin 8 → ℚ)
    (hd : ∀ l, 0 ≤ innerQ (simpleRoot l) h) : Antitone (acted (j.val+1) h) := by
  have hs : ∀ (k : Fin 72) (l : Fin 7) (i : Fin 7),
      coeffZ (k.val+1) l i.succ ≤ coeffZ (k.val+1) l i.castSucc := by decide +kernel
  apply Fin.antitone_iff_succ_le.mpr
  intro a
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ) ≤ 4)
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hs j l a) (hd l)

theorem orbit_sorted (w : List (Fin 7)) (h : Fin 8 → ℚ) (hh : ∑ a, h a = 0)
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

theorem decode_transform (n : ℕ) (j : Fin 73) (h : Fin 8 → ℚ)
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

theorem diagram_exists (h : Fin 8 → ℚ)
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

theorem diag_bad (w v : ℕ) (hb : diagBad w v = true) :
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

theorem ungraded_bad (w v : ℕ) (hb : diagBad w v = true)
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


end
end FormalChemResearch.CoupledCluster.Exterior.Nullcone
