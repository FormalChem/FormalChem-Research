module

public import FormalChemResearch.CoupledCluster.Boundary.Evaluation

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior

def prefixSum {R : Type*} [AddMonoid R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => (prefixSum f n) + (f n)

private theorem prefixSum_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = prefixSum f n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [Finset.sum_range_succ, prefixSum, ih]

/- A row of the proposed modular inverse is encoded in base 2^40. Dot products
in a 70-column minor are below 70·10007², so summing packed rows introduces no carries. -/
def radix : ℕ := 2 ^ 40
def packedDigit (x j : ℕ) := (x >>> (40*j)) % radix

private theorem digit_eq (x j : ℕ) : packedDigit x j = x / radix^j % radix := by
  rw [packedDigit, Nat.shiftRight_eq_div_pow, pow_mul]; rfl

def digitBase (r x j : ℕ) := (x / r^j) % r

private theorem sum_digit {n : ℕ} (radix : ℕ) (hr : 0 < radix) (u v : Fin n → ℕ) (j : ℕ)
    (bound : ∀ s ≤ j, ∑ k, u k * digitBase radix (v k) s < radix) :
    digitBase radix (∑ k, u k * v k) j = ∑ k, u k * digitBase radix (v k) j := by
  have splitSum (s : ℕ) : (∑ k, u k * (v k / radix^s)) =
      (∑ k, u k * digitBase radix (v k) s) + radix * ∑ k, u k * (v k / radix^(s+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    simp only [digitBase]
    have h := Nat.mod_add_div (v k / radix^s) radix
    nlinarith [congrArg (u k * ·) h]
  have divSum (s : ℕ) (hs : s ≤ j) : (∑ k, u k * v k) / radix^s =
      ∑ k, u k * (v k / radix^s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), splitSum,
        Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (bound s (by omega)),
        Nat.zero_add]
      simp only [pow_succ]
  unfold digitBase
  rw [divSum j le_rfl, splitSum j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound j le_rfl)]
  rfl

private theorem packed_digit {n : ℕ} (u v : Fin n → ℕ) (j : ℕ)
    (bound : ∀ s ≤ j, ∑ k, u k * packedDigit (v k) s < radix) :
    packedDigit (∑ k, u k * v k) j = ∑ k, u k * packedDigit (v k) j := by
  simp only [digit_eq] at bound ⊢
  exact sum_digit radix (by decide) u v j bound

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => (allBelow p n) && (p n)

theorem allBelow_iff {p : ℕ → Bool} {n : ℕ} :
    allBelow p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact h _ h'
      · exact g
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

def residue (a : ℤ) := Int.toNat (a % 10007)

private theorem cast_residue (a : ℤ) : (residue a : ZMod 10007) = a := by
  have h : (0 : ℤ) ≤ a % 10007 := Int.emod_nonneg _ (by decide)
  rw [residue, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  exact ZMod.intCast_mod a 10007

/-- Each 40-bit field retains fourteen bits for inverse entries and twenty-four
for the integral quotient of a product coefficient by 10007. -/
def inverseMask : ℕ := 0x3fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff0000003fff
def quotientMask : ℕ := 0xffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff
def diagonalWord (i : ℕ) := 1 <<< (40*i)
def quotientWord (i p : ℕ) := (p-diagonalWord i) / 10007

private theorem mask_digit {x m : ℕ} (h : x &&& m = x) (j : ℕ) : packedDigit x j ≤ packedDigit m j := by
  have e : packedDigit (x &&& m) j = packedDigit x j &&& packedDigit m j := by
    simp only [packedDigit, Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n := 40)
  rw [h] at e
  exact e.trans_le Nat.and_le_right

private theorem mask_values : ∀ j : Fin 70, packedDigit inverseMask j = 16383 ∧
    packedDigit quotientMask j = 16777215 := by decide +kernel

private theorem diagonal_digit (i j : ℕ) :
    packedDigit (diagonalWord i) j = if i=j then 1 else 0 := by
  rw [digit_eq, diagonalWord, Nat.shiftLeft_eq, one_mul, pow_mul]
  change radix^i / radix^j % radix = _
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
    simp [h.ne]
  · simp [radix]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [hk,show j+1+k = j+(k+1) by omega,pow_add,Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < radix) j),
      pow_succ,Nat.mul_mod_left]
    simp

def rowTerm (a : ℤ) (b : ℕ) := residue a * b
private theorem rowTerm_eq (a : ℤ) (b : ℕ) : rowTerm a b = residue a * b := rfl

def packedOK (n : ℕ) (entry : ℕ → ℕ → ℤ) (b products : ℕ → ℕ) :=
  allBelow (fun i =>
    let q := quotientWord i (products i)
    (prefixSum (fun k => rowTerm (entry i k) (b k)) n == products i) &&
    ((b i &&& inverseMask == b i) && ((q &&& quotientMask == q) &&
    (diagonalWord i + 10007*q == products i)))) n

theorem packed_right_inverse {n : ℕ} (hn : n ≤ 70)
    {entry : ℕ → ℕ → ℤ} {b products : ℕ → ℕ} (h : packedOK n entry b products = true) :
    (Int.castRingHom (ZMod 10007)).mapMatrix
      (Matrix.of (fun i j : Fin n => entry i j)) *
      (Matrix.of (fun i j : Fin n => (packedDigit (b i.val) j : ZMod 10007))) = 1 := by
  have H := allBelow_iff.mp h
  have row (i : Fin n) := Bool.and_eq_true_iff.mp (H i i.isLt)
  have masks (i : Fin n) := Bool.and_eq_true_iff.mp (row i).2
  have quot (i : Fin n) := Bool.and_eq_true_iff.mp (masks i).2
  ext i j
  let u (k : Fin n) := residue (entry i k)
  let v (k : Fin n) := (b k.val)
  have bound (s : ℕ) (hs : s ≤ j) : ∑ k, u k * packedDigit (v k) s < radix := by
    have hs' : s < n := lt_of_le_of_lt hs j.isLt
    calc
      _ ≤ ∑ _ : Fin n, 10007 * 16383 := by
        apply Finset.sum_le_sum
        intro k _
        apply Nat.mul_le_mul
        · dsimp [u, residue]; have := Int.emod_lt_of_pos (entry i k) (by decide : (0:ℤ)<10007); omega
        · exact (mask_digit (beq_iff_eq.mp (masks k).1) s).trans_eq (mask_values ⟨s,hs'.trans_le hn⟩).1
      _ < radix := by simp [radix]; omega
  have r : ∑ k, u k * v k = (products i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => residue (entry i k) * (b k)), prefixSum_eq]
    simpa only [rowTerm_eq] using (beq_iff_eq.mp (row i).1)
  have hj := (packed_digit u v j bound).symm
  rw [r] at hj
  let q := quotientWord i (products i)
  have qbound (s : ℕ) (hs : s ≤ j) : packedDigit q s ≤ 16777215 :=
    (mask_digit (beq_iff_eq.mp (quot i).1) s).trans_eq (mask_values ⟨s,(hs.trans_lt j.isLt).trans_le hn⟩).2
  have pd := packed_digit (![1,10007] : Fin 2 → ℕ) ![diagonalWord i,q] j (fun s hs => by
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.sum_univ_zero,add_zero,one_mul,diagonal_digit]
    have hb := qbound s hs
    split <;> unfold radix <;> omega)
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,
    add_zero,one_mul,diagonal_digit] at pd
  have prod : diagonalWord i + 10007*q = products i := beq_iff_eq.mp (quot i).2
  have val : packedDigit (products i.val) j % 10007 = (if i.val = j.val then 1 else 0) := by
    rw [← prod,pd,Nat.add_mul_mod_self_left]; split <;> decide
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k : Fin n, (entry i k : ZMod 10007) * (packedDigit (b k.val) j : ZMod 10007)) = _
  simp_rw [← cast_residue (entry i _), ← Nat.cast_mul]
  rw [← Nat.cast_sum, hj, ← ZMod.natCast_mod, val]
  split <;> simp_all [Fin.ext_iff]

theorem rank_lower_of_packed {K : Type*} [Field K] [CharZero K] {m w n : ℕ} (A : Matrix (Fin m) (Fin w) ℤ)
    (r : Fin n → Fin m) (c : Fin n → Fin w) (entry : ℕ → ℕ → ℤ)
    (he : ∀ i j : Fin n, entry i j = A (r i) (c j)) (hn : n ≤ 70)
    (b p : ℕ → ℕ) (h : packedOK n entry b p = true) :
    n ≤ (A.map (Int.castRingHom K)).rank := by

  let M := Matrix.of (fun i j : Fin n => entry i j)
  have hi : M.det ≠ 0 := by
    intro hz
    have hc := congrArg Matrix.det (packed_right_inverse hn h)
    rw [Matrix.det_mul, ← RingHom.map_det] at hc
    change (Int.castRingHom (ZMod 10007)) M.det * _ = _ at hc
    rw [hz, map_zero, zero_mul, Matrix.det_one] at hc
    exact (by decide : (0 : ZMod 10007) ≠ 1) hc
  have hk : ((Int.castRingHom K).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]; change (M.det : K) ≠ 0; exact_mod_cast hi
  have hM : (A.map (Int.castRingHom K)).submatrix r c =
      (Int.castRingHom K).mapMatrix (Matrix.of (fun i j : Fin n => entry i j)) := by
    ext i j; change (A (r i) (c j) : K) = (entry i j : K); rw [he]
  have hR := Matrix.rank_submatrix_le (A.map (Int.castRingHom K)) r c
  rw [hM, Matrix.rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hk),
    Fintype.card_fin] at hR
  exact hR

/-- Independent integral kernel vectors give an upper bound after scalar extension. -/
theorem rank_upper_of_integer_kernel {K : Type*} [Field K] [CharZero K]
    {m w s d : ℕ} (A : Matrix (Fin m) (Fin w) ℤ) (B : Matrix (Fin w) (Fin s) ℤ)
    (hzero : A * B = 0) (hminor : s ≤ (B.map (Int.castRingHom K)).rank) (hsize : w ≤ d+s) :
    (A.map (Int.castRingHom K)).rank ≤ d := by
  have he : (A.map (Int.castRingHom K)) * (B.map (Int.castRingHom K)) = 0 := by
    rw [← Matrix.map_mul, hzero, Matrix.map_zero _ (map_zero _)]
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero he
  rw [Fintype.card_fin] at h
  change (A.map (Int.castRingHom K)).rank + (B.map (Int.castRingHom K)).rank ≤ w at h
  omega

end FormalChemResearch.CoupledCluster.Exterior
