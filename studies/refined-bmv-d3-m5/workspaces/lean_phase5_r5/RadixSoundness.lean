import WordKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Balanced radix words

`horner` gives the exact signed value at any chosen base. The integer
`laneCheck` splits a word into blocks recursively, then checks each digit
against the midpoint. The degree of the polynomial need not be known in
advance. At a leaf the bound applies to the entire residual word.

`laneCheck_sound` requires a strict bound on each signed coefficient.
`packed_trace` derives this bound from the input mass and the affine rates.
The bound is checked anew at the working radix of each column. -/

namespace RefinedBMV.Phase5R5

/-! ## Little-endian Horner evaluation (the source-word semantics) -/

/-- Evaluate a digit list as a base-`b` polynomial, least-significant first. -/
def horner (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + b * horner b ds

/-- Splitting/joining a digit list preserves the value: the left (low) block
plus the right (high) block shifted by `l.length` digits.  This is the
fixed-width re-encoding invariance. -/
theorem horner_append (b : ℤ) (l r : List ℤ) :
    horner b (l ++ r) = horner b l + b ^ l.length * horner b r := by
  induction l generalizing r with
  | nil => simp [horner]
  | cons d l ih =>
      rw [List.cons_append]
      change d + b * horner b (l ++ r) =
        (d + b * horner b l) + b ^ (l.length + 1) * horner b r
      rw [ih, pow_succ]
      ring

/-- Adaptive width change: two adjacent base-`b` digits merge into one base-`b²`
digit without changing the represented value. -/
theorem horner_merge (b : ℤ) (c0 c1 : ℤ) :
    horner (b * b) [c0 + b * c1] = horner b [c0, c1] := by
  simp [horner]

/-! ## Zero-lane pruning -/

/-- A block whose every digit is zero evaluates to zero in any base.  This is
exactly the "identically zero" precondition that must hold before a lane is
pruned. -/
theorem horner_zero {b : ℤ} {ds : List ℤ} (hz : ∀ d ∈ ds, d = 0) :
    horner b ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      have hd : d = 0 := hz d (by simp)
      have hds : horner b ds = 0 := ih (fun e he => hz e (by simp [he]))
      simp [horner, hd, hds]

/-- Dropping a zero *high* block does not change the represented value: the
pruned high lane contributes `b^(rest.length) * 0 = 0`. -/
theorem horner_drop_zero_high {b : ℤ} {rest zeros : List ℤ}
    (hz : ∀ d ∈ zeros, d = 0) :
    horner b (rest ++ zeros) = horner b rest := by
  rw [horner_append]
  rw [horner_zero (b := b) hz]
  simp

/-! ## Batched packing with no cross-lane borrow -/

/-- Little-endian pack of `ℕ` entries at width `w` bits per lane. -/
def packLE (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => v + 2 ^ w * packLE w vs

/-- The lowest lane is exactly the first entry when it fits in `w` bits. -/
theorem packLE_mod_base (w : ℕ) (v rest : ℕ) (hv : v < 2 ^ w) :
    (v + 2 ^ w * rest) % (2 ^ w) = v := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

/-- The higher lanes are exactly the tail, with no borrow from the first entry. -/
theorem packLE_div_base (w : ℕ) (v rest : ℕ) (hv : v < 2 ^ w) :
    (v + 2 ^ w * rest) / (2 ^ w) = rest := by
  have hpow : 0 < 2 ^ w := by positivity
  rw [Nat.add_mul_div_left v rest hpow, Nat.div_eq_of_lt hv]
  simp

/-- If every entry fits in `w` bits, the packed word needs strictly fewer than
`(2^w)^length` values: no lane can overflow into its neighbor, so extraction
and re-packing are inverses and there is no cross-lane borrow. -/
theorem packLE_lt_pow (w : ℕ) {vals : List ℕ} (hb : ∀ v ∈ vals, v < 2 ^ w) :
    packLE w vals < (2 ^ w) ^ vals.length := by
  induction vals with
  | nil => norm_num [packLE]
  | cons v vs ih =>
      have hv : v < 2 ^ w := hb v (by simp)
      have hvs : packLE w vs < (2 ^ w) ^ vs.length :=
        ih (fun e he => hb e (by simp [he]))
      calc
        packLE w (v :: vs) = v + 2 ^ w * packLE w vs := rfl
        _ < 2 ^ w + 2 ^ w * packLE w vs := Nat.add_lt_add_right hv _
        _ = 2 ^ w * (packLE w vs + 1) := by rw [Nat.mul_add, mul_one, Nat.add_comm]
        _ ≤ 2 ^ w * (2 ^ w) ^ vs.length := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hvs)
        _ = (2 ^ w) ^ (v :: vs).length := by rw [List.length_cons, pow_succ, Nat.mul_comm]

/-- The remainder before removing the midpoint bias is nonnegative. -/
theorem signedDigit_mem (w : ℕ) (n : ℕ) :
    (0 : ℤ) ≤ (((n + 2 ^ w / 2) % (2 ^ w) : ℕ) : ℤ) := by
  exact_mod_cast Nat.zero_le ((n + 2 ^ w / 2) % (2 ^ w))

/-- The balanced signed digit is strictly below `2^w` (and `≥ -(2^w)`), so the
digit always fits in the lane width. -/
theorem signedDigit_lt_base (w : ℕ) (n : ℕ) :
    (((n + 2 ^ w / 2) % (2 ^ w) : ℕ) : ℤ) - (2 ^ w / 2 : ℕ) < (2 ^ w : ℤ) := by
  have hm : (n + 2 ^ w / 2) % (2 ^ w) < 2 ^ w :=
    Nat.mod_lt _ (by positivity : 0 < 2 ^ w)
  have hmz : (((n + 2 ^ w / 2) % (2 ^ w) : ℕ) : ℤ) < (2 ^ w : ℤ) := by
    exact_mod_cast hm
  have hsub : (((n + 2 ^ w / 2) % (2 ^ w) : ℕ) : ℤ) - (2 ^ w / 2 : ℕ) ≤
      (((n + 2 ^ w / 2) % (2 ^ w) : ℕ) : ℤ) :=
    sub_le_self _ (by exact_mod_cast Nat.zero_le (2 ^ w / 2))
  linarith

theorem laneCheck_digits {b d z : ℕ} (hb : 2 ≤ b)
    (h : laneCheck b (b / 2) d z = true) (i : ℕ) :
    z / b ^ i % b < b / 2 := by
  induction d generalizing z i with
  | zero =>
    simp only [laneCheck, Nat.ble_eq] at h
    have := (Nat.mod_le (z / b ^ i) b).trans (Nat.div_le_self _ _)
    omega
  | succ d ih =>
    change (Nat.beq z 0 || (laneCheck b (b / 2) d (z % (b ^ 2 ^ d)) &&
      laneCheck b (b / 2) d (z / (b ^ 2 ^ d)))) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with rfl | ⟨hl,hr⟩
    · simp only [Nat.zero_div, Nat.zero_mod]; omega
    by_cases hi : i < 2 ^ d
    · have ht := ih hl i
      have he : b ^ 2 ^ d = b ^ i * b ^ (2 ^ d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi.le]
      rw [he, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
        (dvd_pow_self b (by omega : 2 ^ d - i ≠ 0))] at ht
      exact ht
    · have ht := ih hr (i - 2 ^ d)
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (by omega)] at ht
      exact ht

/-- Balanced coefficients inside the strict half-base bound cannot hide a
negative coefficient by borrowing from the next lane. -/
theorem horner_digits_nonneg {b z : ℕ} {cs : List ℤ} (hb : 2 ≤ b)
    (he : horner b cs = (z : ℤ))
    (hbnd : ∀ a ∈ cs, 2 * a.natAbs < b)
    (hd : ∀ i : ℕ, z / b ^ i % b < b / 2) :
    ∀ a ∈ cs, 0 ≤ a := by
  induction cs generalizing z with
  | nil => simp
  | cons c cs ih =>
    have hc := hbnd c (by simp)
    have hlo := hd 0
    simp only [pow_zero, Nat.div_one] at hlo
    have hm : c % (b : ℤ) = ((z % b : ℕ) : ℤ) := by
      rw [Int.natCast_emod, ← he, horner, Int.add_mul_emod_self_left]
    have hn : 0 ≤ c := by
      by_contra! hneg
      have hcm : (c + b) % (b : ℤ) = c + b := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod_right, hm] at hcm
      omega
    rw [Int.emod_eq_of_lt hn (by omega)] at hm
    have htail : horner b cs = ((z / b : ℕ) : ℤ) := by
      have hz := congrArg (fun v : ℕ => (v : ℤ)) (Nat.mod_add_div z b)
      push_cast at hz
      rw [horner, hm, ← hz] at he
      exact mul_left_cancel₀ (by omega : (b : ℤ) ≠ 0) (add_left_cancel he)
    have ht := ih htail (fun a ha => hbnd _ (List.mem_cons_of_mem _ ha)) (by
      intro i
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hd _)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact hn
    · exact ht a h

theorem laneCheck_sound {b d z : ℕ} {cs : List ℤ} (hb : 2 ≤ b)
    (he : horner b cs = (z : ℤ))
    (hbnd : ∀ a ∈ cs, 2 * a.natAbs < b)
    (h : laneCheck b (b / 2) d z = true) :
    ∀ a ∈ cs, 0 ≤ a :=
  horner_digits_nonneg hb he hbnd (laneCheck_digits hb h)

#print axioms horner_append
#print axioms horner_merge
#print axioms horner_zero
#print axioms horner_drop_zero_high
#print axioms packLE_mod_base
#print axioms packLE_div_base
#print axioms packLE_lt_pow
#print axioms signedDigit_mem
#print axioms signedDigit_lt_base

end RefinedBMV.Phase5R5
