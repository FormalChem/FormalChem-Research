import Stage8Universal.Core.Rows
import Stage8Universal.Core.Partition

namespace Stage8Universal.Core.Bisect
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 300000

def R : Nat := 2^64
def H : Nat := 2^63
def digit (x i : Nat) := x / R^i % R
def Fits (x : Nat) := ∀ i, digit x i < H

theorem digit_shift (x s i : Nat) : digit (x >>> (64*s)) i = digit x (s+i) := by
  rw [digit,digit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_add,R,Nat.pow_mul]

theorem digit_push (x s i : Nat) : digit (x <<< (64*s)) i =
    if s ≤ i then digit x (i-s) else 0 := by
  rw [digit,Nat.shiftLeft_eq,Nat.pow_mul]
  change x*R^s / R^i % R = _
  have hr : 0 < R := by decide +kernel
  split
  next h =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.pow_add,Nat.add_sub_cancel_left,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.pow_pos hr)]
    rfl
  next h =>
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ s by omega)
    rw [ht,Nat.pow_add,Nat.pow_succ,
      show x * (R^i * R * R^t) = R^i * (R * (x * R^t)) by ac_rfl,
      Nat.mul_div_cancel_left _ (Nat.pow_pos hr),Nat.mul_mod_right]

theorem digit_and (x y i : Nat) : digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit,R,← Nat.pow_mul,← Nat.shiftRight_eq_div_pow,← Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_and_distrib]
  rw [Nat.and_assoc,Nat.and_assoc,Nat.and_comm (2^64-1), Nat.and_assoc,Nat.and_self]

theorem digit_or (x y i : Nat) : digit (x ||| y) i = digit x i ||| digit y i := by
  simp only [digit,R,← Nat.pow_mul,← Nat.shiftRight_eq_div_pow,← Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_or_distrib,Nat.and_or_distrib_right]

private theorem next (x i : Nat) : digit x (i+1) = digit (x/R) i := by
  rw [digit,digit,Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm R]

theorem digit_add {x y : Nat} (hx : Fits x) (hy : Fits y) (i : Nat) :
    digit (x+y) i = digit x i + digit y i := by
  induction i generalizing x y with
  | zero =>
    have a := hx 0
    have b := hy 0
    simp only [digit,Nat.pow_zero,Nat.div_one] at a b ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by unfold H R at *; omega)]
  | succ i ih =>
    have a := hx 0
    have b := hy 0
    simp only [digit,Nat.pow_zero,Nat.div_one] at a b
    have he : (x+y)/R = x/R+y/R := by unfold H R at *; omega
    rw [next,next x,next y,he]
    exact ih (fun j => by rw [← next]; exact hx _) (fun j => by rw [← next]; exact hy _)

def many (w n : Nat) := (2^(w*n)-1)/(2^w-1)
def mask := (H-1)*many 64 (63*62)

private theorem digit_mask : every (fun i => digit mask i == H-1) (63*62) = true := by
  decide +kernel

def half (s x : Nat) := ((x + (x >>> (64*s))) >>> 1) &&& mask

theorem digit_half {x : Nat} (hx : Fits x) {i : Nat} (hi : i < 63*62) (s : Nat) :
    digit (half s x) i = (digit x i + digit x (s+i))/2 := by
  let z := x + (x >>> (64*s))
  have ht : Fits (x >>> (64*s)) := fun j => by rw [digit_shift]; exact hx _
  have hm := every_of_lt digit_mask hi
  rw [beq_iff_eq] at hm
  unfold half
  rw [digit_and,hm,H,Nat.and_two_pow_sub_one_eq_mod,← digit_shift x s i,← digit_add hx ht]
  change digit (z >>> 1) i % 2^63 = digit z i / 2
  rw [digit,digit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_comm,
    ← Nat.div_div_eq_div_mul, Nat.mod_mod_of_dvd _ (by decide +kernel : 2^63 ∣ R)]
  exact (Nat.mod_mul_right_div_self _ 2 (2^63)).symm


theorem fits_half (s x : Nat) : Fits (half s x) := by
  intro i
  rw [half,digit_and]
  apply Nat.lt_of_le_of_lt Nat.and_le_right
  by_cases hi : i < 63*62
  · have hh := every_of_lt digit_mask hi
    rw [beq_iff_eq] at hh
    rw [hh,H]
    omega
  · have ht : mask < R^i := Nat.lt_of_lt_of_le (by decide +kernel : mask < R^(63*62))
      (Nat.pow_le_pow_right (by decide +kernel) (by omega))
    rw [digit,Nat.div_eq_of_lt ht,Nat.zero_mod]
    decide +kernel

def degree (v : Bool) : Nat := if v then 61 else 62
def step (v : Bool) : Nat := if v then 63 else 1
def addr (v : Bool) (j i : Nat) : Nat := if v then j+63*i else i+63*j
def frontMask (v : Bool) : Nat :=
  if v then 2^(64*63)-1 else (R-1)*many (64*63) 62

private def maskOK (v : Bool) :=
  every (fun j => every (fun i =>
    digit (frontMask v) (addr v j i) == if i = 0 then R-1 else 0)
      (degree v + 1)) (degree (!v) + 1)

private theorem mask_ok (v : Bool) : maskOK v = true := by
  cases v
  · decide +kernel
  · decide +kernel

private theorem front_digit {v : Bool} {j i : Nat} (hj : j ≤ degree (!v)) (hi : i ≤ degree v) :
    digit (frontMask v) (addr v j i) = if i = 0 then R-1 else 0 := by
  have hh := mask_ok v
  unfold maskOK at hh
  have h := every_of_lt hh (Nat.lt_succ_of_le hj)
  have e := every_of_lt h (Nat.lt_succ_of_le hi)
  exact beq_iff_eq.mp e

def pick (v : Bool) (k x : Nat) := x &&& (frontMask v <<< (64*(step v*k)))

theorem pick_digit {v : Bool} {j i : Nat} (hj : j ≤ degree (!v)) (hi : i ≤ degree v)
    (k x : Nat) (hk0 : k ≤ degree v) :
    digit (pick v k x) (addr v j i) = if i = k then digit x (addr v j i) else 0 := by
  rw [pick,digit_and,digit_push]
  by_cases hk : k ≤ i
  · have h1 : step v*k ≤ addr v j i := by cases v <;> simp [addr,step] <;> omega
    have h2 : addr v j i - step v*k = addr v j (i-k) := by
      cases v <;> simp [addr,step] <;> omega
    rw [ite_eq_left h1,h2,front_digit hj (by omega)]
    by_cases he : i = k
    · rw [ite_eq_left he,ite_eq_left (by omega : i-k = 0),R,Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show digit x (addr v j i) < 2^64 from Nat.mod_lt _ (by decide +kernel))]
    · rw [ite_eq_right he,ite_eq_right (by omega : i-k ≠ 0),Nat.and_zero]
  · have h : k ≠ i := by omega
    rw [ite_eq_right (Ne.symm h)]
    cases v with
    | true =>
      have h1 : ¬step true * k ≤ addr true j i := by
        simp [degree] at hj
        simp [addr,step]
        omega
      rw [ite_eq_right h1,Nat.and_zero]
    | false =>
      by_cases hl : step false*k ≤ addr false j i
      · have ht : k ≤ 62 := hk0
        have hj' : j ≤ 61 := hj
        have hj0 : j ≠ 0 := by simp [step,addr] at hl; omega
        have h1 : addr false j i-step false*k = addr false (j-1) (63+i-k) := by
          simp only [addr,step,Bool.false_eq_true,↓reduceIte]
          omega
        have hne : 63+i-k ≠ 0 := by omega
        rw [ite_eq_left hl,h1,front_digit (by change j-1 ≤ 61; omega)
          (by change 63+i-k ≤ 62; omega),ite_eq_right hne,Nat.and_zero]
      · rw [ite_eq_right hl,Nat.and_zero]

end Stage8Universal.Core.Bisect

