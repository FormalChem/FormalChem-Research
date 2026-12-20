import Stage8Universal.Core.LeafDefs

namespace Stage8Universal.D512.Simple
open Stage8Universal.Core
set_option exponentiation.threshold 8000

def radix : Nat := 2^64
def sign : Nat := 2^63
def copies : Nat → Nat
  | 0 => 0
  | n+1 => 1 + radix * copies n

def clear (n a : Nat) := Nat.land a (sign * copies n) == 0

/-- A common upper bound for the biased 64-bit coefficients in a grid row. -/
def upper (n t a : Nat) :=
  let b := t * copies n
  decide (a ≤ b) && (decide (sign ≤ t) || clear n a) && clear n (b-a)

theorem pop {n a : Nat} (h : clear (n+1) a = true) :
    a % radix < sign ∧ clear n (a / radix) = true := by
  have hm : a &&& (sign * copies (n+1)) = 0 := beq_iff_eq.mp h
  have he : sign * copies (n+1) = sign + radix * (sign * copies n) := by
    rw [copies,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
  rw [he] at hm
  have hz := congrArg (fun x : Nat => x.testBit 63) hm
  have hf : (sign + radix * (sign * copies n)).testBit 63 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    change decide ((2^63 + 2^64 * (sign * copies n)) / 2^63 % 2 = 1) = true
    rw [show 2^64 = 2^63*2 by decide +kernel, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (by decide +kernel), Nat.div_self (by decide +kernel)]
    apply decide_eq_true
    omega
  constructor
  · apply Nat.lt_of_not_ge
    intro hh
    have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hh
      (Nat.mod_lt _ (by decide +kernel : 0 < radix))
    rw [radix,Nat.testBit_mod_two_pow] at ht
    simp only [Nat.testBit_and,hf,Bool.and_true,Nat.zero_testBit] at hz
    simp [hz] at ht
  · have eq := congrArg (fun x : Nat => x >>> 64) hm
    have hf : (sign + radix * (sign * copies n))/radix = sign * copies n := by
      rw [Nat.add_mul_div_left _ _ (by decide +kernel),
        Nat.div_eq_of_lt (by decide +kernel : sign < radix),Nat.zero_add]
    change (a &&& (sign + radix * (sign * copies n))) >>> 64 = 0 >>> 64 at eq
    rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at eq
    change (a/radix &&& ((sign + radix * (sign * copies n))/radix)) = 0 at eq
    rw [hf] at eq
    exact beq_iff_eq.mpr eq

theorem upper_le {n t a : Nat} (ht : t < radix) (h : upper n t a = true) :
    ∀ j < n, a / 2^(64*j) % radix ≤ t := by
  induction n generalizing a with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [upper,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    have ha := h.1.1
    have hb := (pop h.2).1
    have hc := (pop h.2).2
    have he : t * copies (n+1) = t + radix * (t * copies n) := by
      rw [copies,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
    have hlt : sign ≤ t ∨ a % radix < sign :=
      h.1.2.imp_right (fun hh => (pop hh).1)
    rw [he] at ha hb hc
    have hr : a % radix ≤ t ∧ (t + radix * (t * copies n) - a)/radix = t * copies n - a/radix ∧
        a/radix ≤ t * copies n := by
      unfold radix sign at *
      omega
    intro j hj
    cases j with
    | zero => simpa using hr.1
    | succ j =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm,← Nat.div_div_eq_div_mul]
      apply ih _ j (by omega)
      rw [hr.2.1] at hc
      simp only [upper,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      exact ⟨⟨hr.2.2,h.1.2.imp_right (fun hh => (pop hh).2)⟩,hc⟩

def lo (z : Box) := if z.inv then Q else z.u
def hi (z : Box) := if z.inv then z.v else Q

def cap (z : Box) :=
  ((2*B*lo z - 9*Q)*Q^2) / (3*hi z*(Q-z.r)*(Q+z.t))

def first (z : Box) := (Q-(z.r:Int))*(-(cap z:Int)) / Q
def second (z : Box) := (Q+(z.t:Int))*first z / Q

def test (z : Box) (g : List Nat) :=
  let t := cap z + sign - B - 220
  decide (z.r ≤ z.t ∧ z.t ≤ Q ∧ z.u ≤ z.v ∧ t < radix ∧ g.length = 61 ∧
    first z ≤ 0 ∧ second z ≤ 0 ∧ 0 ≤ 3*(hi z:Int)*second z + 2*(B:Int)*lo z) &&
    g.all (upper 61 t)

end Stage8Universal.D512.Simple
