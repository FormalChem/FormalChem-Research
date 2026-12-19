import Stage8Universal.Core.LeafDefs

namespace Stage8Universal.Core.Packed

set_option exponentiation.threshold 1000
/- Binomial-weighted Bernstein coefficients are stored in increasing order
   with the radial index varying fastest. Bit 415 is the sign bit. -/
def X : Nat := 2^416
def stride := 416*63
def Y : Nat := 1 <<< stride
def q : Nat := 32768

def flags (n : Nat) := ((X^n - 1) / (X-1)) * 2^415

def nonnegative (n a b : Nat) : Bool :=
  let delta := Nat.sub a b
  decide (b ≤ a) && (Nat.land delta (flags n) == 0)

def lane (a i : Nat) := (a / X^i) % X

private theorem flags_succ (n : Nat) : flags (n+1) = 2^415 + X * flags n := by
  have hx : 0 < X-1 := by decide +kernel
  have h : ∀ m : Nat, (X^m - 1) / (X-1) * (X-1) = X^m - 1 := by
    intro m
    apply Nat.div_mul_cancel
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := Nat.pow_pos (n := m) (show 0 < X by decide +kernel)
      rw [Nat.pow_succ, Nat.mul_comm]
      have eq : X*X^m-1 = X*(X^m-1)+(X-1) := by
        rw [Nat.mul_sub, Nat.mul_one]
        have := Nat.mul_le_mul_left X hm
        omega
      rw [eq]
      exact Nat.dvd_add (Nat.dvd_trans ih (Nat.dvd_mul_left _ _)) (Nat.dvd_refl _)
  have he : (X^(n+1)-1)/(X-1) = 1 + X*((X^n-1)/(X-1)) := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, h, Nat.mul_sub, Nat.mul_one,
        Nat.pow_succ, Nat.mul_comm (X^n)]
    have := Nat.mul_le_mul_left X (Nat.pow_pos (n := n) (show 0 < X by decide +kernel))
    omega
  unfold flags
  rw [he, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

def belowSign (n b : Nat) := Nat.land b (flags n) == 0

private theorem unflag {n b : Nat} (hm : b &&& flags (n+1) = 0) :
    b % X < 2^415 ∧ (b/X &&& flags n) = 0 := by
  have hz := congrArg (fun z : Nat => z.testBit 415) hm
  have hf : (flags (n+1)).testBit 415 = true := by
    rw [flags_succ, Nat.testBit_eq_decide_div_mod_eq]
    change decide ((2^415 + 2^416 * flags n) / 2^415 % 2 = 1) = true
    rw [show 2^416 = 2^415*2 by decide +kernel, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (by decide +kernel), Nat.div_self (by decide +kernel)]
    apply decide_eq_true
    omega
  constructor
  · apply Nat.lt_of_not_ge
    intro hh
    have hu' := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hh
      (Nat.mod_lt _ (by decide +kernel : 0 < X))
    rw [X, Nat.testBit_mod_two_pow] at hu'
    simp only [Nat.testBit_and, hf, Bool.and_true, Nat.zero_testBit] at hz
    simp [hz] at hu'
  · have eq := congrArg (fun x : Nat => x >>> 416) hm
    have hf : flags (n+1)/X = flags n := by
      rw [flags_succ, Nat.add_mul_div_left _ _ (by decide +kernel),
        Nat.div_eq_of_lt (by decide +kernel : 2^415 < X), Nat.zero_add]
    change (b &&& flags (n+1)) >>> 416 = 0 >>> 416 at eq
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at eq
    change (b/X &&& flags (n+1)/X) = 0 at eq
    rwa [hf] at eq

private theorem lane_next (x j : Nat) : lane x (j+1) = lane (x/X) j := by
  simp only [lane, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm X]

theorem belowSign_bound {n b : Nat} (h : belowSign n b = true) :
    ∀ j < n, lane b j ≤ 2^415 := by
  induction n generalizing b with
  | zero => intro j hj; omega
  | succ n ih =>
    obtain ⟨hl, ht⟩ := unflag (n := n) (b := b) (beq_iff_eq.mp h)
    intro j hj
    cases j with
    | zero => simpa only [lane, Nat.pow_zero, Nat.div_one] using Nat.le_of_lt hl
    | succ j =>
      rw [lane_next]
      exact ih (beq_iff_eq.mpr ht) j (by omega)

private theorem goodHead (a b n : Nat) (h : nonnegative (n+1) a b = true)
    (hb : b % X ≤ 2^415) :
    b % X ≤ a % X ∧ (a-b) / X = a/X - b/X := by
  simp only [nonnegative, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have h1 : b ≤ a := h.1
  have hm : (a-b) &&& flags (n+1) = 0 := h.2
  have hu := (unflag hm).1
  have h2 := Nat.div_add_mod a X
  have h3 := Nat.div_add_mod b X
  have h4 := Nat.div_add_mod (a-b) X
  have h5 := Nat.mod_lt a (by decide +kernel : 0 < X)
  unfold X at *
  omega

/-- If the subtrahend fits below the sign bit, a negative difference
    cannot be hidden by a borrow from the preceding lane. -/
theorem lane_le {a b n i : Nat} (h : nonnegative n a b = true)
    (hb : ∀ j < n, lane b j ≤ 2^415) (hi : i < n) :
    lane b i ≤ lane a i := by
  induction n generalizing a b i with
  | zero => omega
  | succ n ih =>
    have hb0 := hb 0 (by omega)
    simp only [lane, Nat.pow_zero, Nat.div_one] at hb0
    obtain ⟨hl, he⟩ := goodHead a b n h hb0
    cases i with
    | zero => simpa only [lane, Nat.pow_zero, Nat.div_one] using hl
    | succ i =>
      rw [lane_next, lane_next]
      refine ih ?_ (fun j hj => by rw [← lane_next]; exact hb _ (by omega)) (by omega)
      simp only [nonnegative, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
      refine ⟨Nat.div_le_div_right h.1, ?_⟩
      have hm : (a-b) &&& flags (n+1) = 0 := h.2
      have eq := (unflag hm).2
      rw [he] at eq
      exact eq

/-- Evaluate a nonnegative row polynomial at an integer. -/
def evaluate (t : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => a + t * evaluate t xs

/-- The right half in homogeneous coordinates is (1, 1+2Y).
    Process two adjacent powers per step. -/
def split : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: b :: xs =>
    let z := split xs
    let first := Nat.add a (Nat.add b (Nat.shiftLeft b (stride+1)))
    let top := Nat.add (Nat.shiftLeft z (stride+2)) (Nat.shiftLeft z (2*stride+2))
    Nat.add (Nat.add first z) top

def pack : List Nat → Nat
  | [] => 0
  | a :: xs => Nat.add a (Nat.shiftLeft (pack xs) stride)

theorem pack_eq (xs : List Nat) : pack xs = evaluate Y xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a + (pack xs <<< stride) = a + (1 <<< stride) * evaluate Y xs
    rw [ih, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm]

theorem split_eq (xs : List Nat) : split xs = evaluate (1 + 2*Y) xs := by
  induction xs using split.induct with
  | case1 => rfl
  | case2 a => simp only [split, evaluate, Nat.mul_zero, Nat.add_zero]
  | case3 a b xs ih =>
    change a + (b + (b <<< (stride+1))) + split xs +
      ((split xs <<< (stride+2)) + (split xs <<< (2*stride+2))) =
      a + (1+2*Y)*(b + (1+2*Y)*evaluate (1+2*Y) xs)
    rw [ih]
    unfold Y
    generalize stride = d
    rw [show 2*d = d+d by omega]
    simp only [Nat.shiftLeft_eq, Nat.pow_add, Nat.pow_one, Nat.one_mul]
    grind

/-- For degree 60, the j-th input row is
    ∑ᵢ choose(60,i) choose(60,j) (B + err + gᵢⱼ) Xⁱ.
    The endpoint denominator is q, with the two radial endpoints r,t. -/
def base (r t : Nat) := (q-r+(q-t)*X)*(q+r+(q+t)*X)*(6*q)
def clearDirect (u v : Nat) := (u+v*Y)^8

/-- Common denominator 3 q³ v⁸ 2⁶¹. The profile already contains the
    two binomial factors at bidegree (10,8). -/
def positive (u v : Nat) (h : List Nat) :=
  let p := (1+X)^52*(1+Y)^60
  let e := p + (p <<< stride)
  let a := 2*B*q^2*(u+v*Y)*(1+X)^10*p <<< 61
  pack h * e * (3*q^3*v^8 <<< 61) + a * clearDirect u v

def negative (u v z : Nat) := (z + (z <<< stride)) * clearDirect u v

def compareProfile (u v : Nat) (h : List Nat) (z : Nat) :=
  belowSign (63*70) (negative u v z) &&
    nonnegative (63*70) (positive u v h) (negative u v z)

def directRight (r t u v : Nat) (g h : List Nat) :=
  compareProfile u v h (base r t * split g)

theorem directRight_le {r t u v i : Nat} {g h : List Nat}
    (ok : directRight r t u v g h = true)
    (hi : i < 63*70) :
    lane (negative u v (base r t * evaluate (1+2*Y) g)) i ≤ lane (positive u v h) i := by
  rw [← split_eq]
  obtain ⟨bound, hle⟩ := Bool.and_eq_true_iff.mp ok
  exact lane_le hle (belowSign_bound bound) hi

end Stage8Universal.Core.Packed
