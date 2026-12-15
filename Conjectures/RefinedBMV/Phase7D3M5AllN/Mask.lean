import Expansion

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 1000000

def pack (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, a => a 0 + B * pack B n (fun i => a (i+1))

def digit (B x i : Nat) := x / B ^ i % B

private theorem repunit (B n : Nat) (hb : 1 < B) :
    (B^n - 1) / (B - 1) = pack B n (fun _ => 1) := by
  suffices B^n = (B-1) * pack B n (fun _ => 1) + 1 by
    rw [this, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < B-1)]
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pow_succ, ih, pack]
    have e : B = B-1+1 := by omega
    generalize pack B n (fun _ => 1) = a
    generalize B-1 = c at *
    rw [e]
    ring

theorem pack_mul (B n m : Nat) (a : Nat → Nat) :
    m * pack B n a = pack B n (fun i => m * a i) := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih => rw [pack, pack, Nat.mul_add, Nat.mul_left_comm m B, ih]

theorem pack_add (B n : Nat) (a b : Nat → Nat) :
    pack B n a + pack B n b = pack B n (fun i => a i + b i) := by
  induction n generalizing a b with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, pack, ← ih (fun i => a (i+1)) (fun i => b (i+1))]
    ring

theorem Format.base_gt (f : Format) : 1 < f.base := by
  unfold base
  rw [pow_succ]
  have : 0 < 2^f.width := by positivity
  omega

theorem flat (f : Format) (k : Nat) :
    k * f.ones = pack f.base f.count (fun _ => k) := by
  unfold Format.ones
  rw [repunit _ _ f.base_gt, pack_mul]
  simp

theorem digit_pack {B n : Nat} (hb : 0 < B) (a : Nat → Nat)
    (ha : ∀ i < n, a i < B) (i : Nat) (hi : i < n) :
    digit B (pack B n a) i = a i := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    rw [pack]
    have h := ha 0 (by omega)
    cases i with
    | zero => simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    | succ i =>
      unfold digit
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt h, Nat.zero_add]
      exact ih _ (fun j hj => ha (j+1) (by omega)) i (by omega)

theorem mask_sound (w k n x : Nat) (hk : k < 2^w)
    (h : x &&& pack (2^w) n (fun _ => k) = x) :
    x = pack (2^w) n (digit (2^w) x) ∧ ∀ i < n, digit (2^w) x i ≤ k := by
  induction n generalizing x with
  | zero =>
    simp [pack] at h
    subst x
    simp [pack]
  | succ n ih =>
    rw [pack] at h
    have hp : 0 < 2^w := by positivity
    have hl := congrArg (· % 2^w) h
    simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk] at hl
    have hu := congrArg (· / 2^w) h
    simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hk,
      Nat.zero_add] at hu
    obtain ⟨he, hb⟩ := ih _ hu
    have shift : (fun i => digit (2^w) x (i+1)) = digit (2^w) (x / 2^w) := by
      funext i
      simp only [digit, pow_succ' (2^w), Nat.div_div_eq_div_mul]
    constructor
    · rw [pack, shift, ← he]
      simp [digit, Nat.mod_add_div]
    intro i hi
    cases i with
    | zero =>
      have h' : x % 2^w ≤ k := hl ▸ Nat.and_le_right (m := k) (n := x % 2^w)
      simpa [digit] using h'
    | succ i =>
      have hs := congrFun shift i
      rw [hs]
      exact hb i (by omega)

/-- Addition and nonnegative scaling act on a whole block of lanes.
The bias bound applies to the mathematical digits before any carries. -/

theorem Expansion.nonneg {B n h : ℕ} {f : ℕ → ℝ} {z : ℤ} {v : ℝ}
    (p : Expansion B f n h z v) (hf : ∀ i, 0 ≤ f i) (hb : 2*h < B)
    {a : ℕ → ℕ} (hz : z = (pack B n a : ℤ)) (ha : ∀ i < n, 2*a i < B) : 0 ≤ v := by
  induction n generalizing z v f a with
  | zero => rw [p.empty]
  | succ n ih =>
    obtain ⟨c,q,t,hc,eq,ev,ht⟩ := p.pop
    rw [pack, Nat.cast_add, Nat.cast_mul, eq] at hz
    have h0 := ha 0 (by omega)
    have eq' : q = (pack B n (fun i => a (i+1)) : ℤ) := by
      have e : (B : ℤ) * (q - pack B n (fun i => a (i+1))) = a 0 - c := by
        rw [mul_sub]
        linarith only [hz]
      by_contra hn
      have e' := congrArg Int.natAbs e
      rw [Int.natAbs_mul, Int.natAbs_natCast] at e'
      have := Nat.le_mul_of_pos_right B (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn))
      omega
    rw [eq'] at hz
    have hz' : c = ↑(a 0) := add_right_cancel hz
    rw [ev, hz']
    exact add_nonneg (mul_nonneg (by positivity) (hf 0))
      (ih ht (fun i => hf (i+1)) eq' (fun i hi => ha (i+1) (by omega)))

end RefinedBMV.Phase7H
