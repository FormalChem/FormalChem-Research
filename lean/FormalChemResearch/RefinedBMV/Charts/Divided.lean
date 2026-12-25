module

public import FormalChemResearch.RefinedBMV.Weights

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Clearing
open PowerSeries
noncomputable section

def discr {R : Type} [CommRing R] (b c : R) := (b-1)*(b*c-1)*(b*c-b)

def rising {R : Type} [CommRing R] (t : R) : ℕ → R
  | 0 => 1
  | d+1 => rising t d * (t+d+1)

def endpoint {R : Type} [CommRing R] (N b c : R) (l d : ℕ) :=
  (24 / d.factorial : ℕ) * rising (N+l) d * discr b c ^ d

def divided {R : Type} [CommRing R] (N b c X Y : R) :
    ℕ → ℕ → ℕ → ℕ → ℕ → R
  | 0, l, i, j, _ =>
    endpoint N b c l 0 *
      (if i ≠ 0 then 1 else if j ≠ 0 then X*b^l else X*Y*(b*c)^l)
  | d+1, l, i+1, j, k+1 =>
    (b-1)*(b*c-b)*(divided N b c X Y d (l+1) i j (k+1) -
      divided N b c X Y d (l+1) (i+1) j k)
  | d+1, l, i+1, j+1, 0 =>
    (b*c-1)*(b*c-b)*(divided N b c X Y d (l+1) i (j+1) 0 -
      divided N b c X Y d (l+1) (i+1) j 0)
  | d+1, l, 0, j+1, k+1 =>
    (b-1)*(b*c-1)*(divided N b c X Y d (l+1) 0 j (k+1) -
      divided N b c X Y d (l+1) 0 (j+1) k)
  | d+1, l, _i+1, 0, 0 => endpoint N b c l (d+1)
  | d+1, l, 0, _j+1, 0 => endpoint N b c l (d+1) * (X*b^l)
  | d+1, l, 0, 0, _ => endpoint N b c l (d+1) * (X*Y*(b*c)^l)

theorem difference (a b : ℝ) (f : PowerSeries ℝ) (n : ℕ) :
    coeff (n+1) (geom b*f) - coeff (n+1) (geom a*f) =
      (b-a)*coeff n (geom a*geom b*f) := by
  have h := geom_step a (geom b*f) n
  have k := geom_step b (geom a*f) n
  rw [← mul_assoc] at h
  rw [← mul_assoc,mul_comm (geom b) (geom a)] at k
  linarith

theorem rising_choose (n d : ℕ) :
    rising (n:ℝ) d = d.factorial * ((n+d).choose d : ℝ) := by
  induction d with
  | zero => simp [rising]
  | succ d ih =>
    rw [rising,ih,Nat.factorial_succ,Nat.cast_mul,Nat.add_succ]
    have h := Nat.add_one_mul_choose_eq (n+d) d
    push_cast
    have e := congrArg (fun t : ℕ => (t:ℝ)) h
    push_cast at e
    linear_combination (d.factorial:ℝ)*e

theorem endpoint_value (b c : ℝ) (n l d : ℕ) (hd : d ≤ 4) :
    endpoint (n:ℝ) b c l d =
      24 * discr b c ^ d * ((n+l+d).choose d:ℝ) := by
  have h : (24/d.factorial:ℕ)*d.factorial = 24 := by
    interval_cases d <;> decide
  have e : ((24/d.factorial:ℕ):ℝ)*d.factorial = 24 := by exact_mod_cast h
  rw [endpoint,← Nat.cast_add,rising_choose]
  linear_combination ((n+l+d).choose d:ℝ)*discr b c^d*e

def poles (b c : ℝ) (i j k : ℕ) := geom (1:ℝ)^i * geom b^j * geom (b*c)^k

private theorem drop_poles (a t u : ℝ) (f p q r : PowerSeries ℝ)
    (hp : p = geom t*f) (hq : q = geom a*f) (hr : r = geom a*geom t*f)
    (v w : ℝ) (h : w = u * (t-a)) (n : ℕ) :
    u * (v * coeff (n+1) p - v * coeff (n+1) q) = v * w * coeff n r := by
  rw [hp,hq,hr,← mul_sub,difference,h]
  ring

set_option maxHeartbeats 1000000 in
theorem divided_value (b c : ℝ) (n l d i j k : ℕ) (hd : d ≤ 4) (h : i+j+k=d+1) :
    divided (n:ℝ) b c (b^n) (c^n) d l i j k =
    24 * discr b c ^ d * coeff (n+l) (poles b c i j k) := by
  induction d generalizing l i j k with
  | zero =>
    have e : (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨
        (i = 0 ∧ j = 0 ∧ k = 1) := by omega
    rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [divided,endpoint_value b c n l 0 hd,poles,geom,pow_add,mul_pow]
    ring
  | succ d ih =>
    cases i <;> cases j <;> cases k
    · omega
    · rename_i k
      obtain rfl : k = d+1 := by omega
      simp [divided,endpoint_value b c n l _ hd,poles,geom_pow,pow_add (b*c)]
      ring
    · rename_i j
      obtain rfl : j = d+1 := by omega
      simp [divided,endpoint_value b c n l _ hd,poles,geom_pow,pow_add b]
      ring
    · rename_i j k
      rw [divided,ih _ _ _ _ (by omega) (by omega),ih _ _ _ _ (by omega) (by omega),
        pow_succ (discr b c),← mul_assoc (24:ℝ),← Nat.add_assoc]
      apply drop_poles b (b*c) _ (geom b^j * geom (b*c)^k) <;> simp only [poles,discr,pow_succ] <;> ring
    · rename_i i
      obtain rfl : i = d+1 := by omega
      simp [divided,endpoint_value b c n l _ hd,poles,geom_pow]
    · rename_i i k
      rw [divided,ih _ _ _ _ (by omega) (by omega),ih _ _ _ _ (by omega) (by omega),
        pow_succ (discr b c),← mul_assoc (24:ℝ),← Nat.add_assoc]
      apply drop_poles 1 (b*c) _ (geom (1:ℝ)^i * geom (b*c)^k) <;> simp only [poles,discr,pow_succ] <;> ring
    · rename_i i j
      rw [divided,ih _ _ _ _ (by omega) (by omega),ih _ _ _ _ (by omega) (by omega),
        pow_succ (discr b c),← mul_assoc (24:ℝ),← Nat.add_assoc]
      apply drop_poles 1 b _ (geom (1:ℝ)^i * geom b^j) <;> simp only [poles,discr,pow_succ] <;> ring
    · rename_i i j k
      rw [divided,ih _ _ _ _ (by omega) (by omega),ih _ _ _ _ (by omega) (by omega),
        pow_succ (discr b c),← mul_assoc (24:ℝ),← Nat.add_assoc]
      apply drop_poles 1 (b*c) _ (poles b c i (j+1) k) <;> simp only [poles,discr,pow_succ] <;> ring

end
end FormalChemResearch.RefinedBMV.Clearing
