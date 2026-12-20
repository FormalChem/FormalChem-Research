import SpectrumCode

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 1000000

noncomputable def Term.eval (r : Values) : Term → Plane
  | .lit n => n
  | .var a => a.atom r 1
  | .add a b => a.eval r + b.eval r
  | .neg a => -a.eval r
  | .mul a b => a.eval r * b.eval r
  | .pow a n => a.eval r ^ n

def Packed.Valid (B : ℕ) (r : Values) (u : Packed) (p : Plane) :=
  u.ok = true → Rep B r u.d u.mass u.raw p

theorem Packed.lit_valid (B : ℕ) (r : Values) (n : ℕ) :
    Packed.Valid B r (.lit n) n := by
  have hm : (AddMonoidAlgebra.single ((0,0) : ℝ × ℝ) (n:ℝ) : Plane) = n := by
    change algebraMap ℝ Plane (n:ℝ) = _
    simp
  intro _
  simpa [lit, Index.key, Index.atom, Index.point, Index.weight, hm] using
    (Rep.atom (B:=B) (r:=r) ⟨0,0,0,0,0,0,0,0⟩ (n:ℤ) (by decide))

theorem Packed.mul_valid {B : ℕ} {r : Values} {u v : Packed} {p q : Plane}
    (ha : u.Valid B r p) (hb : v.Valid B r q) : (u.mul v).Valid B r (p*q) := by
  intro h
  simp only [mul, Bool.and_eq_true] at h
  exact (ha h.1).mul (hb h.2)

theorem Term.valid (B : ℕ) (r : Values) (a : Term) : (a.run B).Valid B r (a.eval r) := by
  induction a with
  | lit n => exact Packed.lit_valid B r n
  | var a =>
    intro h
    simp only [run, decide_eq_true_eq] at h
    simpa only [run, eval, Int.natAbs_one, one_mul, Nat.cast_pow] using
      (Rep.atom (B:=B) (r:=r) a 1 h)
  | add a b ha hb =>
    intro h
    simp only [run, Packed.add, Bool.and_eq_true, beq_iff_eq] at h
    exact .add (.widen (ha h.1.1) (by simp [Index.Fits, Index.merge, run, Packed.add]))
      (.widen (hb h.1.2) (by simp [Index.Fits, Index.merge, run, Packed.add, h.2]))
  | neg a ha => exact fun h => (ha h).neg
  | mul a b ha hb => exact Packed.mul_valid ha hb
  | pow a n ha =>
    rw [run, eval]
    induction n with
    | zero => simpa only [pow_zero, Packed.pow, Nat.cast_one] using Packed.lit_valid B r 1
    | succ n ih => rw [pow_succ, Packed.pow]; exact Packed.mul_valid ih ha

@[simp] theorem eval_add (r : Values) (a b : Term) :
    (a+b).eval r = a.eval r + b.eval r := rfl
@[simp] theorem eval_sub (r : Values) (a b : Term) :
    (a-b).eval r = a.eval r - b.eval r := by rw [sub_eq_add_neg]; rfl
@[simp] theorem eval_mul (r : Values) (a b : Term) :
    (a*b).eval r = a.eval r * b.eval r := rfl
@[simp] theorem eval_pow (r : Values) (a : Term) (n : ℕ) :
    (a^n).eval r = a.eval r ^ n := rfl
@[simp] theorem eval_one (r : Values) : (1:Term).eval r = 1 := by
  change ((1:ℕ):Plane) = 1
  exact Nat.cast_one
@[simp] theorem eval_num (r : Values) (i : ℕ) [i.AtLeastTwo] :
    (OfNat.ofNat i : Term).eval r = (OfNat.ofNat i : Plane) := by
  change (i:Plane) = (OfNat.ofNat i : Plane)
  exact Nat.cast_ofNat

end RefinedBMV.Phase7H.Newton.Code
