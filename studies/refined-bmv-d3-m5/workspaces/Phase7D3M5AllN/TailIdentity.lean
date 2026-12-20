import TailSource
import SymbolicRow
import TailSweepSound

namespace RefinedBMV.Phase7H.Newton.Sweep
open Code AddMonoidAlgebra
set_option maxHeartbeats 1600000

def read (i : ℕ) : Index :=
  ⟨i/10%18,i/180%6,i/1080%14,i/15120%10,i%10,i/151200%6,i/907200,5⟩

theorem read_key {a d : Index} (hd : d.small = true) (ha : a.Fits d) :
    key a < size ∧ read (key a) = a := by
  simp only [Index.small, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  unfold Index.Fits at ha
  constructor
  · unfold key size
    omega
  · cases a
    simp only [read, key, Index.mk.injEq] at *
    repeat' apply And.intro
    all_goals omega

inductive Rep (B : ℕ) (r : Values) : Index → ℕ → ℤ → Plane → Prop where
  | atom (a : Index) (z : ℤ) (h : a.s+a.v ≤ a.deg) :
      Rep B r a z.natAbs (z * B^(key a)) (a.atom r z)
  | add {d h j z w p q} (l : Rep B r d h z p) (u : Rep B r d j w q) :
      Rep B r d (h+j) (z+w) (p+q)
  | widen {a d h z p} (l : Rep B r a h z p) (hd : a.Fits d) : Rep B r d h z p

variable {B h j : ℕ} {r : Values} {d e : Index} {z w : ℤ} {p q : Plane}

theorem Rep.mul (l : Rep B r d h z p) (u : Rep B r e j w q) :
    Rep B r (d.add e) (h*j) (z*w) (p*q) := by
  induction l with
  | atom a c ha =>
    induction u with
    | atom b t hb =>
      have he := Rep.atom (B:=B) (r:=r) (a.add b) (c*t) (by simp only [Index.add]; omega)
      rw [Int.natAbs_mul, show key (a.add b) = (key a)+(key b) by
        simp only [Index.add, key]; ring, pow_add, Index.atom_mul a b r c t ha hb] at he
      convert he using 1
      ring
    | add _ _ ih jh =>
      rw [mul_add,mul_add,mul_add]
      exact .add ih jh
    | widen _ hd ih => exact .widen ih (by simp only [Index.Fits, Index.add] at *; omega)
  | add _ _ ih jh =>
    rw [add_mul,add_mul,add_mul]
    exact .add ih jh
  | widen _ hd ih => exact .widen ih (by simp only [Index.Fits, Index.add] at *; omega)

theorem Rep.neg (l : Rep B r d h z p) : Rep B r d h (-z) (-p) := by
  induction l with
  | atom a c ha =>
    simpa only [Int.natAbs_neg, neg_mul, Index.atom, Int.cast_neg, single_neg] using
      (Rep.atom (B:=B) (r:=r) a (-c) ha)
  | add _ _ ih jh => simpa only [neg_add] using Rep.add ih jh
  | widen _ hd ih => exact .widen ih hd

noncomputable def probe (r : Values) (g : ℝ × ℝ → ℝ) (i : ℕ) :=
  (read i).weight r * g ((read i).point r.n)

theorem Rep.expand (l : Rep B r d h z p) (hd : d.small = true) (g : ℝ × ℝ → ℝ) :
    Expansion B (probe r g) size h z (observe g p) := by
  induction l with
  | atom a c ha =>
    obtain ⟨hk,he⟩ := read_key hd (a:=a) (by simp [Index.Fits])
    simpa only [Index.atom, observe_single, probe, he, mul_assoc] using
      (Expansion.mono (B:=B) (n:=size) (f:=probe r g) c (key a) hk)
  | add _ _ ih jh =>
    rw [observe_add]
    exact .add (ih hd) (jh hd)
  | widen _ hw ih =>
    apply ih
    simp only [Index.small, Index.Fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
    omega

def Valid (B : ℕ) (r : Values) (u : Packed) (p : Plane) :=
  u.ok = true → Rep B r u.d u.mass u.raw p

theorem lit_valid (B : ℕ) (r : Values) (n : ℕ) :
    Valid B r (.lit n) n := by
  have hm : (AddMonoidAlgebra.single ((0,0) : ℝ × ℝ) (n:ℝ) : Plane) = n := by
    change algebraMap ℝ Plane (n:ℝ) = _
    simp
  intro _
  simpa [Packed.lit, key, Index.atom, Index.point, Index.weight, hm] using
    (Rep.atom (B:=B) (r:=r) ⟨0,0,0,0,0,0,0,0⟩ (n:ℤ) (by decide))

theorem mul_valid {B : ℕ} {r : Values} {u v : Packed} {p q : Plane}
    (ha : Valid B r u p) (hb : Valid B r v q) : Valid B r (u.mul v) (p*q) := by
  intro h
  simp only [Packed.mul, Bool.and_eq_true] at h
  exact (ha h.1).mul (hb h.2)

theorem valid (B : ℕ) (r : Values) (a : Term) : Valid B r (run B a) (a.eval r) := by
  induction a with
  | lit n => exact lit_valid B r n
  | var a =>
    intro h
    simp only [run, decide_eq_true_eq] at h
    simpa only [run, Term.eval, Int.natAbs_one, one_mul, Nat.cast_pow] using
      (Rep.atom (B:=B) (r:=r) a 1 h)
  | add a b ha hb =>
    intro h
    simp only [run, Packed.add, Bool.and_eq_true, beq_iff_eq] at h
    exact .add (.widen (ha h.1.1) (by simp [Index.Fits, Index.merge, run, Packed.add]))
      (.widen (hb h.1.2) (by simp [Index.Fits, Index.merge, run, Packed.add, h.2]))
  | neg a ha => exact fun h => (ha h).neg
  | mul a b ha hb => exact mul_valid ha hb
  | pow a n ha =>
    rw [run, Term.eval]
    induction n with
    | zero => simpa only [pow_zero, Packed.pow, Nat.cast_one] using lit_valid B r 1
    | succ n ih => rw [pow_succ, Packed.pow]; exact mul_valid ih ha


end RefinedBMV.Phase7H.Newton.Sweep
