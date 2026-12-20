import SpectralCore
import SourceReduction
import Mask

namespace RefinedBMV.Phase7H.Newton.Code
open AddMonoidAlgebra
set_option maxHeartbeats 1600000

theorem Index.read_key {a d : Index} (hd : d.small = true) (ha : a.Fits d) :
    a.key < size ∧ read a.key = a := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  unfold Fits at ha
  constructor
  · unfold key size
    omega
  · cases a
    simp only [read, key, Index.mk.injEq] at *
    repeat' apply And.intro
    all_goals omega

structure Values where
  n : ℝ
  s : ℝ
  v : ℝ
  w : ℝ

noncomputable def Index.point (a : Index) (n : ℝ) : ℝ × ℝ :=
  (a.x*n + 5*a.b, a.y*n + 5*a.c)

noncomputable def Index.weight (a : Index) (r : Values) :=
  r.n^a.n * r.s^a.s * r.v^a.v * r.w^(a.deg-a.s-a.v)

noncomputable def Index.atom (a : Index) (r : Values) (z : ℤ) : Plane :=
  single (a.point r.n) ((z:ℝ)*a.weight r)

theorem Index.atom_mul (a b : Index) (r : Values) (z w : ℤ)
    (ha : a.s+a.v ≤ a.deg) (hb : b.s+b.v ≤ b.deg) :
    (a.add b).atom r (z*w) = a.atom r z * b.atom r w := by
  have he : (a.add b).point r.n = a.point r.n + b.point r.n := by
    ext <;> simp [point, add] <;> ring
  rw [atom, atom, atom, he, single_mul_single]
  congr 1
  simp only [weight, add, show a.deg+b.deg-(a.s+b.s)-(a.v+b.v) =
    (a.deg-a.s-a.v)+(b.deg-b.s-b.v) by omega, pow_add, Int.cast_mul]
  ring

/-- Signed Kronecker evaluation before carrying. The mass is a bound on
the sum of absolute values of all terms, including cancellations. -/
inductive Rep (B : ℕ) (r : Values) : Index → ℕ → ℤ → Plane → Prop where
  | atom (a : Index) (z : ℤ) (h : a.s+a.v ≤ a.deg) :
      Rep B r a z.natAbs (z * B^a.key) (a.atom r z)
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
      rw [Int.natAbs_mul, show (a.add b).key = a.key+b.key by
        simp only [Index.add, Index.key]; ring, pow_add, Index.atom_mul a b r c t ha hb] at he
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

noncomputable def observe (g : ℝ × ℝ → ℝ) (f : Plane) :=
  f.coeff.sum (fun x a => a * g x)

theorem observe_add (g : ℝ × ℝ → ℝ) (p q : Plane) :
    observe g (p+q) = observe g p + observe g q := by
  unfold observe
  rw [coeff_add, Finsupp.sum_add_index'] <;> simp [add_mul]

theorem observe_single (g : ℝ × ℝ → ℝ) (a : ℝ × ℝ) (v : ℝ) :
    observe g (single a v) = v*g a := by
  simp [observe]

noncomputable def probe (r : Values) (g : ℝ × ℝ → ℝ) (i : ℕ) :=
  (Index.read i).weight r * g ((Index.read i).point r.n)

theorem Rep.expand (l : Rep B r d h z p) (hd : d.small = true) (g : ℝ × ℝ → ℝ) :
    Expansion B (probe r g) size h z (observe g p) := by
  induction l with
  | atom a c ha =>
    obtain ⟨hk,he⟩ := Index.read_key hd (a:=a) (by simp [Index.Fits])
    simpa only [Index.atom, observe_single, probe, he, mul_assoc] using
      (Expansion.mono (B:=B) (n:=size) (f:=probe r g) c a.key hk)
  | add _ _ ih jh =>
    rw [observe_add]
    exact .add (ih hd) (jh hd)
  | widen _ hw ih =>
    apply ih
    simp only [Index.small, Index.Fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
    omega

theorem observe_pivot (xs ys : List ℝ) (p : Plane) (i j : ℕ) :
    pivot xs ys (atomList p) i j =
      observe (fun a => factor xs a.1 i * factor ys a.2 j) p := by
  classical
  rw [pivot, atomList, List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  simp only [observe, Finsupp.sum, Function.comp_apply, mul_assoc]

theorem observe_coeff (a : ℝ × ℝ) (p : Plane) :
    observe (fun b => if a = b then 1 else 0) p = p.coeff a := by
  classical
  simp [observe, Finsupp.sum, mul_ite]
  exact Eq.symm

end RefinedBMV.Phase7H.Newton.Code
