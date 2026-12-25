module

public import FormalChemResearch.ZZUnimodality.Certificates.Signed

@[expose] public section
namespace FormalChemResearch.ZZ.Interval
open FormalChemResearch.ZZ.Enclosure

/-- A fraction with no gcd pointwise. Comparisons are cross products of integers. -/
structure Fraction where
  n : ℤ
  d : ℕ
  pos : 0 < d

namespace Fraction

def ofInt (z : ℤ) : Fraction := ⟨z,1,Nat.zero_lt_one⟩
def unitOf (z : ℤ) : Fraction := ⟨z,100000,by decide⟩
instance : Zero Fraction := ⟨ofInt 0⟩
instance : One Fraction := ⟨ofInt 1⟩
instance : Add Fraction := ⟨fun x y => ⟨x.n*y.d+y.n*x.d,x.d*y.d,Nat.mul_pos x.pos y.pos⟩⟩
instance : Sub Fraction := ⟨fun x y => ⟨x.n*y.d-y.n*x.d,x.d*y.d,Nat.mul_pos x.pos y.pos⟩⟩
instance : Mul Fraction := ⟨fun x y => ⟨x.n*y.n,x.d*y.d,Nat.mul_pos x.pos y.pos⟩⟩
def le (x y : Fraction) : Bool := decide (x.n*y.d ≤ y.n*x.d)
def low (x y : Fraction) := if le x y then x else y
def high (x y : Fraction) := if le x y then y else x
def sq (x : Fraction) := x*x

/-- Only called with a nonnegative odds ratio in the interval proof. -/
def probability (x : Fraction) : Fraction :=
  ⟨x.n,x.d+x.n.toNat,Nat.add_pos_left x.pos _⟩

def divPos (x y : Fraction) : Fraction :=
  if h : 0 < y.n.toNat then ⟨x.n*y.d,x.d*y.n.toNat,Nat.mul_pos x.pos h⟩ else 0

noncomputable def val (x : Fraction) : ℝ := x.n / (x.d:ℝ)

private theorem pd (x : Fraction) : (0:ℝ) < x.d := by exact_mod_cast x.pos

@[simp] theorem val_tick (z : ℤ) : (unitOf z).val = scaled z := by simp [unitOf,val,scaled]
@[simp] theorem val_int (z : ℤ) : (ofInt z).val = z := by simp [ofInt,val]
@[simp] theorem val_zero : val 0 = 0 := by change val (ofInt 0) = _; simp
@[simp] theorem val_one : val 1 = 1 := by change val (ofInt 1) = _; simp

@[simp] theorem val_add (x y : Fraction) : (x+y).val = x.val+y.val := by
  have := pd x
  have := pd y
  change val ⟨_,_,Nat.mul_pos x.pos y.pos⟩ = _
  simp only [val,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp

@[simp] theorem val_sub (x y : Fraction) : (x-y).val = x.val-y.val := by
  have := pd x
  have := pd y
  change val ⟨_,_,Nat.mul_pos x.pos y.pos⟩ = _
  simp only [val,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp

@[simp] theorem val_mul (x y : Fraction) : (x*y).val = x.val*y.val := by
  change val ⟨_,_,Nat.mul_pos x.pos y.pos⟩ = _
  simp [val,div_mul_div_comm]

@[simp] theorem le_iff (x y : Fraction) : le x y ↔ x.val ≤ y.val := by
  rw [le,decide_eq_true_eq,val,val,div_le_div_iff₀ (pd x) (pd y)]
  norm_cast

@[simp] theorem val_low (x y : Fraction) : (low x y).val = min x.val y.val := by
  unfold low
  split <;> simp_all [min_def]

@[simp] theorem val_high (x y : Fraction) : (high x y).val = max x.val y.val := by
  unfold high
  split <;> simp_all [max_def]

@[simp] theorem val_sq (x : Fraction) : x.sq.val = x.val^2 := by simp [sq,pow_two]

theorem val_prob {x : Fraction} (h : 0 ≤ x.val) : x.probability.val = x.val/(1+x.val) := by
  have xp := pd x
  have xn : (0:ℝ) ≤ x.n := (le_div_iff₀ xp).mp h |>.trans' (by simp)
  have e : (x.n.toNat:ℝ) = x.n := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ x.n by exact_mod_cast xn)
  simp only [probability,val,Nat.cast_add,e]
  field_simp

theorem val_div {x y : Fraction} (h : 0 < y.val) : (divPos x y).val = x.val/y.val := by
  have yp := pd y
  have yn : (0:ℝ) < y.n := by simpa using (lt_div_iff₀ yp).mp h
  have hn : 0 < y.n := by exact_mod_cast yn
  have e : (y.n.toNat:ℝ) = y.n := by exact_mod_cast Int.toNat_of_nonneg hn.le
  simp only [divPos,dite_eq_left (show 0 < y.n.toNat by omega),val,
    Nat.cast_mul,Int.cast_mul,Int.cast_natCast,e]
  field_simp

end Fraction
end FormalChemResearch.ZZ.Interval

namespace FormalChemResearch.ZZ.Interval
open FormalChemResearch.ZZ.Enclosure
open Fraction

def blend (p u : Fraction) := p+(1-p)*u

def mixtureFloor (x a b z : Fraction) := a+x*(b-a)-x*(1-x)*z

/-- Minimise the quadratic of a Bernoulli mixture on a closed interval. -/
def minimumOn (p P a b z : Fraction) :=
  let h := a+z-b
  let d := z+z
  if h.le (d*p) then mixtureFloor p a b z
  else if (d*P).le h then mixtureFloor P a b z
  else a - divPos h.sq (d+d)

def cappedPrice (l : ℕ) : Fraction := if 16 ≤ l then ⟨1,2,by decide⟩ else
  ⟨↑l,1+2*l,by omega⟩

structure Output where
  pl : Fraction
  ph : Fraction
  xl : Fraction
  xh : Fraction
  f : Fraction
  h : Fraction

def mergedFloor (a b : Bounds) (L : ℕ) (x : Fraction) :=
  let q : Fraction := if a.large = 1 then ⟨1,2,by decide⟩ else ⟨2,5,by decide⟩
  unitOf (b.fLo+a.hLo+a.chiLo) + x - (⟨10,7,by decide⟩ : Fraction)*(q+cappedPrice L)

def tailLower (a b : Bounds) (J : ℕ) (x : Fraction) :=
  let direct := unitOf (a.fLo+b.fLo) + x - (⟨10,7,by decide⟩ : Fraction)*
    (if 16 ≤ J then ⟨1,2,by decide⟩ else ⟨↑(J+1),1+2*(J+1),by omega⟩)
  let first := if a.nodes = 0 then direct else high direct (mergedFloor a b J x)
  if b.nodes = 0 then first else high first (mergedFloor b a J x)

def interpolate (u U : Fraction) (d j : ℕ) :=
  if j = 0 then u else if j = d+1 then U else u+(U-u)*(⟨j,d+1,by omega⟩ : Fraction)

def estimate (sl : Sheet) (a b : Bounds) (t T : Fraction) (L J d j : ℕ) : Output :=
  let p := probability (t * unitOf (100000-a.pHi) * unitOf (100000-b.pHi))
  let P := probability (T * unitOf (100000-a.pLo) * unitOf (100000-b.pLo))
  let dl := unitOf (100000-a.chiHi-b.chiHi)
  let dh := unitOf (100000-a.chiLo-b.chiLo)
  let c := low (p*dl) (P*dl)
  let C := high (p*dh) (P*dh)
  let u₀ := probability (ofInt L*t*(1-P))
  let U₀ := if J = 16 then 1 else probability (ofInt J*T*(1-p))
  let u := interpolate u₀ U₀ d j
  let U := interpolate u₀ U₀ d (j+1)
  let x := low (blend c u) (blend c U)
  let X := high (blend C u) (blend C U)
  let F := unitOf (a.fLo+b.fLo)
  let A := unitOf sl.a
  let R := minimumOn p P F (unitOf (sl.a+a.hLo+b.hLo)) (high dl.sq dh.sq)
  let f := if sl.tail then tailLower a b J x else
    minimumOn u U R (A+F) (high (1-c).sq (1-C).sq)
  ⟨blend p u, blend P U, x, X, f, F⟩

def Output.fits (o : Output) (r : Bounds) : Bool :=
  (unitOf r.pLo).le o.pl && o.ph.le (unitOf r.pHi) &&
  (unitOf r.chiLo).le o.xl && o.xh.le (unitOf r.chiHi) &&
  (unitOf r.fLo).le o.f && (unitOf r.hLo).le o.h

end FormalChemResearch.ZZ.Interval

namespace FormalChemResearch.ZZ.Interval
open FormalChemResearch.ZZ.Enclosure
open Fraction

theorem lower_spec (p P a b z : Fraction) {x : ℝ}
    (hx : p.val ≤ x) (hX : x ≤ P.val) (hz : 0 ≤ z.val) :
    (minimumOn p P a b z).val ≤ (1-x)*a.val+x*b.val-x*(1-x)*z.val := by
  unfold minimumOn
  dsimp only
  split
  next h =>
    simp only [le_iff,val_add,val_sub,val_mul] at h
    simp only [mixtureFloor,val_sub,val_mul,val_add,val_one]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h),
      mul_nonneg hz (sq_nonneg (x-p.val))]
  next h =>
    split
    next hu =>
      simp only [le_iff,val_add,val_sub,val_mul] at hu
      simp only [mixtureFloor,val_sub,val_mul,val_add,val_one]
      linarith only [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hu),
        mul_nonneg hz (sq_nonneg (x-P.val))]
    next hu =>
      simp only [le_iff,val_add,val_sub,val_mul,not_le] at h hu
      have zp : 0 < z.val := by
        by_contra! neg
        rw [le_antisymm neg hz] at h hu
        linarith
      rw [val_sub,val_div (by simp; positivity)]
      simp only [val_sq,val_add,val_sub]
      field_simp
      linarith only [sq_nonneg (a.val+z.val-b.val-2*x*z.val)]

theorem sqBound {lo hi : Fraction} {x : ℝ} (hl : lo.val ≤ x) (hu : x ≤ hi.val) :
    x^2 ≤ (high lo.sq hi.sq).val := by
  rw [val_high,val_sq,val_sq]
  rcases le_total x 0 with h|h
  · apply le_trans _ (le_max_left ..); nlinarith
  · exact (pow_le_pow_left₀ h hu _).trans (le_max_right ..)

theorem prob_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x/(1+x) ≤ y/(1+y) := by
  have hy := hx.trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem product_low {p P q : Fraction} {v w : ℝ} (hp : p.val ≤ v) (hP : v ≤ P.val)
    (hv : 0 ≤ v) (hq : q.val ≤ w) : (low (p*q) (P*q)).val ≤ v*w := by
  simp only [val_low,val_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hq hv)
  rcases le_total 0 q.val with h|h
  · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right hp h)
  · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hP h)

theorem product_high {p P q : Fraction} {v w : ℝ} (hp : p.val ≤ v) (hP : v ≤ P.val)
    (hv : 0 ≤ v) (hq : w ≤ q.val) : v*w ≤ (high (p*q) (P*q)).val := by
  simp only [val_high,val_mul]
  apply (mul_le_mul_of_nonneg_left hq hv).trans
  rcases le_total 0 q.val with h|h
  · exact (mul_le_mul_of_nonneg_right hP h).trans (le_max_right ..)
  · exact (mul_le_mul_of_nonpos_right hp h).trans (le_max_left ..)

theorem mix_low {p u U : Fraction} {x v : ℝ} (hp : p.val ≤ x) (hu : u.val ≤ v)
    (hU : v ≤ U.val) (hv : v ≤ 1) :
    (low (blend p u) (blend p U)).val ≤ x+(1-x)*v := by
  simp only [blend,val_low,val_add,val_mul,val_sub,val_one]
  rcases le_total p.val 1 with h|h
  · apply (min_le_left ..).trans
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]
  · apply (min_le_right ..).trans
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hU),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]

theorem mix_high {p u U : Fraction} {x v : ℝ} (hp : x ≤ p.val) (hu : u.val ≤ v)
    (hU : v ≤ U.val) (hv : v ≤ 1) :
    x+(1-x)*v ≤ (high (blend p u) (blend p U)).val := by
  simp only [blend,val_high,val_add,val_mul,val_sub,val_one]
  rcases le_total p.val 1 with h|h
  · apply le_trans _ (le_max_right ..)
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hU),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]
  · apply le_trans _ (le_max_left ..)
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]

theorem interpolate_cover (u U : Fraction) (d : ℕ) {x : ℝ} (lo : u.val ≤ x) (hi : x ≤ U.val) :
    ∃ j ≤ d, (interpolate u U d j).val ≤ x ∧ x ≤ (interpolate u U d (j+1)).val := by
  have go (n : ℕ) (hn : n ≤ d+1) (hl : x ≤ (interpolate u U d n).val) :
      x ≤ u.val ∨ ∃ j ≤ d, (interpolate u U d j).val ≤ x ∧ x ≤ (interpolate u U d (j+1)).val := by
    induction n with
    | zero => exact Or.inl (by simpa [interpolate] using hl)
    | succ i ih =>
      rcases le_total x (interpolate u U d i).val with h|h
      · exact ih (by omega) h
      · exact Or.inr ⟨i,by omega,h,hl⟩
  rcases go (d+1) le_rfl (by simpa [interpolate]) with e|h
  · refine ⟨0,Nat.zero_le _,lo,?_⟩
    unfold interpolate
    split
    · exact e
    split
    · exact hi
    rw [val_add,val_mul,val_sub]
    exact e.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (lo.trans hi))
      (by unfold val; simp; positivity)))
  · exact h

end FormalChemResearch.ZZ.Interval
