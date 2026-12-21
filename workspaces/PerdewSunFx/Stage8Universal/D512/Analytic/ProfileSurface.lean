import Stage8Universal.D512.Analytic.PackedArea
import Stage8Universal.D512.Analytic.ProfileCharts

noncomputable section
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core Stage8Universal.Bernstein
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

def ax (b : Box) := ((Q:ℤ)+b.r)+((Q:ℤ)+b.t)*X
def bx (b : Box) := ((Q:ℤ)-b.r)+((Q:ℤ)-b.t)*X
def wy (b : Box) := (b.u:ℤ)+b.v*Y
def mult (b : Box) := (U:ℤ)*(if b.inv then wy b else F)
def den (b : Box) := E*(if b.inv then (Q:ℤ)^2*F else wy b)
def order (b : Box) : ℕ := if b.inv then 9 else 8
def extra (b : Box) : ℕ := if b.inv then 0 else 8

def rA (b : Box) (x : ℝ) := (1-x)*((Q:ℝ)+b.r)+x*((Q:ℝ)+b.t)
def rB (b : Box) (x : ℝ) := (1-x)*((Q:ℝ)-b.r)+x*((Q:ℝ)-b.t)
def rW (b : Box) (y : ℝ) := (1-y)*b.u+y*b.v
def rU (b : Box) (y : ℝ) := (U:ℝ)*(if b.inv then rW b y else 1)
def rD (b : Box) (y : ℝ) := if b.inv then (Q:ℝ)^2 else rW b y

def part (b : Box) (p m : PieceData) :=
  B*ax b*bx b*((bx b)^3*poly p (mult b*ax b) (den b)*denom m +
    (ax b)^3*poly m (mult b*bx b) (den b)*denom p)
def profileNum (b : Box) (p m : PieceData) :=
  part b p m * if b.inv then (wy b)^4 else F^3
def profileDen (b : Box) (p m : PieceData) :=
  2*(V:ℤ)*denom p*denom m*(if b.inv then (Q:ℤ)^19 else (Q:ℤ)^2*b.v^8)

def rPart (b : Box) (p m : PieceData) (x y : ℝ) :=
  B*rA b x*rB b x*((rB b x)^3*realPoly p (rU b y*rA b x) (rD b y)*denom m +
    (rA b x)^3*realPoly m (rU b y*rB b x) (rD b y)*denom p)
def realNum (b : Box) (p m : PieceData) (x y : ℝ) :=
  rPart b p m x y * if b.inv then (rW b y)^4 else 1

variable {b : Box} {p m : PieceData}
theorem axis_forms (hz : legal b = true) :
    Represents 1 0 (ax b) (2^42) (fun x _ => rA b x) ∧
    Represents 1 0 (bx b) (2^42) (fun x _ => rB b x) ∧
    Represents 0 1 (wy b) (2^41) (fun _ y => rW b y) := by
  rw [legal,decide_eq_true_eq] at hz
  refine ⟨?_,?_,?_⟩
  · have h := horiz ((Q:ℤ)+b.r) ((Q:ℤ)+b.t)
    simpa only [rA,Int.cast_add,Int.cast_natCast,ax] using
      h.relax (B := 2^42) (by simp only [abs_of_nonneg (by positivity : 0 ≤ (Q:ℤ)+b.r),
        abs_of_nonneg (by positivity : 0 ≤ (Q:ℤ)+b.t)]; unfold Q at *; omega)
  · have h := horiz ((Q:ℤ)-b.r) ((Q:ℤ)-b.t)
    simpa only [rB,Int.cast_sub,Int.cast_natCast,bx] using
      h.relax (B := 2^42) (by rw [abs_of_nonneg (by omega : 0 ≤ (Q:ℤ)-b.r),
        abs_of_nonneg (by omega : 0 ≤ (Q:ℤ)-b.t)]; unfold Q at *; omega)
  · have h := vert b.u b.v
    simpa only [rW,Int.cast_natCast,wy] using h.relax (B := 2^41)
      (by rw [abs_of_nonneg (by positivity : 0 ≤ (b.u:ℤ)),
              abs_of_nonneg (by positivity : 0 ≤ (b.v:ℤ))]; unfold Q at *; omega)

theorem ratio_forms (hz : legal b = true) :
    Represents 0 1 (mult b) (2^71) (fun _ y => rU b y) ∧
    Represents 1 1 (den b) (2^82) (fun _ y => rD b y) := by
  have hw := (axis_forms hz).2.2
  by_cases he : b.inv = true
  · constructor
    · simpa only [mult,rU,he,Bool.false_eq_true,↓reduceIte,Int.cast_natCast] using
        (hw.scale (U:ℤ)).relax (B := 2^71) (by decide +kernel)
    · have t := (oneX.mul (oneY.scale ((Q:ℤ)^2))).relax (B := 2^82) (by decide +kernel)
      have c : (((Q:ℤ)^2:ℤ):ℝ) = (Q:ℝ)^2 := by push_cast; rfl
      simpa only [den,rD,he,↓reduceIte,one_mul,mul_one,c] using t
  · constructor
    · simpa only [mult,rU,he,Bool.false_eq_true,↓reduceIte,Int.cast_natCast] using
        (oneY.scale (U:ℤ)).relax (B := 2^71) (by decide +kernel)
    · simpa only [den,rD,he,Bool.false_eq_true,↓reduceIte,one_mul] using
        (oneX.mul hw).relax (B := 2^82) (by decide +kernel)

theorem scaled_part (hz : legal b = true) (hp : bounded p = true) (hm : bounded m = true) :
    Represents 10 5 (part b p m) (2^1317) (rPart b p m) := by
  obtain ⟨ha,hb,_⟩ := axis_forms hz
  obtain ⟨hu,hd⟩ := ratio_forms hz
  have h₁ := polynomial hp ((hu.mul ha).relax (by decide +kernel)) hd
  have h₂ := polynomial hm ((hu.mul hb).relax (by decide +kernel)) hd
  have h₃ := (constant (denom p)).relax (denom_bounds hp).2
  have h₄ := (constant (denom m)).relax (denom_bounds hm).2
  have h := ((ha.scale (B:ℤ)).mul hb).mul
    ((((hb.pow 3).mul h₁).mul h₄).add (((ha.pow 3).mul h₂).mul h₃))
  unfold rPart
  simpa only [part,Int.cast_natCast] using h.relax (B := 2^1317) (by decide +kernel)

theorem numerator_form (hz : legal b = true) (hp : bounded p = true) (hm : bounded m = true) :
    Represents 10 (order b) (profileNum b p m) (2^1481) (realNum b p m) := by
  have h := scaled_part hz hp hm
  obtain ⟨_,_,hw⟩ := axis_forms hz
  unfold order profileNum realNum
  split
  · exact (h.mul (hw.pow 4)).relax (by decide +kernel)
  · simpa only [one_pow] using (h.mul (oneY.pow 3)).relax (B := 2^1481) (by decide +kernel)

theorem den_bounds (hz : legal b = true) (hp : bounded p = true) (hm : bounded m = true) :
    0 < profileDen b p m ∧ |profileDen b p m| ≤ 2^1411 := by
  have hv : 0 < (V:ℤ) := by decide +kernel
  have hq : 0 < (Q:ℤ) := by decide +kernel
  rw [legal,decide_eq_true_eq] at hz
  obtain ⟨ha,ha'⟩ := denom_bounds hp
  obtain ⟨hb,hb'⟩ := denom_bounds hm
  have hv' := hz.2.2.2.2.1
  have sup : (b.v:ℤ) ≤ Q := by exact_mod_cast hz.2.2.2.1
  have pos : 0 < profileDen b p m := by unfold profileDen; split <;> positivity
  refine ⟨pos,?_⟩
  rw [abs_of_pos pos,profileDen]
  rw [abs_of_pos ha] at ha'
  rw [abs_of_pos hb] at hb'
  refine le_trans (b := 2*(V:ℤ)*2^265*2^265*(Q:ℤ)^19) ?_ (by decide +kernel)
  have pow : (if b.inv then (Q:ℤ)^19 else (Q:ℤ)^2*b.v^8) ≤ (Q:ℤ)^19 := by
    split
    · exact le_rfl
    · refine le_trans (b := (Q:ℤ)^2*Q^8) ?_ (by decide +kernel)
      gcongr
  exact mul_le_mul (by gcongr) pow (by split <;> positivity) (by positivity)

end Stage8Universal.D512.Candidate
