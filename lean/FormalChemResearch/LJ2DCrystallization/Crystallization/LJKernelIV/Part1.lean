module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section



/-
Integer interval arithmetic, matrix enclosures and scaled exponential integrals.
Adapted with changes from OpenAI, openai/math #090 (Apache-2.0),
Triangular/Certificate/{WaveIntervals,MatrixInterval,InverseEnclosure}.lean.
Changes include the precision, the Taylor evaluation and the operator norm proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open MeasureTheory Set Filter
open scoped Topology

namespace LJKernelIV


def scale : ℤ := 2^160
lemma scale_pos : (0:ℝ) < (scale:ℤ) := by norm_num [scale]
lemma scale_int_pos : 0 < scale := by norm_num [scale]

structure RI where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def RI.Mem (a : RI) (x : ℝ) : Prop := (a.lo:ℝ) ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ a.hi

def RI.point (n : ℤ) : RI := ⟨scale*n,scale*n⟩
def RI.add (a b : RI) : RI := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RI.neg (a : RI) : RI := ⟨-a.hi,-a.lo⟩
def RI.sub (a b : RI) : RI := a.add b.neg

def imin4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
def imax4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)
def RI.mul (a b : RI) : RI :=
  ⟨imin4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi) / scale,
   imax4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi) / scale + 1⟩

def RI.divNat (a : RI) (n : ℕ) : RI := ⟨a.lo/n,a.hi/n+1⟩
def RI.widen (a : RI) (r : ℤ) : RI := ⟨a.lo-r,a.hi+r⟩

def RI.pow (a : RI) : ℕ → RI
  | 0 => .point 1
  | n+1 => (a.pow n).mul a

lemma RI.mem_point (n : ℤ) : (RI.point n).Mem (n:ℝ) := by
  simp [RI.Mem,RI.point]

lemma RI.mem_add {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x+y) := by
  rcases hx with ⟨hx₀,hx₁⟩; rcases hy with ⟨hy₀,hy₁⟩
  constructor <;> simp only [RI.add,Int.cast_add] <;> nlinarith

lemma RI.mem_neg {a : RI} {x : ℝ} (hx : a.Mem x) : a.neg.Mem (-x) := by
  rcases hx with ⟨hx₀,hx₁⟩
  constructor <;> simp only [RI.neg,Int.cast_neg] <;> nlinarith

lemma RI.mem_sub {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x-y) := by simpa [RI.sub,sub_eq_add_neg] using RI.mem_add hx (RI.mem_neg hy)

lemma mul_bounds {a b x t : ℝ} (h : a ≤ x ∧ x ≤ b) :
    min (a*t) (b*t) ≤ x*t ∧ x*t ≤ max (a*t) (b*t) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 ht),
      (mul_le_mul_of_nonneg_right h.2 ht).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 ht),
      (mul_le_mul_of_nonpos_right h.1 ht).trans (le_max_left _ _)⟩

lemma four_bounds {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have hxy := mul_bounds (t := y) hx
  have ha := mul_bounds (t := a) hy
  have hb := mul_bounds (t := b) hy
  simp only [mul_comm c,mul_comm d,mul_comm y] at ha hb
  constructor
  · apply le_trans _ hxy.1
    exact le_min ((min_le_left _ _).trans ha.1) ((min_le_right _ _).trans hb.1)
  · apply le_trans hxy.2
    exact max_le (ha.2.trans (le_max_left _ _)) (hb.2.trans (le_max_right _ _))

lemma div_floor_bounds (a n : ℤ) (hn : 0 < n) :
    ((a/n:ℤ):ℝ)*(n:ℝ) ≤ a ∧ (a:ℝ) ≤ ((a/n+1:ℤ):ℝ)*(n:ℝ) := by
  constructor
  · exact_mod_cast Int.ediv_mul_le a (ne_of_gt hn)
  · exact_mod_cast (Int.lt_ediv_add_one_mul_self a hn).le

lemma RI.mem_mul {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x*y) := by
  have hh := four_bounds hx hy
  have hl := (div_floor_bounds (imin4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) scale scale_int_pos).1
  have hu := (div_floor_bounds (imax4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) scale scale_int_pos).2
  simp only [imin4,imax4,Int.cast_min,Int.cast_max,Int.cast_mul] at hl hu
  constructor
  · apply (mul_le_mul_iff_right₀ scale_pos).mp
    dsimp only [RI.mul,imin4,imax4]
    nlinarith [hh.1]
  · apply (mul_le_mul_iff_right₀ scale_pos).mp
    dsimp only [RI.mul,imin4,imax4]
    nlinarith [hh.2]

lemma RI.mem_divNat {a : RI} {x : ℝ} (hx : a.Mem x) {n : ℕ} (hn : 0 < n) :
    (a.divNat n).Mem (x/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnl : (0:ℤ) < n := by exact_mod_cast hn
  have hl := (div_floor_bounds a.lo n hnl).1
  have hu := (div_floor_bounds a.hi n hnl).2
  constructor
  · simpa only [RI.divNat,mul_div_assoc,Int.cast_natCast] using
      (le_div_iff₀ hn').mpr (hl.trans hx.1)
  · change (scale:ℝ)*(x/(n:ℝ)) ≤ ((a.hi/(n:ℤ)+1:ℤ):ℝ)
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hn').mpr (hx.2.trans hu)

lemma RI.mem_pow {a : RI} {x : ℝ} (hx : a.Mem x) (n : ℕ) : (a.pow n).Mem (x^n) := by
  induction n with
  | zero => simpa [RI.pow] using RI.mem_point 1
  | succ n ih => simpa [RI.pow,pow_succ] using RI.mem_mul ih hx

lemma RI.mem_widen {a : RI} {x y : ℝ} {r : ℤ} (hx : a.Mem x)
    (hxy : |y-x| ≤ (r:ℝ)/(scale:ℝ)) : (a.widen r).Mem y := by
  have hh := abs_le.mp hxy
  have hl := (div_le_iff₀ scale_pos).mp (show -(r:ℝ)/(scale:ℝ) ≤ y-x by simpa only [neg_div] using hh.1)
  have hu := (le_div_iff₀ scale_pos).mp hh.2
  rcases hx with ⟨hx₀,hx₁⟩
  constructor <;> simp only [RI.widen,Int.cast_sub,Int.cast_add] <;> nlinarith

def RI.invPos (a : RI) : RI := ⟨scale^2/a.hi,scale^2/a.lo+1⟩

lemma RI.mem_invPos {a : RI} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.lo) :
    a.invPos.Mem x⁻¹ := by
  have halo : (0:ℝ) < a.lo := by exact_mod_cast ha
  have hsx : 0 < (scale:ℝ)*x := halo.trans_le hx.1
  have hahi : (0:ℝ) < a.hi := hsx.trans_le hx.2
  have hahi' : (0:ℤ) < a.hi := by exact_mod_cast hahi
  have hl := (div_floor_bounds (scale^2) a.hi hahi').1
  have hu := (div_floor_bounds (scale^2) a.lo ha).2
  push_cast at hl hu
  have hlow : (((scale^2/a.hi:ℤ):ℝ)) ≤ (scale:ℝ)^2/((scale:ℝ)*x) := by
    exact ((le_div_iff₀ hahi).mpr hl).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hsx hx.2)
  have hupp : (scale:ℝ)^2/((scale:ℝ)*x) ≤ (((scale^2/a.lo+1:ℤ):ℝ)) := by
    exact (div_le_div_of_nonneg_left (sq_nonneg _) halo hx.1).trans
      ((div_le_iff₀ halo).mpr (by simpa only [Int.cast_add,Int.cast_one] using hu))
  have heq : (scale:ℝ)^2/((scale:ℝ)*x) = (scale:ℝ)*x⁻¹ := by
    field_simp [ne_of_gt scale_pos]
  simpa only [heq,RI.Mem,RI.invPos] using And.intro hlow hupp

structure CI where
  re : RI
  im : RI
  deriving DecidableEq, Repr

def CI.Mem (a : CI) (z : ℂ) : Prop := a.re.Mem z.re ∧ a.im.Mem z.im

def CI.ofReal (a : RI) : CI := ⟨a,RI.point 0⟩
def CI.point (n : ℤ) : CI := .ofReal (.point n)
def CI.imag : CI := ⟨RI.point 0,RI.point 1⟩
def CI.add (a b : CI) : CI := ⟨a.re.add b.re,a.im.add b.im⟩
def CI.neg (a : CI) : CI := ⟨a.re.neg,a.im.neg⟩
def CI.sub (a b : CI) : CI := a.add b.neg

def CI.mul (a b : CI) : CI :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩
def CI.conj (a : CI) : CI := ⟨a.re,a.im.neg⟩
def CI.divNat (a : CI) (n : ℕ) : CI := ⟨a.re.divNat n,a.im.divNat n⟩
def CI.widen (a : CI) (r : ℤ) : CI := ⟨a.re.widen r,a.im.widen r⟩
def CI.normSq (a : CI) : RI := (a.re.mul a.re).add (a.im.mul a.im)
def CI.inv (a : CI) : CI := a.conj.mul (.ofReal a.normSq.invPos)

def CI.pow (a : CI) : ℕ → CI
  | 0 => .point 1
  | n+1 => (a.pow n).mul a

lemma CI.mem_ofReal {a : RI} {x : ℝ} (h : a.Mem x) : (CI.ofReal a).Mem (x:ℂ) := by
  exact ⟨h,by simpa [CI.ofReal] using RI.mem_point 0⟩
lemma CI.mem_point (n : ℤ) : (CI.point n).Mem (n:ℂ) := by
  exact CI.mem_ofReal (RI.mem_point n)
lemma CI.mem_imag : CI.imag.Mem Complex.I := by
  exact ⟨by simpa [CI.imag] using RI.mem_point 0,by simpa [CI.imag] using RI.mem_point 1⟩
lemma CI.mem_add {a b : CI} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x+y) := by exact ⟨RI.mem_add hx.1 hy.1,RI.mem_add hx.2 hy.2⟩
lemma CI.mem_neg {a : CI} {x : ℂ} (hx : a.Mem x) : a.neg.Mem (-x) := by
  exact ⟨RI.mem_neg hx.1,RI.mem_neg hx.2⟩
lemma CI.mem_sub {a b : CI} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x-y) := by simpa [sub_eq_add_neg,CI.sub] using CI.mem_add hx (CI.mem_neg hy)
lemma CI.mem_mul {a b : CI} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x*y) := by
  rw [CI.Mem, Complex.mul_re, Complex.mul_im]
  exact ⟨RI.mem_sub (RI.mem_mul hx.1 hy.1) (RI.mem_mul hx.2 hy.2),
    RI.mem_add (RI.mem_mul hx.1 hy.2) (RI.mem_mul hx.2 hy.1)⟩
lemma CI.mem_divNat {a : CI} {x : ℂ} (hx : a.Mem x) {n : ℕ} (hn : 0 < n) :
    (a.divNat n).Mem (x/n) := by
  simpa only [CI.Mem,CI.divNat,Complex.div_natCast_re,Complex.div_natCast_im] using
    And.intro (RI.mem_divNat hx.1 hn) (RI.mem_divNat hx.2 hn)
lemma CI.mem_conj {a : CI} {x : ℂ} (hx : a.Mem x) : a.conj.Mem (starRingEnd ℂ x) := by
  exact ⟨hx.1,RI.mem_neg hx.2⟩
lemma CI.mem_normSq {a : CI} {x : ℂ} (hx : a.Mem x) : a.normSq.Mem (Complex.normSq x) := by
  exact RI.mem_add (RI.mem_mul hx.1 hx.1) (RI.mem_mul hx.2 hx.2)
lemma CI.mem_inv {a : CI} {x : ℂ} (hx : a.Mem x) (ha : 0 < a.normSq.lo) :
    a.inv.Mem x⁻¹ := by
  have hh := CI.mem_mul (CI.mem_conj hx) (CI.mem_ofReal (RI.mem_invPos (CI.mem_normSq hx) ha))
  simpa only [CI.inv,Complex.inv_def] using hh
lemma CI.mem_pow {a : CI} {x : ℂ} (hx : a.Mem x) (n : ℕ) : (a.pow n).Mem (x^n) := by
  induction n with
  | zero => simpa [CI.pow] using CI.mem_point 1
  | succ n ih => simpa [CI.pow,pow_succ] using CI.mem_mul ih hx

lemma CI.mem_widen {a : CI} {x y : ℂ} {r : ℤ} (hx : a.Mem x)
    (hxy : ‖y-x‖ ≤ (r:ℝ)/(scale:ℝ)) : (a.widen r).Mem y := by
  constructor
  · apply RI.mem_widen hx.1
    exact (Complex.abs_re_le_norm (y-x)).trans hxy
  · apply RI.mem_widen hx.2
    exact (Complex.abs_im_le_norm (y-x)).trans hxy

def CI.taylor (a : CI) : ℕ → CI × CI
  | 0 => (CI.point 1, CI.point 1)
  | n+1 =>
    let previous := a.taylor n
    let term := (previous.1.mul a).divNat (n+1)
    (term, previous.2.add term)

lemma CI.mem_taylor {a : CI} {x : ℂ} (hx : a.Mem x) (n : ℕ) :
    (a.taylor n).1.Mem (x^n/(n.factorial : ℂ)) ∧
    (a.taylor n).2.Mem (∑ j ∈ Finset.range (n+1), x^j/(j.factorial : ℂ)) := by
  induction n with
  | zero => simpa [CI.taylor] using And.intro (CI.mem_point 1) (CI.mem_point 1)
  | succ n ih =>
    have hf : x^(n+1)/((n+1).factorial : ℂ) = (x^n/(n.factorial : ℂ))*x/((n+1:ℕ):ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    constructor
    · rw [hf]
      exact CI.mem_divNat (CI.mem_mul ih.1 hx) (Nat.succ_pos n)
    · rw [Finset.sum_range_succ, hf]
      exact CI.mem_add ih.2 (CI.mem_divNat (CI.mem_mul ih.1 hx) (Nat.succ_pos n))

def CI.square (a : CI) : ℕ → CI
  | 0 => a
  | n+1 => (a.square n).mul (a.square n)

lemma CI.mem_square {a : CI} {x : ℂ} (hx : a.Mem x) (n : ℕ) :
    (a.square n).Mem (x^(2^n)) := by
  induction n with
  | zero => simpa [CI.square] using hx
  | succ n ih =>
    rw [CI.square, show 2^(n+1) = 2^n*2 by rw [pow_succ], pow_mul, pow_two]
    exact CI.mem_mul ih ih

lemma RI.mem_of_subset {a b : RI} {x : ℝ} (hx : a.Mem x)
    (hl : b.lo ≤ a.lo) (hu : a.hi ≤ b.hi) : b.Mem x := by
  have hl' : (b.lo:ℝ) ≤ a.lo := by exact_mod_cast hl
  have hu' : (a.hi:ℝ) ≤ b.hi := by exact_mod_cast hu
  exact ⟨hl'.trans hx.1, hx.2.trans hu'⟩

lemma CI.mem_of_subset {a b : CI} {x : ℂ} (hx : a.Mem x)
    (hrl : b.re.lo ≤ a.re.lo) (hru : a.re.hi ≤ b.re.hi)
    (hil : b.im.lo ≤ a.im.lo) (hiu : a.im.hi ≤ b.im.hi) : b.Mem x := by
  exact ⟨RI.mem_of_subset hx.1 hrl hru, RI.mem_of_subset hx.2 hil hiu⟩

def RI.abs (a : RI) : RI := ⟨max 0 (max a.lo (-a.hi)), max a.hi (-a.lo)⟩
def RI.imax (a b : RI) : RI := ⟨max a.lo b.lo, max a.hi b.hi⟩
def RI.imin (a b : RI) : RI := ⟨min a.lo b.lo, min a.hi b.hi⟩
def RI.inv (a : RI) : RI := if a.hi < 0 then a.neg.invPos.neg else a.invPos

lemma RI.mem_abs {a : RI} {x : ℝ} (hx : a.Mem x) : a.abs.Mem |x| := by
  rcases hx with ⟨hl,hu⟩
  change (↑(max 0 (max a.lo (-a.hi))) : ℝ) ≤ (scale:ℝ)*|x| ∧
    (scale:ℝ)*|x| ≤ ↑(max a.hi (-a.lo))
  push_cast
  rw [← abs_of_pos scale_pos, ← abs_mul]
  constructor
  · exact max_le (abs_nonneg _) (max_le (hl.trans (le_abs_self _)) (by simpa using (neg_le_neg hu).trans (neg_le_abs _)))
  · exact (abs_le.mpr ⟨by linarith [le_max_right (a.hi:ℝ) (-(a.lo:ℝ))], hu.trans (le_max_left _ _)⟩)

lemma RI.mem_max {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.imax b).Mem (max x y) := by
  constructor
  · simp only [RI.imax, Int.cast_max, mul_max_of_nonneg _ _ scale_pos.le]
    exact max_le_max hx.1 hy.1
  · simp only [RI.imax, Int.cast_max, mul_max_of_nonneg _ _ scale_pos.le]
    exact max_le_max hx.2 hy.2

lemma RI.mem_min {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.imin b).Mem (min x y) := by
  constructor
  · simp only [RI.imin, Int.cast_min, mul_min_of_nonneg _ _ scale_pos.le]
    exact min_le_min hx.1 hy.1
  · simp only [RI.imin, Int.cast_min, mul_min_of_nonneg _ _ scale_pos.le]
    exact min_le_min hx.2 hy.2

lemma RI.mem_inv {a : RI} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.lo ∨ a.hi < 0) :
    a.inv.Mem x⁻¹ := by
  unfold RI.inv
  split_ifs with hh
  · have hp : 0 < a.neg.lo := by simpa [RI.neg] using neg_pos.mpr hh
    simpa using RI.mem_neg (RI.mem_invPos (RI.mem_neg hx) hp)
  · exact RI.mem_invPos hx (ha.resolve_right hh)

lemma RI.mem_sqrt {a r : RI} {x : ℝ} (hx : a.Mem x) (h₀ : 0 ≤ x)
    (hr₀ : 0 ≤ r.lo) (hr₁ : r.lo * r.lo ≤ scale * max 0 a.lo)
    (hr₂ : scale * a.hi ≤ r.hi * r.hi) (hr₃ : 0 ≤ r.hi) :
    r.Mem (Real.sqrt x) := by
  have hs := Real.sq_sqrt h₀
  have hp := Real.sqrt_nonneg x
  have hrl : (0:ℝ) ≤ r.lo := by exact_mod_cast hr₀
  have hrh : (0:ℝ) ≤ r.hi := by exact_mod_cast hr₃
  have hrls : (r.lo:ℝ) * r.lo ≤ (scale:ℝ) * max (0:ℝ) (a.lo:ℝ) := by exact_mod_cast hr₁
  have hrhs : (scale:ℝ) * a.hi ≤ (r.hi:ℝ) * r.hi := by exact_mod_cast hr₂
  have hsl := mul_le_mul_of_nonneg_left (max_le (mul_nonneg scale_pos.le h₀) hx.1) scale_pos.le
  have hsh := mul_le_mul_of_nonneg_left hx.2 scale_pos.le
  have he : ((scale:ℝ) * Real.sqrt x)^2 = (scale:ℝ) * ((scale:ℝ)*x) := by
    rw [mul_pow, hs]
    ring
  constructor <;> nlinarith [mul_nonneg scale_pos.le hp]

lemma CI.mem_norm {a : CI} {r : RI} {x : ℂ} (hx : a.Mem x)
    (hr₀ : 0 ≤ r.lo) (hr₁ : r.lo * r.lo ≤ scale * max 0 a.normSq.lo)
    (hr₂ : scale * a.normSq.hi ≤ r.hi * r.hi) (hr₃ : 0 ≤ r.hi) :
    r.Mem ‖x‖ := by
  have hh := RI.mem_sqrt (CI.mem_normSq hx) (Complex.normSq_nonneg x) hr₀ hr₁ hr₂ hr₃
  simpa [Complex.normSq_eq_norm_sq] using hh

def RI.sum {ι : Type*} [Fintype ι] (v : ι → RI) : RI :=
  ⟨∑ i, (v i).lo, ∑ i, (v i).hi⟩

lemma RI.mem_sum {ι : Type*} [Fintype ι] {v : ι → RI} {x : ι → ℝ}
    (hv : ∀ i, (v i).Mem (x i)) : (RI.sum v).Mem (∑ i, x i) := by
  constructor
  · simp only [RI.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hv i).1
  · simp only [RI.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hv i).2

def CI.sum {ι : Type*} [Fintype ι] (v : ι → CI) : CI :=
  ⟨RI.sum (fun i => (v i).re), RI.sum (fun i => (v i).im)⟩

lemma CI.mem_sum {ι : Type*} [Fintype ι] {v : ι → CI} {x : ι → ℂ}
    (hv : ∀ i, (v i).Mem (x i)) : (CI.sum v).Mem (∑ i, x i) := by
  constructor
  · simp only [Complex.re_sum]
    exact RI.mem_sum fun i => (hv i).1
  · simp only [Complex.im_sum]
    exact RI.mem_sum fun i => (hv i).2
def RI.singleton (z : ℤ) : RI := ⟨z,z⟩
lemma RI.mem_singleton (z : ℤ) : (RI.singleton z).Mem ((z:ℝ)/(scale:ℝ)) := by
  have hs : (scale:ℝ) ≠ 0 := scale_pos.ne'
  have hh : (scale:ℝ)*((z:ℝ)/(scale:ℝ)) = (z:ℝ) := by field_simp
  constructor <;> dsimp only [RI.Mem,RI.singleton] <;> rw [hh]
lemma RI.le_upper {a : RI} {x : ℝ} (hx : a.Mem x) : x ≤ (a.hi:ℝ)/(scale:ℝ) := by
  apply (le_div_iff₀ scale_pos).mpr
  simpa only [mul_comm] using hx.2
lemma RI.lower_le {a : RI} {x : ℝ} (hx : a.Mem x) : (a.lo:ℝ)/(scale:ℝ) ≤ x := by
  apply (div_le_iff₀ scale_pos).mpr
  simpa only [mul_comm] using hx.1

def RI.rat (m : ℤ) (n : ℕ) := (RI.point m).divNat n

lemma RI.mem_rat (m : ℤ) (n : ℕ) (hn : 0 < n) : (RI.rat m n).Mem ((m:ℝ) / n) :=
  RI.mem_divNat (RI.mem_point m) hn

lemma RI.pos_of_lo_pos {a : RI} {x : ℝ} (hx : a.Mem x) (h : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast h) scale_pos) (RI.lower_le hx)

lemma RI.lt_of_hi_lt_lo {a b : RI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y)
    (h : a.hi < b.lo) : x < y :=
  (RI.le_upper hx).trans_lt ((div_lt_div_of_pos_right (by exact_mod_cast h) scale_pos).trans_le
    (RI.lower_le hy))

lemma RI.abs_bound {a : RI} {x : ℝ} (hx : a.Mem x) : |x| ≤ (a.abs.hi:ℝ) / scale :=
  RI.le_upper (RI.mem_abs hx)

lemma CI.mem_re {a : CI} {z : ℂ} (hz : a.Mem z) : a.re.Mem z.re := hz.1
lemma CI.mem_im {a : CI} {z : ℂ} (hz : a.Mem z) : a.im.Mem z.im := hz.2

def CI.bound (a : CI) := a.re.abs.hi + a.im.abs.hi
lemma CI.abs_bound {a : CI} {z : ℂ} (hz : a.Mem z) : ‖z‖ ≤ (a.bound:ℝ) / scale := by
  simp only [bound, Int.cast_add, add_div]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (RI.abs_bound hz.1) (RI.abs_bound hz.2))

lemma CI.norm_le {a : CI} {z : ℂ} {k : ℤ} (hz : a.Mem z) (hk : a.bound ≤ k) :
    ‖z‖ ≤ (k:ℝ) / scale :=
  (CI.abs_bound hz).trans (div_le_div_of_nonneg_right (by exact_mod_cast hk) scale_pos.le)

def sqrtBox (lo hi : ℤ) : RI := ⟨lo, hi⟩

lemma mem_sqrtBox {a : RI} {x : ℝ} {lo hi : ℤ} (hx : a.Mem x) (h₀ : 0 ≤ x)
    (h : 0 ≤ lo ∧ lo^2 ≤ scale * max 0 a.lo ∧ scale * a.hi ≤ hi^2 ∧ 0 ≤ hi) :
    (sqrtBox lo hi).Mem (Real.sqrt x) := by
  rw [sq, sq] at h
  exact RI.mem_sqrt hx h₀ h.1 h.2.1 h.2.2.1 h.2.2.2

lemma mem_sqrtBox_int {x lo hi : ℤ} (hx : 0 ≤ x)
    (h : 0 ≤ lo ∧ lo^2 ≤ x * scale^2 ∧ x * scale^2 ≤ hi^2 ∧ 0 ≤ hi) :
    (sqrtBox lo hi).Mem (Real.sqrt (x:ℝ)) := by
  apply mem_sqrtBox (RI.mem_point x) (by exact_mod_cast hx)
  simpa only [RI.point, max_eq_right (mul_nonneg hx scale_int_pos.le),
    sq, mul_assoc, mul_left_comm, mul_comm] using h

section Matrices

open Matrix
variable {n : Type*} [Fintype n]

noncomputable def colNorm (A : Matrix n n ℝ) (j : n) : ℝ := ∑ i, |A i j|

noncomputable def l1Op [DecidableEq n] (A : Matrix n n ℝ) :
    PiLp 1 (fun _ : n => ℝ) →L[ℝ] PiLp 1 (fun _ : n => ℝ) :=
  (Matrix.toLpLin 1 1 A).toContinuousLinearMap

variable [Nonempty n]

noncomputable def matNorm (A : Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (colNorm A)

lemma matNorm_le {A : Matrix n n ℝ} {b : ℝ} (h : ∀ j, colNorm A j ≤ b) :
    matNorm A ≤ b := Finset.sup'_le _ _ (fun j _ => h j)

lemma colNorm_le_matNorm (A : Matrix n n ℝ) (j : n) :
    colNorm A j ≤ matNorm A := Finset.le_sup' _ (Finset.mem_univ j)

lemma matNorm_nonneg (A : Matrix n n ℝ) : 0 ≤ matNorm A := by
  obtain ⟨j⟩ := ‹Nonempty n›
  exact (Finset.sum_nonneg fun i _ => abs_nonneg _).trans (colNorm_le_matNorm A j)

lemma matNorm_eq_opNorm [DecidableEq n] (A : Matrix n n ℝ) : matNorm A = ‖l1Op A‖ := by
  classical
  apply le_antisymm
  · apply matNorm_le
    intro j
    have h := (l1Op A).le_opNorm (PiLp.single 1 j 1)
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at h
    change ‖WithLp.toLp 1 (A *ᵥ Pi.single j 1)‖ ≤ _ at h
    rw [Matrix.mulVec_single_one, PiLp.norm_eq_of_L1] at h
    simpa only [colNorm, WithLp.ofLp_toLp, Matrix.col_apply, Real.norm_eq_abs] using h
  · apply ContinuousLinearMap.opNorm_le_bound _ (matNorm_nonneg A)
    intro x
    change ‖WithLp.toLp 1 (A *ᵥ WithLp.ofLp x)‖ ≤ _
    simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc
      _ ≤ ∑ i, ∑ j, |A i j * x j| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro j _
        simp_rw [abs_mul, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (colNorm_le_matNorm A j) (abs_nonneg _)

lemma matNorm_add (A B : Matrix n n ℝ) : matNorm (A+B) ≤ matNorm A + matNorm B := by
  apply matNorm_le
  intro j
  refine le_trans ?_ (add_le_add (colNorm_le_matNorm A j) (colNorm_le_matNorm B j))
  unfold colNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

lemma matNorm_mul [DecidableEq n] (A B : Matrix n n ℝ) : matNorm (A*B) ≤ matNorm A * matNorm B := by
  classical
  have hm : l1Op (A*B) = (l1Op A).comp (l1Op B) := by
    ext x i
    change (toLpLin 1 1 (A * B) x) i = _
    rw [Matrix.toLpLin_mul_same]
    rfl
  simp only [matNorm_eq_opNorm, hm]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end Matrices

section MatrixBoxes
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
def matrixMul (a : m → n → RI) (b : n → p → RI) (i : m) (j : p) : RI :=
  RI.sum (fun k => (a i k).mul (b k j))
omit [Fintype m] [Fintype p] in
lemma matrixMul_mem {a : m → n → RI} {b : n → p → RI}
    {A : Matrix m n ℝ} {B : Matrix n p ℝ} (ha : ∀ i j, (a i j).Mem (A i j))
    (hb : ∀ i j, (b i j).Mem (B i j)) (i : m) (j : p) :
    (matrixMul a b i j).Mem ((A*B) i j) :=
  RI.mem_sum (fun k => RI.mem_mul (ha i k) (hb k j))
def matrixOne [DecidableEq n] (i j : n) : RI := RI.point (if i=j then 1 else 0)
omit [Fintype n] in
lemma matrixOne_mem [DecidableEq n] (i j : n) : (matrixOne i j).Mem ((1:Matrix n n ℝ) i j) := by
  simpa only [matrixOne,Matrix.one_apply,Int.cast_ite,Int.cast_zero,Int.cast_one] using
    RI.mem_point (if i=j then 1 else 0)

def matrixColBound (a : m → n → RI) (j : n) : ℤ := ∑ i, ((a i j).abs).hi
omit [Fintype m] in
lemma matrixNorm_bound [Nonempty n] {a : n → n → RI} {A : Matrix n n ℝ} {b : ℤ}
    (ha : ∀ i j, (a i j).Mem (A i j)) (hb : ∀ j, matrixColBound a j ≤ b) :
    matNorm A ≤ (b:ℝ)/(scale:ℝ) := by
  apply matNorm_le
  intro j
  have hh := (RI.mem_sum (fun i => RI.mem_abs (ha i j))).2
  apply (le_div_iff₀ scale_pos).mpr
  change colNorm A j * (scale:ℝ) ≤ (b:ℝ)
  rw [mul_comm]
  apply hh.trans
  exact_mod_cast hb j

omit [Fintype m] in
lemma matrixEntry_le_norm [Nonempty n] (A : Matrix n n ℝ) (i : n) (j : n) :
    |A i j| ≤ matNorm A := by
  have hh : |A i j| ≤ colNorm A j :=
    Finset.single_le_sum (fun k _ => abs_nonneg (A k j)) (Finset.mem_univ i)
  exact hh.trans (colNorm_le_matNorm A j)
end MatrixBoxes

section InverseEnclosure

open Matrix
variable {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]

lemma isUnit_of_right_residual (A B : Matrix n n ℝ)
    (h : matNorm (1 - A * B) < 1) : IsUnit A := by
  have hunit : IsUnit (A * B) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro v w hvw
    by_contra hne
    let x : PiLp 1 (fun _ : n => ℝ) := WithLp.toLp 1 (v - w)
    have hx : x ≠ 0 := fun he => hne (sub_eq_zero.mp (congrArg WithLp.ofLp he))
    have he : l1Op (1 - A * B) x = x := by
      change WithLp.toLp 1 ((1 - A * B) *ᵥ (v - w)) = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hvw, sub_self, sub_zero]
    have ht := (l1Op (1 - A * B)).le_opNorm x
    rw [he, ← matNorm_eq_opNorm] at ht
    exact (not_le.mpr (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) h)) ht
  have hdet := (Matrix.isUnit_iff_isUnit_det (A * B)).mp hunit
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_left hdet)

omit [Nonempty n] in
lemma inverse_right_residual_identity (A B : Matrix n n ℝ) (hA : IsUnit A) :
    A⁻¹ - B = A⁻¹ * (1 - A * B) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

/-- The right residual bounds the norm of the actual matrix inverse. -/
lemma inverse_bound_of_right_residual (A B : Matrix n n ℝ) (k e : ℝ)
    (hB : matNorm B ≤ k) (hE : matNorm (1 - A * B) ≤ e) (he : e < 1) :
    matNorm A⁻¹ ≤ k / (1 - e) := by
  have hA := isUnit_of_right_residual A B (hE.trans_lt he)
  have hsplit : A⁻¹ = B + A⁻¹ * (1 - A * B) := by
    rw [← inverse_right_residual_identity A B hA]
    abel
  have hbound : matNorm A⁻¹ ≤ k + matNorm A⁻¹ * e := by
    calc
      matNorm A⁻¹ ≤ matNorm B + matNorm (A⁻¹ * (1 - A * B)) := by
        conv_lhs => rw [hsplit]
        exact matNorm_add _ _
      _ ≤ k + matNorm A⁻¹ * e :=
        add_le_add hB ((matNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left hE (matNorm_nonneg _)))
  apply (le_div_iff₀ (sub_pos.mpr he)).mpr
  nlinarith

/-- One residual correction leaves a second order error in the inverse. -/
lemma inverse_second_order_right_residual_bound (A B : Matrix n n ℝ) (k e : ℝ)
    (hB : matNorm B ≤ k) (hE : matNorm (1 - A * B) ≤ e)
    (he0 : 0 ≤ e) (he : e < 1) :
    matNorm (A⁻¹ - (B + B * (1 - A * B))) ≤ k * e ^ 2 / (1 - e) := by
  have hA := isUnit_of_right_residual A B (hE.trans_lt he)
  have hrem : A⁻¹ - (B + B * (1 - A * B)) =
      A⁻¹ * ((1 - A * B) * (1 - A * B)) := by
    rw [← Matrix.mul_assoc, ← inverse_right_residual_identity A B hA,
      Matrix.sub_mul, ← inverse_right_residual_identity A B hA]
    abel
  have hE2 : matNorm ((1 - A * B) * (1 - A * B)) ≤ e ^ 2 := by
    exact (matNorm_mul _ _).trans ((mul_le_mul hE hE
      (matNorm_nonneg _) he0).trans_eq (by ring))
  rw [hrem]
  calc
    matNorm (A⁻¹ * ((1 - A * B) * (1 - A * B))) ≤
        matNorm A⁻¹ * matNorm ((1 - A * B) * (1 - A * B)) := matNorm_mul _ _
    _ ≤ (k / (1 - e)) * e ^ 2 := mul_le_mul
      (inverse_bound_of_right_residual A B k e hB hE he) hE2 (matNorm_nonneg _)
      (div_nonneg ((matNorm_nonneg B).trans hB) (sub_pos.mpr he).le)
    _ = k * e ^ 2 / (1 - e) := by ring

/-- The matrix norm certificate gives the same second order entrywise enclosure. -/
lemma inverse_entry_second_order_right_residual_bound (A B : Matrix n n ℝ) (k e : ℝ)
    (hB : matNorm B ≤ k) (hE : matNorm (1 - A * B) ≤ e)
    (he0 : 0 ≤ e) (he : e < 1) (i j : n) :
    |A⁻¹ i j - (B + B * (1 - A * B)) i j| ≤ k * e ^ 2 / (1 - e) := by
  exact (matrixEntry_le_norm (A⁻¹ - (B + B * (1 - A * B))) i j).trans
    (inverse_second_order_right_residual_bound A B k e hB hE he0 he)

end InverseEnclosure

/- Alternating Machin sums. Each term is rounded only once. -/
def RI.rangeSum (f : ℕ → RI) : ℕ → RI
  | 0 => .point 0
  | k+1 => (rangeSum f k).add (f k)

lemma RI.mem_rangeSum {f : ℕ → RI} {g : ℕ → ℝ} (h : ∀ i, (f i).Mem (g i)) (k : ℕ) :
    (RI.rangeSum f k).Mem (∑ i ∈ Finset.range k, g i) := by
  induction k with
  | zero => simpa [RI.rangeSum] using RI.mem_point 0
  | succ k ih => rw [Finset.sum_range_succ]; exact RI.mem_add ih (h k)

def atanSum (d k : ℕ) : RI :=
  RI.rangeSum (fun j => RI.rat ((-1)^j) (d^(2*j+1) * (2*j+1))) k

def atanBox (d k : ℕ) : RI := ⟨(atanSum d (2*k)).lo, (atanSum d (2*k+1)).hi⟩

lemma mem_atanBox {d : ℕ} (hd : 1 < d) (k : ℕ) :
    (atanBox d k).Mem (Real.arctan (d:ℝ)⁻¹) := by
  let x := (d:ℝ)⁻¹
  have hd' : 1 < (d:ℝ) := by exact_mod_cast hd
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := inv_lt_one_of_one_lt₀ hd'
  let f := fun j : ℕ => x^(2*j+1) / ((2*j+1:ℕ):ℝ)
  have hf : Antitone f := by
    intro a b hab
    dsimp only [f]
    apply div_le_div₀
    · positivity
    · exact pow_le_pow_of_le_one hx.le hx'.le (by omega)
    · positivity
    · gcongr
  have hs : HasSum (fun j => (-1)^j * f j) (Real.arctan x) := by
    simp only [f, ← mul_div_assoc]
    exact Real.hasSum_arctan (by rwa [Real.norm_eq_abs, abs_of_pos hx])
  have hbox (m : ℕ) : (atanSum d m).Mem (∑ i ∈ Finset.range m, (-1)^i * f i) := by
    apply RI.mem_rangeSum
    intro j
    convert RI.mem_rat ((-1)^j) (d^(2*j+1) * (2*j+1)) (by positivity) using 1
    dsimp only [f, x]
    push_cast
    rw [inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
    ring
  have h₁ := hf.alternating_series_le_tendsto hs.tendsto_sum_nat k
  have h₂ := hf.tendsto_le_alternating_series hs.tendsto_sum_nat k
  exact ⟨(hbox _).1.trans (mul_le_mul_of_nonneg_left h₁ scale_pos.le),
    (mul_le_mul_of_nonneg_left h₂ scale_pos.le).trans (hbox _).2⟩

def machinBox : RI :=
  ((RI.point 16).mul (atanBox 5 18)).sub ((RI.point 4).mul (atanBox 239 6))

def piBox : RI :=
  ⟨4591442807048218921384805199743311128454155023700,
   4591442807048218921384805199743311128454155025100⟩

lemma mem_piBox : piBox.Mem Real.pi := by
  have h : machinBox.Mem Real.pi := by
    have h' := RI.mem_sub
      (RI.mem_mul (RI.mem_point 16) (mem_atanBox (d := 5) (by decide) 18))
      (RI.mem_mul (RI.mem_point 4) (mem_atanBox (d := 239) (by decide) 6))
    simp only [Int.cast_ofNat, Nat.cast_ofNat] at h'
    rw [show Real.pi = 16 * Real.arctan 5⁻¹ - 4 * Real.arctan 239⁻¹ by
      linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]]
    exact h'
  exact RI.mem_of_subset h (by decide +kernel) (by decide +kernel)

/- The exponential tail after the first omitted term is dominated by a
geometric progression with ratio at most 1/2. -/
lemma exp_tail {x r : ℝ} {m : ℕ} (hx : |x| ≤ r) (hr : r / (m.succ : ℝ) ≤ 1/2) :
    |Real.exp x - ∑ j ∈ Finset.range m, x^j / j.factorial| ≤
      r^m / m.factorial * 2 := by
  have hn : ‖(x:ℂ)‖ ≤ r := by simpa using hx
  have ht := Complex.exp_bound' (n := m) (x := x)
    ((div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)).trans hr)
  have h : ‖(↑(Real.exp x - ∑ j ∈ Finset.range m, x^j / j.factorial) : ℂ)‖ ≤
      r^m / m.factorial * 2 := by
    push_cast
    exact ht.trans (by gcongr)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

def RI.taylor (a : RI) : ℕ → RI × RI
  | 0 => (RI.point 1, RI.point 1)
  | n+1 =>
    let previous := a.taylor n
    let term := (previous.1.mul a).divNat (n+1)
    (term, previous.2.add term)

lemma RI.mem_taylor {a : RI} {x : ℝ} (hx : a.Mem x) (n : ℕ) :
    (a.taylor n).1.Mem (x^n/(n.factorial : ℝ)) ∧
    (a.taylor n).2.Mem (∑ j ∈ Finset.range (n+1), x^j/(j.factorial : ℝ)) := by
  induction n with
  | zero => simpa [RI.taylor] using And.intro (RI.mem_point 1) (RI.mem_point 1)
  | succ n ih =>
    have hf : x^(n+1)/((n+1).factorial : ℝ) = (x^n/(n.factorial : ℝ))*x/((n+1:ℕ):ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    rw [Finset.sum_range_succ, hf]
    have h := RI.mem_divNat (RI.mem_mul ih.1 hx) (Nat.succ_pos n)
    exact ⟨h, RI.mem_add ih.2 h⟩

def RI.square (a : RI) : ℕ → RI
  | 0 => a
  | n+1 => (a.square n).mul (a.square n)

lemma RI.mem_square {a : RI} {x : ℝ} (hx : a.Mem x) (n : ℕ) :
    (a.square n).Mem (x^(2^n)) := by
  induction n with
  | zero => simpa [RI.square] using hx
  | succ n ih =>
    rw [RI.square, pow_succ, pow_mul, pow_two]
    exact RI.mem_mul ih ih

def expBox (a : RI) (k : ℕ := 10) : RI :=
  (((a.divNat (2^k)).taylor 26).2.widen 1).square k

lemma mem_expBox {a : RI} {x : ℝ} (hx : a.Mem x) (k : ℕ)
    (hk : |x| ≤ (2:ℝ)^k / 8) : (expBox a k).Mem (Real.exp x) := by
  have hb : |x / ((2^k:ℕ):ℝ)| ≤ 1/8 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((2^k:ℕ):ℝ)), div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have ht := (RI.mem_taylor (RI.mem_divNat hx (by positivity : 0 < 2^k)) 26).2
  have he := RI.mem_widen (r := 1) ht
    ((exp_tail (m := 27) hb (by norm_num)).trans (by norm_num [scale]))
  have h := RI.mem_square he k
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)] at h
  exact h

def reduced (a : RI) (q : ℤ) := a.sub ((RI.point (2*q)).mul piBox)

def cisBox (a : RI) (q : ℤ := 0) : CI :=
  let z := CI.mk (RI.point 0) (reduced a q)
  (((z.divNat 32).taylor 26).2.widen 1).square 5

def cosBox (a : RI) (q : ℤ := 0) : RI := (cisBox a q).re
def sinBox (a : RI) (q : ℤ := 0) : RI := (cisBox a q).im

end LJKernelIV
