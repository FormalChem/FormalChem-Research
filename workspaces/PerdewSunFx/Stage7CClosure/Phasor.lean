import Stage7CClosure.RadialEval

noncomputable section
namespace Stage7C.Reflect
open PerdewSunSchurPSD6

class Summation (ι : Type) [Fintype ι] where
  enclose {f : ι → ℝ} : ((i : ι) → Encl (f i)) → Encl (∑ i, f i)

open Summation

instance {n : ℕ} : Summation (Fin n) where
  enclose := Encl.total

instance {ι : Type} [Fintype ι] [Summation ι] : Summation (Option ι) where
  enclose := Encl.sumOpt enclose

instance {ι κ : Type} [Fintype ι] [Fintype κ] [Summation ι] [Summation κ] :
    Summation (ι × κ) where
  enclose {f} g :=
    (enclose (f := fun i => ∑ j, f (i,j)) fun i =>
      enclose (f := fun j => f (i,j)) fun j => g (i,j)).eqv
      (Fintype.sum_prod_type f).symm

structure Pair (z : ℂ) where
  re : Encl z.re
  im : Encl z.im

namespace Pair
variable {x t u : ℝ} {z w : ℂ}

def eqv (a : Pair z) (h : z = w) : Pair w :=
  ⟨a.re.eqv (congrArg Complex.re h),a.im.eqv (congrArg Complex.im h)⟩

def real (a : Encl x) : Pair (x : ℂ) := ⟨a,Encl.zero⟩

def conj (a : Pair z) : Pair (star z) := ⟨a.re,a.im.neg⟩

def mul (a : Pair z) (b : Pair w) : Pair (z*w) :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

def mag (a : Pair z) : Encl ‖z‖ :=
  ((a.re.mul a.re).add (a.im.mul a.im)).root.eqv (by
    rw [← Complex.normSq_apply,← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)])

def sum {ι : Type} [Fintype ι] [Summation ι] {f : ι → ℂ}
    (g : ∀ i, Pair (f i)) : Pair (∑ i, f i) :=
  ⟨(enclose (f := fun i => (f i).re) fun i => (g i).re).eqv (Complex.re_sum _ _).symm,
    (enclose (f := fun i => (f i).im) fun i => (g i).im).eqv (Complex.im_sum _ _).symm⟩

def amplitude (b v : ℕ) : Encl (signed b v) :=
  let r := (Encl.nat v).div (Encl.two.pow 52)
  if h : b = 0 then r.eqv (by rw [signed,ite_eq_left h])
  else r.neg.eqv (by rw [signed,ite_eq_right h,neg_div])

def coord (r : Row) (i : ℕ) : Pair (r.coord i) :=
  ⟨amplitude (limb r.negRe 1 i) (r.x i),amplitude (limb r.negIm 1 i) (r.y i)⟩

def coeff {ι : Type} (ix : ι → ℕ) (b : Block) (l : Fin (decode ix b).rank)
    (i : Option ι) : Pair ((decode ix b).coeff l i) :=
  match i with
  | none => coord (row b l.val) 0
  | some i => coord (row b l.val) (ix i+1)

def wave (k : ℕ) (a : Encl t) (ht : t ≤ 1) : Pair (phase (k / 8) t) :=
  let arg := ((Encl.nat k).div ((Encl.nat 8).eqv (by norm_num : ((8:ℕ):ℝ) = 8))).mul (a.log ht)
  ⟨arg.cosine.eqv (by rw [phase_eq_cos_add_sin]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]),
    arg.sine.eqv (by rw [phase_eq_cos_add_sin]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add])⟩

def form {ι : Type} [Fintype ι] [Summation ι] (ix : ι → ℕ) (b : Block)
    (l : Fin (decode ix b).rank)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ)
    (e : ∀ i j, Encl (K 1 t u i j)) : Pair (cBlockForm (decode ix b) l K 1 t u) :=
  sum (f := fun i => ∑ j, star ((decode ix b).coeff l i) *
    (decode ix b).coeff l j * (K 1 t u i j : ℂ)) fun i =>
    sum (f := fun j => star ((decode ix b).coeff l i) *
      (decode ix b).coeff l j * (K 1 t u i j : ℂ)) fun j =>
      (((coeff ix b l i).conj).mul (coeff ix b l j)).mul (real (e i j))

def blockReal {ι : Type} [Fintype ι] [Summation ι] (ix : ι → ℕ) (b : Block)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a : Encl t) (ht : t ≤ 1)
    (e : ∀ i j, Encl (K 1 t u i j)) : Encl (cBlockReal (decode ix b) K 1 t u) :=
  let z : Pair ((decode ix b).mode.factor (t/1)) :=
    (wave b.freq a ht).eqv (by rw [div_one]; rfl)
  let d := (real (Encl.one.div a)).eqv (by
    show ((1 / t : ℝ) : ℂ) = ((↑(1*t : ℝ) : ℂ))⁻¹
    simp)
  (sum (f := fun l => (decode ix b).mode.factor (t/1) * ((↑(1*t : ℝ) : ℂ))⁻¹ *
    cBlockForm (decode ix b) l K 1 t u) fun l =>
      (z.mul d).mul (form ix b l K e)).re

end Pair

def kernel {t u : ℝ} (a : Encl t) (r : Encl u) (ht : 0 < t) (ht' : t ≤ 1) (hu : 0 ≤ u) :
    Encl (complexScaledSmoothKernel certificate t u) :=
  let E := enclose (f := fun b => cBlockReal (certificate.E b)
    (hermiteScaledEntry6 certificate.p) 1 t u) fun b =>
      Pair.blockReal eIndex (block blocksE b.val) (hermiteScaledEntry6 certificate.p)
        a ht' (Encl.hermEntry a r ht)
  let Y := enclose (f := fun b => cBlockReal (certificate.Y b)
    (yukawaScaledEntry6 certificate.y) 1 t u) fun b =>
      Pair.blockReal Fin.val (block blocksY b.val) (yukawaScaledEntry6 certificate.y)
        a ht' (Encl.yukEntry a r ht hu)
  E.add Y

def residual {t u : ℝ} (a : Encl t) (r : Encl u) (ht : 0 < t) (ht' : t ≤ 1) (hu : 0 ≤ u) :
    Encl (complexScaledSmoothResidual certificate spec.alpha t u) :=
  let p := a.pow 3
  (p.add ((Encl.two.mul p).mul (kernel a r ht ht' hu))).sub
    ((((Encl.ofRat spec.alpha).mul p).mul (Encl.one.add a)).mul r)

end Stage7C.Reflect
