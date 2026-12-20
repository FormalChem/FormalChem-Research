import AllNCubicCore

set_option autoImplicit false

namespace RefinedBMV.AllNCubic
open Filter
open scoped Topology

noncomputable section

/-- Second-order jet on the open positive half-line. -/
structure Jet where
  val : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ
  hd : ∀ w, 0 < w → HasDerivAt val (d w) w
  hdd : ∀ w, 0 < w → HasDerivAt d (dd w) w

namespace Jet

def const (a : ℝ) : Jet where
  val _ := a
  d _ := 0
  dd _ := 0
  hd w _ := hasDerivAt_const w a
  hdd w _ := hasDerivAt_const w 0

def rate (a : ℝ) : Jet where
  val w := Real.exp (a*w)
  d w := a*Real.exp (a*w)
  dd w := a*(a*Real.exp (a*w))
  hd w _ := by simpa [mul_comm] using (((hasDerivAt_id w).const_mul a).exp)
  hdd w _ := by
    apply HasDerivAt.const_mul
    simpa [mul_comm] using (((hasDerivAt_id w).const_mul a).exp)

def add (f g : Jet) : Jet where
  val w := f.val w + g.val w
  d w := f.d w + g.d w
  dd w := f.dd w + g.dd w
  hd w hw := (f.hd w hw).add (g.hd w hw)
  hdd w hw := (f.hdd w hw).add (g.hdd w hw)

def sub (f g : Jet) : Jet where
  val w := f.val w - g.val w
  d w := f.d w - g.d w
  dd w := f.dd w - g.dd w
  hd w hw := (f.hd w hw).sub (g.hd w hw)
  hdd w hw := (f.hdd w hw).sub (g.hdd w hw)

def mul (f g : Jet) : Jet where
  val w := f.val w * g.val w
  d w := f.d w * g.val w + f.val w * g.d w
  dd w := f.dd w * g.val w + 2*f.d w*g.d w + f.val w*g.dd w
  hd w hw := (f.hd w hw).mul (g.hd w hw)
  hdd w hw := by
    apply (((f.hdd w hw).mul (g.hd w hw)).add ((f.hd w hw).mul (g.hdd w hw))).congr_deriv
    ring

def smul (a : ℝ) (f : Jet) : Jet where
  val w := a*f.val w
  d w := a*f.d w
  dd w := a*f.dd w
  hd w hw := (f.hd w hw).const_mul a
  hdd w hw := (f.hdd w hw).const_mul a

def sqrt (f : Jet) (h : ∀ w, 0 < w → 0 < f.val w) : Jet where
  val w := Real.sqrt (f.val w)
  d w := f.d w/(2*Real.sqrt (f.val w))
  dd w := (2*f.val w*f.dd w-(f.d w)^2)/(4*Real.sqrt (f.val w)^3)
  hd w hw := (f.hd w hw).sqrt (h w hw).ne'
  hdd w hw := by
    have hp := h w hw
    have hs := Real.sqrt_pos.mpr hp
    apply ((f.hdd w hw).div (((f.hd w hw).sqrt hp.ne').const_mul 2)
      (mul_ne_zero (by norm_num) hs.ne')).congr_deriv
    field_simp
    linear_combination 8*f.dd w*(Real.sq_sqrt hp.le)

theorem d_eq {f g : Jet} (h : ∀ w, 0 < w → f.val w = g.val w) (w : ℝ) (hw : 0 < w) :
    f.d w = g.d w := by
  have he : f.val =ᶠ[𝓝 w] g.val := (lt_mem_nhds hw).mono h
  exact (f.hd w hw).unique ((g.hd w hw).congr_of_eventuallyEq he)

theorem dd_eq {f g : Jet} (h : ∀ w, 0 < w → f.val w = g.val w) (w : ℝ) (hw : 0 < w) :
    f.dd w = g.dd w := by
  have he : f.d =ᶠ[𝓝 w] g.d := (lt_mem_nhds hw).mono (d_eq h)
  exact (f.hdd w hw).unique ((g.hdd w hw).congr_of_eventuallyEq he)

end Jet

def ellJet (e : ℝ) (he : 0 < e) : Jet where
  val w := gapL e w
  d w := Real.exp (-e*w)
  dd w := -e*Real.exp (-e*w)
  hd w hw := by
    have h := ((hasDerivAt_const w (1:ℝ)).sub ((Jet.rate (-e)).hd w hw)).div_const e
    apply h.congr_deriv
    dsimp [Jet.rate]
    field_simp
    ring
  hdd w _ := by simpa [mul_comm] using (((hasDerivAt_id w).const_mul (-e)).exp)

theorem gapL_pos {e w : ℝ} (he : 0 < e) (hw : 0 < w) : 0 < gapL e w := by
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos he) hw))) he

/-- Geometric numerator and diagonal numerator in the finite exponential form. -/
def boundaryBase (e : ℝ) := (Jet.const 1).sub (Jet.rate (-1-e))
def boundaryH (e : ℝ) (he : 0 < e) : Jet :=
  let l := ellJet e he
  ((Jet.const 1).sub ((Jet.rate (-1-e)).mul ((Jet.const 1).add (l.smul (1+e))))).sub
    ((((l.mul l).mul (Jet.rate (-2/3))).smul ((1+e)*(1+2*e)/2)))

def ellM (e w : ℝ) := gapL e w / 2 - Real.exp (-e*w)
def ellT (e w : ℝ) := (gapL e w)^2/4 - gapL e w*Real.exp (-e*w) +
  e*gapL e w*Real.exp (-e*w) + 2*Real.exp (-e*w)^2

/-- The jet of exp(w/2)/L(w) with the denominators left factored. -/
def prefactor (e : ℝ) (he : 0 < e) : Jet where
  val w := Real.exp (w/2)/gapL e w
  d w := Real.exp (w/2)*ellM e w/gapL e w^2
  dd w := Real.exp (w/2)*ellT e w/gapL e w^3
  hd w hw := by
    have h := ((Jet.rate (1/2)).hd w hw).div ((ellJet e he).hd w hw) (gapL_pos he hw).ne'
    simp only [Jet.rate,ellJet,one_div,inv_mul_eq_div] at h
    apply h.congr_deriv
    unfold ellM
    ring
  hdd w hw := by
    have hE := (Jet.rate (1/2)).hd w hw
    have hL := (ellJet e he).hd w hw
    have hM := (hL.div_const 2).sub ((Jet.rate (-e)).hd w hw)
    have h := (hE.mul hM).div (hL.pow 2) (pow_ne_zero _ (gapL_pos he hw).ne')
    simp only [Jet.rate,ellJet,one_div,inv_mul_eq_div] at h
    apply h.congr_deriv
    unfold ellT
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
    field_simp [(gapL_pos he hw).ne']
    ring

def uniformZ (e : ℝ) (w : ℝ) :=
  let b := boundaryBase e
  ellT e w*b.val w + 2*gapL e w*ellM e w*b.d w + gapL e w^2*b.dd w

def uniformP (e : ℝ) (he : 0 < e) (w : ℝ) :=
  let h := boundaryH e he
  ellT e w*(h.val w)^2 + gapL e w*ellM e w*h.val w*h.d w +
    gapL e w^2*(h.val w*h.dd w/2-(h.d w)^2/4)

def uniformBoundarySquare (e : ℝ) (he : 0 < e) (w : ℝ) :=
  (uniformZ e w)^2*((boundaryH e he).val w)^3 - (uniformP e he w)^2

theorem uniformZ_eq (e : ℝ) (he : 0 < e) {w : ℝ} (hw : 0 < w) :
    ((prefactor e he).mul (boundaryBase e)).dd w =
    Real.exp (w/2)/gapL e w^3 * uniformZ e w := by
  dsimp only [Jet.mul, prefactor, uniformZ]
  field_simp [(gapL_pos he hw).ne']

theorem uniformP_eq (e : ℝ) (he : 0 < e) (hh : ∀ w, 0 < w → 0 < (boundaryH e he).val w)
    {w : ℝ} (hw : 0 < w) :
    ((prefactor e he).mul ((boundaryH e he).sqrt hh)).dd w =
    Real.exp (w/2)/gapL e w^3 * (uniformP e he w / (Real.sqrt ((boundaryH e he).val w))^3) := by
  have hs := Real.sqrt_pos.mpr (hh w hw)
  dsimp only [Jet.mul, Jet.sqrt, prefactor, uniformP]
  field_simp [(gapL_pos he hw).ne', hs.ne']
  generalize hE : Real.exp (w/2) = E
  generalize hL : gapL e w = L
  generalize hM : ellM e w = M
  generalize hT : ellT e w = T
  generalize h₀ : (boundaryH e he).val w = H at *
  have hh₀ : Real.sqrt H ^ 2 = H := Real.sq_sqrt (Real.sqrt_pos.mp hs).le
  generalize hS : Real.sqrt H = S at *
  rw [← hh₀]
  ring

end
end RefinedBMV.AllNCubic
