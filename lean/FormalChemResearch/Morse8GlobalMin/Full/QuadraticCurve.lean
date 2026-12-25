module

public import FormalChemResearch.Morse8GlobalMin.Full.SeparationBounds
public import FormalChemResearch.Morse8GlobalMin.Full.ProjectedForm

@[expose] public section


/-! A centered enclosure for a quadratic in squared distance and radial force.
The exponential divided difference is between its two endpoint slopes.
The other divided differences are algebraic identities. -/

namespace Morse8
open MorseSeparationAndTransition
set_option maxHeartbeats 650000

structure QuadCurve where
  linear : ℤ
  square : ℤ
  force : ℤ
  variance : ℤ
  mixed : ℤ

noncomputable def QuadCurve.eval (p : QuadCurve) (s : ℝ) :=
  let g := morseGamma 3 s
  let q := s*s
  morsePair 3 s + q*(fp p.linear + fp p.square*q) +
    g*(fp p.force + fp p.variance*g + fp p.mixed*q)

def Fixed.forceRatio (b : Fixed) := b.f*b⁻¹

theorem Fixed.has.forceRatio {b : Fixed} {s : ℝ} (h : b.has s)
    (hg : b.good = true) (hp : 0 < b.lo) : b.forceRatio.has (morseGamma 3 s) := by
  rw [show morseGamma 3 s = forceAt s*s⁻¹ by unfold morseGamma forceAt; rw [div_eq_mul_inv]; ring]
  exact (h.f hg).mul (h.inv hp)

def QuadCurve.range (p : QuadCurve) (b : Fixed) :=
  let q := b*b
  let g := b.forceRatio
  b.v + q*(fixed p.linear + fixed p.square*q) +
    g*(fixed p.force + fixed p.variance*g + fixed p.mixed*q)

theorem QuadCurve.range_has (p : QuadCurve) {b : Fixed} {s : ℝ} (h : b.has s)
    (hg : b.good = true) (hp : 0 < b.lo) : (p.range b).has (p.eval s) := by
  have hq := h.mul h
  have hf := h.forceRatio hg hp
  exact ((h.v hg).add (hq.mul ((fixed_has _).add ((fixed_has _).mul hq)))).add
    (hf.mul (((fixed_has _).add ((fixed_has _).mul hf)).add ((fixed_has _).mul hq)))

def midFixed (b : Fixed) := fixed ((b.lo+b.hi)/2)

def expSlope (b : Fixed) := fixed (-3000000000000)*b.u

private theorem exp_support (x y : ℝ) :
    morseU 3 y + (x-y)*(-3*morseU 3 y) ≤ morseU 3 x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3*(1-x)-3*(1-y)))
    (Real.exp_pos (3*(1-y))).le
  rw [← Real.exp_add,sub_add_cancel] at h
  unfold morseU
  linarith only [h]

private theorem slope_exists {b : Fixed} {s t : ℝ} (hs : b.has s) (ht : b.has t)
    (hg : b.good = true) :
    ∃ u, (expSlope b).has u ∧ morseU 3 s - morseU 3 t = (s-t)*u := by
  have hn : (fixed (-3000000000000)).has (-3) := by norm_num [Fixed.has,fixed,fp,unitZ]
  have h₁ := hn.mul (hs.u hg)
  have h₂ := hn.mul (ht.u hg)
  have ha := exp_support s t
  have hb := exp_support t s
  rcases lt_trichotomy s t with h|h|h
  · refine ⟨(morseU 3 s-morseU 3 t)/(s-t),⟨?_,?_⟩,(mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne)).symm⟩
    · exact h₁.1.trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr (by linarith only [hb]))
    · exact le_trans ((div_le_iff_of_neg (sub_neg.mpr h)).mpr (by linarith only [ha])) h₂.2
  · exact ⟨_,h₁,by simp [h]⟩
  · refine ⟨(morseU 3 s-morseU 3 t)/(s-t),⟨?_,?_⟩,(mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')).symm⟩
    · exact h₂.1.trans ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith only [ha]))
    · exact le_trans ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith only [hb])) h₁.2

def QuadCurve.slope (p : QuadCurve) (b m : Fixed) :=
  let u := expSlope b
  let g := b.forceRatio
  let z := m.forceRatio
  let dg := (u*(b.u+m.u-oneZ)-z)*b⁻¹
  u*(b.u+m.u-twoZ) +
    (b+m)*(fixed p.linear + fixed p.square*(b*b+m*m) + fixed p.mixed*g) +
    dg*(fixed p.force + fixed p.variance*(g+z) + fixed p.mixed*(m*m))

def QuadCurve.centered (p : QuadCurve) (b : Fixed) :=
  let m := midFixed b
  p.range m + (b-m)*p.slope b m

def QuadCurve.check (p : QuadCurve) (floor : ℤ) (b : Fixed) : Bool :=
  b.good && (midFixed b).good && decide (0 < b.lo ∧ b.lo ≤ b.hi ∧
    -8000000000000 ≤ b.forceRatio.lo ∧ b.forceRatio.hi ≤ 8000000000000 ∧
    floor ≤ (p.centered b).lo)

private theorem quad_secant (p : QuadCurve) {s t u : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hu : morseU 3 s - morseU 3 t = (s-t)*u) :
    p.eval s = p.eval t + (s-t) * (
      u*(morseU 3 s+morseU 3 t-2) +
      (s+t)*(fp p.linear + fp p.square*(s*s+t*t) + fp p.mixed*morseGamma 3 s) +
      ((u*(morseU 3 s+morseU 3 t-1)-morseGamma 3 t)*s⁻¹)*
        (fp p.force + fp p.variance*(morseGamma 3 s+morseGamma 3 t) + fp p.mixed*(t*t))) := by
  have h₁ : morsePair 3 s - morsePair 3 t = (s-t)*u*(morseU 3 s+morseU 3 t-2) := by
    rw [← hu]
    unfold morsePair
    ring
  have h₂ : morseGamma 3 s - morseGamma 3 t =
      (s-t)*((u*(morseU 3 s+morseU 3 t-1)-morseGamma 3 t)*s⁻¹) := by
    rw [← mul_assoc,mul_sub,← mul_assoc,← hu]
    unfold morseGamma
    field_simp
    ring
  unfold QuadCurve.eval
  dsimp only
  linear_combination h₁ + (fp p.force + fp p.variance*(morseGamma 3 s+morseGamma 3 t) +
    fp p.mixed*(t*t)) * h₂

theorem QuadCurve.sound (p : QuadCurve) {l : ℤ} {b : Fixed} {s : ℝ}
    (ok : p.check l b = true) (hs : b.has s) :
    fp l ≤ p.eval s ∧ |morseGamma 3 s| ≤ 8 := by
  obtain ⟨h,hl⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hg,hg'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hab,ha,hb,hc⟩ := of_decide_eq_true hl
  let m := midFixed b
  let t := fp ((b.lo+b.hi)/2)
  have ht : m.has t := fixed_has ((b.lo+b.hi)/2)
  have htm : b.has t := ⟨fp_mono (by omega), fp_mono (by omega)⟩
  have hpos : 0 < m.lo := by change 0 < (b.lo+b.hi)/2; omega
  have hsp : 0 < s := lt_of_lt_of_le (div_pos (show (0:ℝ) < (b.lo:ℝ) by exact_mod_cast hp)
    (by norm_num [unitZ] : (0:ℝ) < unitZ)) hs.1
  have htp : 0 < t := lt_of_lt_of_le (div_pos (show (0:ℝ) < (b.lo:ℝ) by exact_mod_cast hp)
    (by norm_num [unitZ] : (0:ℝ) < unitZ)) htm.1
  have gf := hs.forceRatio hg hp
  have gz := ht.forceRatio hg' hpos
  refine ⟨?_,abs_le.mpr ⟨le_trans ?_ gf.1,gf.2.trans ?_⟩⟩
  · obtain ⟨u,heu,hu⟩ := slope_exists hs htm hg
    have h₁ : oneZ.has 1 := by norm_num [Fixed.has,oneZ,fixed,fp,unitZ]
    have h₂ : twoZ.has 2 := by norm_num [Fixed.has,twoZ,fixed,fp,unitZ]
    have hsum := (hs.u hg).add (ht.u hg')
    have hdg := ((heu.mul (hsum.sub h₁)).sub gz).mul (hs.inv hp)
    have hx := ((heu.mul (hsum.sub h₂)).add ((hs.add ht).mul
      (((fixed_has p.linear).add ((fixed_has p.square).mul ((hs.mul hs).add (ht.mul ht)))).add
        ((fixed_has p.mixed).mul gf)))).add
          (hdg.mul (((fixed_has p.force).add ((fixed_has p.variance).mul (gf.add gz))).add
            ((fixed_has p.mixed).mul (ht.mul ht))))
    rw [quad_secant p hsp htp hu]
    have hy := ((p.range_has ht hg' hpos).add ((hs.sub ht).mul hx)).1
    unfold QuadCurve.centered QuadCurve.slope at hc
    dsimp only at hc
    apply le_trans (fp_mono hc)
    dsimp only [m] at hy
    exact hy
  · exact le_trans (by norm_num [fp,unitZ]) (fp_mono ha)
  · exact (fp_mono hb).trans (by norm_num [fp,unitZ])

end Morse8
