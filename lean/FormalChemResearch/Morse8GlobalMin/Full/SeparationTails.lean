module

public import FormalChemResearch.Morse8GlobalMin.Full.SeparationBounds

@[expose] public section


/-! Complete the unbounded parts of both comparisons analytically.
The triangle proof therefore does not depend on a diameter certificate. -/

namespace Morse8
open MorseSeparationAndTransition
set_option maxHeartbeats 1600000

noncomputable def axial (r a b : ℝ) :=
  (r^2+a^2-b^2)/(2*r*a)*forceAt a

noncomputable def artificial (r a b : ℝ) :=
  23/24*Real.sqrt (7/10*a^2+3/10*b^2-21/100*r^2)

noncomputable def arm (r a b : ℝ) :=
  virialAt a + axial r a b - 51/100*morsePair 3 (artificial r a b)

private theorem pair_nonpos {x : ℝ} (h : 1 ≤ x) : morsePair 3 x ≤ 0 := by
  have hu : 0 < morseU 3 x := Real.exp_pos _
  have hv : morseU 3 x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold morsePair
  nlinarith only [mul_le_mul_of_nonneg_left hv hu.le,hu]

private theorem decay {r c v : ℝ} (hc : 1 ≤ c) (hr : c ≤ r) (hu : morseU 3 c ≤ v) :
    morseU 3 r ≤ v ∧ -(2+3/10*c)*v ≤ virialAt r := by
  have hp : 0 < morseU 3 r := Real.exp_pos _
  have hv : morseU 3 r ≤ v := le_trans (Real.exp_le_exp.mpr
    (show 3*(1-r) ≤ 3*(1-c) by linarith)) hu
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3*(r-c))) hp.le
  have he : Real.exp (3*(r-c))*morseU 3 r = morseU 3 c := by
    rw [morseU,← Real.exp_add,morseU]
    congr 1
    ring
  rw [he] at hh
  have hl : r*morseU 3 r ≤ c*v := by
    nlinarith only [mul_le_mul_of_nonneg_left (hh.trans hu) (show 0 ≤ c by linarith),
      mul_nonneg (mul_nonneg (show 0 ≤ 3*c-1 by linarith) (sub_nonneg.mpr hr)) hp.le]
  unfold virialAt morsePair forceAt
  refine ⟨hv,?_⟩
  nlinarith only [hl,hv,sq_nonneg (morseU 3 r),
    mul_nonneg (show 0 ≤ r by linarith) (sq_nonneg (morseU 3 r))]

theorem radial_all (cover : radialBox.covered radialCheck) {s : ℝ} (hs : 1367/2000 ≤ s) :
    51/50*morsePair 3 (23/24*s)-1/500 ≤ virialAt s := by
  rcases le_total s 5 with h|h
  · exact radial_sound cover hs h
  have hu : morseU 3 5 ≤ 1/2000 := by
    have he := (fixed_exp (-12000000000000) (by decide +kernel)).2
    have hn : upperExp (-12000000000000) ≤ 500000000 := by decide +kernel
    have hh := he.trans (fp_mono hn)
    norm_num [morseU,fp,unitZ] at hh ⊢
    exact hh
  linarith only [(decay (by norm_num) h hu).2,
    pair_nonpos (show 1 ≤ 23/24*s by linarith only [h])]

private theorem far_arm {r a b : ℝ} (hr : 1367/2000 ≤ r) (hm : r ≤ 3987/5000)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a ≤ r+b) : -18/100 ≤ arm r a b := by
  have hu : morseU 3 2 ≤ 1/20 := by
    have he := (fixed_exp (-3000000000000) (by decide +kernel)).2
    have hn : upperExp (-3000000000000) ≤ 50000000000 := by decide +kernel
    have hh := he.trans (fp_mono hn)
    norm_num [morseU,fp,unitZ] at hh ⊢
    exact hh
  obtain ⟨hv,hw⟩ := decay (by norm_num) ha hu
  have hf : forceAt a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (Real.exp_pos _).le (by linarith only [hv])
  have hf' : -(1/20) ≤ forceAt a := by
    unfold forceAt
    nlinarith only [hv,sq_nonneg (morseU 3 a)]
  have hp : 0 < r := by linarith
  have hc : (r^2+a^2-b^2)/(2*r*a) ≤ 1 := by
    rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hp) (by linarith))]
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ a-r by linarith) (show a-r ≤ b by linarith) 2]
  have hm' : 1 ≤ artificial r a b := by
    have he : 3/2 ≤ Real.sqrt (7/10*a^2+3/10*b^2-21/100*r^2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [pow_le_pow_left₀ (by norm_num) ha 2,pow_le_pow_left₀ (by norm_num) hb 2,
        pow_le_pow_left₀ hp.le hm 2]
    unfold artificial
    linarith only [he]
  unfold arm axial
  linarith only [hw,hf',mul_le_mul_of_nonpos_right hc hf,pair_nonpos hm']

private theorem two_sides (r x t : ℝ) (hp : 0 < r) (hx : 1 ≤ x) (ht : 0 ≤ t) :
    arm r (r*x) (r*(x+t)) + arm r (r*(x+t)) (r*x) = triangleAt r x t := by
  have ha : 0 < x := by linarith
  have hb : 0 < x+t := by linarith
  have hl : artificial r (r*x) (r*(x+t)) = modelSide r x t (3/10) := by
    unfold artificial modelSide
    rw [show 7/10*(r*x)^2+3/10*(r*(x+t))^2-21/100*r^2 =
      r^2*(x*x-21/100+3/10*(t*(2*x+t))) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,mul_assoc]
  have hh : artificial r (r*(x+t)) (r*x) = modelSide r x t (7/10) := by
    unfold artificial modelSide
    rw [show 7/10*(r*(x+t))^2+3/10*(r*x)^2-21/100*r^2 =
      r^2*(x*x-21/100+7/10*(t*(2*x+t))) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,mul_assoc]
  unfold arm axial triangleAt
  rw [hl,hh]
  field_simp
  ring

private theorem ordered_triangle (cover : triBox.covered triCheck) {r a b : ℝ}
    (hr : 1367/2000 ≤ r) (hm : r ≤ 3987/5000) (ha : r ≤ a) (hab : a ≤ b)
    (h : b ≤ r+a) :
    (target:ℝ) < background + bond r + 6*(arm r a b + arm r b a) := by
  have hp : 0 < r := by linarith
  rcases le_total (a/r) (18/5) with hx|hx
  · have hx' : 1 ≤ a/r := (one_le_div hp).mpr ha
    have ht : 0 ≤ (b-a)/r := div_nonneg (sub_nonneg.mpr hab) hp.le
    have ht' : (b-a)/r ≤ 1 := (div_le_one hp).mpr (by linarith)
    have H := triangle_sound cover hr hm hx' hx ht ht'
    rw [← two_sides _ _ _ hp hx' ht,mul_div_cancel₀ _ hp.ne',
      show r*(a/r+(b-a)/r) = b by field_simp; ring] at H
    exact H
  · have ha' : 2 ≤ a := by linarith only [(le_div_iff₀ hp).mp hx,hr]
    have hb' := ha'.trans hab
    have hf : 0 ≤ forceAt r := mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith)))
    unfold target bond virialAt background
    push_cast
    linarith only [far_arm hr hm ha' hb' (by linarith),far_arm hr hm hb' ha' h,
      morsePair_ge_neg_one 3 r,hf,mul_nonneg hp.le hf]

theorem triangle_all (cover : triBox.covered triCheck) {r a b : ℝ}
    (hr : 1367/2000 ≤ r) (hm : r ≤ 3987/5000) (ha : r ≤ a) (hb : r ≤ b)
    (ha' : a ≤ r+b) (hb' : b ≤ r+a) :
    (target:ℝ) < background + bond r + 6*(arm r a b + arm r b a) := by
  rcases le_total a b with h|h
  · exact ordered_triangle cover hr hm ha h hb'
  · rw [add_comm (arm _ _ _)]
    exact ordered_triangle cover hr hm hb h ha'

end Morse8
