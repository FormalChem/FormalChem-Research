module

public import FormalChemResearch.RefinedBMV.Rows

@[expose] public section
namespace FormalChemResearch.RefinedBMV
noncomputable section

def bonus (w : Weight) (x y z a b c : ℝ) : ℝ :=
  w 023*z*c^2*b^2 + w 032*y*b^2*c^2 + 2*w 113*z*c^2*a*b +
  w 122*a*b*c*(y*c+z*b-2*b*c) + 2*w 131*y*b^2*a*c +
  w 203*z*c^2*a^2 + w 212*a*b*c*(x*c+z*a-2*a*c) +
  w 221*a*b*c*(x*b+y*a-2*a*b) + w 230*y*b^2*a^2 +
  w 302*x*a^2*c^2 + 2*w 311*x*a^2*b*c + w 320*x*a^2*b^2

set_option maxHeartbeats 2000000 in
theorem phase_identity (w : Weight) (x y z a b c L : ℝ) :
    orbit w x y z (L*b*c) (L*a*c) (L*a*b) (-L*a*b*c) =
      L * orbit w x y z (b*c) (a*c) (a*b) (-a*b*c) + L*(L-1)*bonus w x y z a b c := by
  unfold orbit bonus
  ring

private theorem cross {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*b ≤ x*y) : 0 ≤ x*b+y*a-2*a*b := by
  have hsq : (2*a*b)^2 ≤ (x*b+y*a)^2 := by
    nlinarith only [sq_nonneg (x*b-y*a), mul_le_mul_of_nonneg_right h (mul_nonneg ha hb)]
  exact sub_nonneg.mpr (le_of_sq_le_sq hsq (by positivity))

theorem bonus_nonneg {w : Weight} (hw : ∀ i, 0 ≤ w i) {x y z a b c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : b*c ≤ y*z) (hq : a*c ≤ x*z) (hr : a*b ≤ x*y) :
    0 ≤ bonus w x y z a b c := by
  have hp' := cross hy hz hb hc hp
  have hq' := cross hx hz ha hc hq
  have hr' := cross hx hy ha hb hr
  have h023 := hw 023
  have h032 := hw 032
  have h113 := hw 113
  have h122 := hw 122
  have h131 := hw 131
  have h203 := hw 203
  have h212 := hw 212
  have h221 := hw 221
  have h230 := hw 230
  have h302 := hw 302
  have h311 := hw 311
  have h320 := hw 320
  unfold bonus
  positivity

set_option maxHeartbeats 2500000 in
theorem orbit_scale (w : Weight) (X Y Z x y z p q r t : ℝ) :
    orbit w (X*x) (Y*y) (Z*z) (Y*Z*p) (X*Z*q) (X*Y*r) (X*Y*Z*t) =
    orbit (scale w X Y Z) x y z p q r t := by
  norm_num [orbit,scale]
  ring

theorem real_slice {w : Weight} (hw : ∀ i, 0 ≤ w i) (rows : Rows w) {x y z a b c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (det : x*b*c+y*a*c+z*a*b+2*a*b*c ≤ x*y*z) :
    0 ≤ orbit w x y z (b*c) (a*c) (a*b) (-a*b*c) := by
  let X := x+a
  let Y := y+b
  let Z := z+c
  have hX : 0 < X := add_pos_of_nonneg_of_pos hx ha
  have hY : 0 < Y := add_pos_of_nonneg_of_pos hy hb
  have hZ : 0 < Z := add_pos_of_nonneg_of_pos hz hc
  let s := a/X
  let h := b/Y
  let u := c/Z
  let v := 1-s-h-u
  have es : X*s = a := mul_div_cancel₀ _ hX.ne'
  have eh : Y*h = b := mul_div_cancel₀ _ hY.ne'
  have eu : Z*u = c := mul_div_cancel₀ _ hZ.ne'
  have hv : 0 ≤ v := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < X*Y*Z by positivity)
    have e : X*Y*Z*v = x*y*z - (x*b*c+y*a*c+z*a*b+2*a*b*c) := by
      calc
        _ = X*Y*Z - (X*s)*Y*Z - X*(Y*h)*Z - X*Y*(Z*u) := by unfold v; ring
        _ = _ := by rw [es,eh,eu]; unfold X Y Z; ring
    exact e.symm ▸ sub_nonneg.mpr det
  have hs := simplex_nonneg (w := scale w X Y Z)
    (fun i => by unfold scale; have := hw i; positivity) (rows X Y Z hX.le hY.le hZ.le)
    (show 0 ≤ s from div_nonneg ha.le hX.le) (show 0 ≤ h from div_nonneg hb.le hY.le)
    (show 0 ≤ u from div_nonneg hc.le hZ.le) hv
  rw [← simplex_identity, ← orbit_scale,
    show X*(h+u+v) = x by unfold v; unfold X at *; linear_combination -es,
    show Y*(s+u+v) = y by unfold v; unfold Y at *; linear_combination -eh,
    show Z*(s+h+v) = z by unfold v; unfold Z at *; linear_combination -eu,
    show Y*Z*(h*u) = b*c by rw [← eh, ← eu]; ring,
    show X*Z*(s*u) = a*c by rw [← es, ← eu]; ring,
    show X*Y*(s*h) = a*b by rw [← es, ← eh]; ring,
    show X*Y*Z*(-s*h*u) = -a*b*c by rw [← es, ← eh, ← eu]; ring] at hs
  exact hs

end
end FormalChemResearch.RefinedBMV
