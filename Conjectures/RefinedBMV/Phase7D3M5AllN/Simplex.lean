import Weights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace RefinedBMV.Phase7H
noncomputable section
set_option maxHeartbeats 4000000

def row113 (w : Weights) : ℝ :=
  w.w032 + 3*w.w041 + w.w122 - 2*w.w131 + w.w140 + w.w212 - 2*w.w221 + w.w230 + w.w302 - 2*w.w311 + w.w320 + 3*w.w401 + w.w410

def row122 (w : Weights) : ℝ :=
  3*w.w023 + 3*w.w032 + 2*w.w113 - 4*w.w122 + 2*w.w131 + w.w203 - w.w212 - w.w221 + w.w230 + 2*w.w302 - 4*w.w311 + 2*w.w320 + 3*w.w401 + 3*w.w410

def row131 (w : Weights) : ℝ :=
  3*w.w014 + w.w023 + w.w104 - 2*w.w113 + w.w122 + w.w203 - 2*w.w212 + w.w221 + w.w302 - 2*w.w311 + w.w320 + w.w401 + 3*w.w410

def row212 (w : Weights) : ℝ :=
  w.w023 + 2*w.w032 + 3*w.w041 + 2*w.w113 - w.w122 - 4*w.w131 + 3*w.w140 + 3*w.w203 - 4*w.w212 - w.w221 + 2*w.w230 + 3*w.w302 + 2*w.w311 + w.w320

def row221 (w : Weights) : ℝ :=
  3*w.w014 + 2*w.w023 + w.w032 + 3*w.w104 - 4*w.w113 - w.w122 + 2*w.w131 + 2*w.w203 - w.w212 - 4*w.w221 + 3*w.w230 + w.w302 + 2*w.w311 + 3*w.w320

def row311 (w : Weights) : ℝ :=
  w.w014 + w.w023 + w.w032 + w.w041 + 3*w.w104 - 2*w.w113 - 2*w.w122 - 2*w.w131 + 3*w.w140 + w.w203 + w.w212 + w.w221 + w.w230

def Boundary (w : Weights) : Prop :=
  0 ≤ row113 w ∧ 0 ≤ row122 w ∧ 0 ≤ row131 w ∧ 0 ≤ row212 w ∧ 0 ≤ row221 w ∧ 0 ≤ row311 w

def Rows (w : Weights) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → Boundary (w.scale x y z)

theorem Weights.scale_nonneg {w : Weights} (hw : w.Nonneg) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : (w.scale x y z).Nonneg := by
  obtain ⟨h014, h023, h032, h041, h104, h113, h122, h131, h140, h203, h212, h221, h230, h302, h311, h320, h401, h410⟩ := hw
  unfold Weights.Nonneg Weights.scale
  dsimp only
  exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩

def expanded (w : Weights) (s t u v : ℝ) : ℝ :=
  t*u*v^3*(w.w014 + w.w023 + w.w032 + w.w041) +
  t*u^2*v^2*(w.w023 + 2*w.w032 + 3*w.w041) +
  t*u^3*v*(w.w032 + 3*w.w041) +
  t*u^4*(w.w041) +
  t^2*u*v^2*(3*w.w014 + 2*w.w023 + w.w032) +
  t^2*u^2*v*(3*w.w023 + 3*w.w032) +
  t^2*u^3*(2*w.w032) +
  t^3*u*v*(3*w.w014 + w.w023) +
  t^3*u^2*(2*w.w023) +
  t^4*u*(w.w014) +
  s*u*v^3*(w.w104 + w.w203 + w.w302 + w.w401) +
  s*u^2*v^2*(w.w203 + 2*w.w302 + 3*w.w401) +
  s*u^3*v*(w.w302 + 3*w.w401) +
  s*u^4*(w.w401) +
  s*t*v^3*(w.w140 + w.w230 + w.w320 + w.w410) +
  s*t*u*v^2*(3*w.w014 + 3*w.w023 + 3*w.w032 + 3*w.w041 + 3*w.w104 - 2*w.w113 - 2*w.w122 - 2*w.w131 + 3*w.w140 + 3*w.w203 - 2*w.w212 - 2*w.w221 + 3*w.w230 + 3*w.w302 - 2*w.w311 + 3*w.w320 + 3*w.w401 + 3*w.w410) +
  s*t*u^2*v*(2*w.w023 + 4*w.w032 + 6*w.w041 + 2*w.w113 - w.w122 - 4*w.w131 + 3*w.w140 + 2*w.w203 - w.w212 - 4*w.w221 + 3*w.w230 + 4*w.w302 - 4*w.w311 + 3*w.w320 + 6*w.w401 + 3*w.w410) +
  s*t*u^3*(row113 w) +
  s*t^2*v^2*(w.w230 + 2*w.w320 + 3*w.w410) +
  s*t^2*u*v*(6*w.w014 + 4*w.w023 + 2*w.w032 + 3*w.w104 - 4*w.w113 - w.w122 + 2*w.w131 + 3*w.w203 - 4*w.w212 - w.w221 + 2*w.w230 + 3*w.w302 - 4*w.w311 + 4*w.w320 + 3*w.w401 + 6*w.w410) +
  s*t^2*u^2*(row122 w) +
  s*t^3*v*(w.w320 + 3*w.w410) +
  s*t^3*u*(row131 w) +
  s*t^4*(w.w410) +
  s^2*u*v^2*(3*w.w104 + 2*w.w203 + w.w302) +
  s^2*u^2*v*(3*w.w203 + 3*w.w302) +
  s^2*u^3*(2*w.w302) +
  s^2*t*v^2*(3*w.w140 + 2*w.w230 + w.w320) +
  s^2*t*u*v*(3*w.w014 + 3*w.w023 + 3*w.w032 + 3*w.w041 + 6*w.w104 - 4*w.w113 - 4*w.w122 - 4*w.w131 + 6*w.w140 + 4*w.w203 - w.w212 - w.w221 + 4*w.w230 + 2*w.w302 + 2*w.w311 + 2*w.w320) +
  s^2*t*u^2*(row212 w) +
  s^2*t^2*v*(3*w.w230 + 3*w.w320) +
  s^2*t^2*u*(row221 w) +
  s^2*t^3*(2*w.w320) +
  s^3*u*v*(3*w.w104 + w.w203) +
  s^3*u^2*(2*w.w203) +
  s^3*t*v*(3*w.w140 + w.w230) +
  s^3*t*u*(row311 w) +
  s^3*t^2*(2*w.w230) +
  s^4*u*(w.w104) +
  s^4*t*(w.w140)

theorem simplex_identity (w : Weights) (s t u v : ℝ) :
    orbitSum w (t+u+v) (s+u+v) (s+t+v) (t*u) (s*u) (s*t) (-(s*t*u)) =
    expanded w s t u v := by
  unfold orbitSum expanded row113 row122 row131 row212 row221 row311
  ring

theorem simplex_nonneg {w : Weights} (hw : w.Nonneg) (hb : Boundary w)
    {s t u v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ expanded w s t u v := by
  obtain ⟨h014, h023, h032, h041, h104, h113, h122, h131, h140, h203, h212, h221, h230, h302, h311, h320, h401, h410⟩ := hw
  obtain ⟨hrow113, hrow122, hrow131, hrow212, hrow221, hrow311⟩ := hb
  have e1112 : 3*w.w014 + 3*w.w023 + 3*w.w032 + 3*w.w041 + 3*w.w104 - 2*w.w113 - 2*w.w122 - 2*w.w131 + 3*w.w140 + 3*w.w203 - 2*w.w212 - 2*w.w221 + 3*w.w230 + 3*w.w302 - 2*w.w311 + 3*w.w320 + 3*w.w401 + 3*w.w410 =
      (1/2) * row113 w + (1/3) * row122 w + (1/2) * row131 w + (1/3) * row212 w + (1/3) * row221 w + (1/2) * row311 w := by
    simp only [row113, row122, row131, row212, row221, row311]
    ring
  have e1121 : 2*w.w023 + 4*w.w032 + 6*w.w041 + 2*w.w113 - w.w122 - 4*w.w131 + 3*w.w140 + 2*w.w203 - w.w212 - 4*w.w221 + 3*w.w230 + 4*w.w302 - 4*w.w311 + 3*w.w320 + 6*w.w401 + 3*w.w410 =
      (3/2) * row113 w + (1/2) * row122 w + (1/2) * row212 w := by
    simp only [row113, row122, row212]
    ring
  have e1211 : 6*w.w014 + 4*w.w023 + 2*w.w032 + 3*w.w104 - 4*w.w113 - w.w122 + 2*w.w131 + 3*w.w203 - 4*w.w212 - w.w221 + 2*w.w230 + 3*w.w302 - 4*w.w311 + 4*w.w320 + 3*w.w401 + 6*w.w410 =
      (1/2) * row122 w + (3/2) * row131 w + (1/2) * row221 w := by
    simp only [row122, row131, row221]
    ring
  have e2111 : 3*w.w014 + 3*w.w023 + 3*w.w032 + 3*w.w041 + 6*w.w104 - 4*w.w113 - 4*w.w122 - 4*w.w131 + 6*w.w140 + 4*w.w203 - w.w212 - w.w221 + 4*w.w230 + 2*w.w302 + 2*w.w311 + 2*w.w320 =
      (1/2) * row212 w + (1/2) * row221 w + (3/2) * row311 w := by
    simp only [row212, row221, row311]
    ring
  unfold expanded
  rw [e1112, e1121, e1211, e2111]
  positivity

theorem real_comparison {w : Weights} (hw : w.Nonneg) (hb : Rows w)
    {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 < a) (hb' : 0 < b) (hc : 0 < c)
    (hd : x*b*c+y*a*c+z*a*b+2*a*b*c ≤ x*y*z) :
    0 ≤ orbitSum w x y z (b*c) (a*c) (a*b) (-(a*b*c)) := by
  let X := x+a
  let Y := y+b
  let Z := z+c
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  let s := a/X
  let t := b/Y
  let u := c/Z
  let v := 1-s-t-u
  have hs : 0 ≤ s := div_nonneg ha.le hX.le
  have ht : 0 ≤ t := div_nonneg hb'.le hY.le
  have hu : 0 ≤ u := div_nonneg hc.le hZ.le
  have hv : 0 ≤ v := by
    unfold v s t u
    field_simp
    unfold X Y Z
    linarith only [hd]
  have he := simplex_nonneg (Weights.scale_nonneg hw hX.le hY.le hZ.le)
    (hb X Y Z hX.le hY.le hZ.le) hs ht hu hv
  rw [← simplex_identity] at he
  have e (i j k r q l : ℝ) :
      orbitSum (w.scale X Y Z) i j k r q l (-(s*t*u)) =
        orbitSum w (X*i) (Y*j) (Z*k) (Y*Z*r) (X*Z*q) (X*Y*l) (-(X*s*(Y*t)*(Z*u))) := by
    simp only [orbitSum, Weights.scale]
    ring
  have e0 : X*s = a := mul_div_cancel₀ _ hX.ne'
  have e1 : Y*t = b := mul_div_cancel₀ _ hY.ne'
  have e2 : Z*u = c := mul_div_cancel₀ _ hZ.ne'
  rw [e, show X*(t+u+v) = x by unfold v; unfold X at *; linear_combination -e0,
      show Y*(s+u+v) = y by unfold v; unfold Y at *; linear_combination -e1,
      show Z*(s+t+v) = z by unfold v; unfold Z at *; linear_combination -e2,
      mul_mul_mul_comm Y Z t u, mul_mul_mul_comm X Z s u, mul_mul_mul_comm X Y s t,
      e0, e1, e2] at he
  exact he

end
end RefinedBMV.Phase7H
