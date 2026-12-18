import InteriorGeometry
namespace RefinedBMV.AllNCubic
noncomputable section

def invEll (e : ℝ) (he : 0 < e) : Jet where
  val w := (gapL e w)⁻¹
  d w := -iA e w/gapL e w^2
  dd w := e*iA e w/gapL e w^2+2*iA e w^2/gapL e w^3
  hd w hw := by
    simpa [ellJet,iA,Pi.inv_def] using ((ellJet e he).hd w hw).inv (gapL_pos he hw).ne'
  hdd w hw := by
    have h₁ := ((Jet.rate (-e)).hd w hw).neg
    have h₂ := ((ellJet e he).hd w hw).pow 2
    apply (h₁.div h₂ (pow_ne_zero _ (gapL_pos he hw).ne')).congr_deriv
    simp only [Jet.rate,ellJet,Pi.pow_apply,Pi.neg_apply,iA]
    field_simp [(gapL_pos he hw).ne']
    ring

def interiorLinear (e : ℝ) (he : 0 < e) :=
  (((InteriorJet.ofX (invEll e he)).mul (InteriorJet.ofBeta (prefactor e he))).mul
    (InteriorJet.ofQ (invEll e he))).mul (iD e he)

def interiorZ4 (e : ℝ) (he : 0 < e) (β q : ℝ) : ℝ :=
  let x := β+q
  let y := -q
  let D := iD e he
  let la := gapL e x
  let lb := gapL e β
  let lq := gapL e q
  let a := iA e x
  let b := iA e β
  let v := iA e q
  let shifted := D.dx x y + D.val x y/2
  let first := la*lb*shifted-(a*lb+b*la)*D.val x y
  let firstY := la*b*shifted + la*lb*(D.xy x y+D.dy x y/2) -
    (a*b-e*b*la)*D.val x y-(a*lb+b*la)*D.dy x y
  4*(lb*lq*(firstY+first/2)+(lb*v-2*b*lq)*first)

/-- Clearing the three geometric denominators in the mixed derivative of the linear term. -/
theorem interior_linear_xy (e : ℝ) (he : 0 < e) {x y : ℝ} (h : Chart x y) :
    (interiorLinear e he).xy x y =
      Real.exp ((x+y)/2) * interiorZ4 e he (x+y) (-y) /
      (4*gapL e x^2*gapL e (x+y)^3*gapL e (-y)^2) := by
  have h₁ := (gapL_pos he (show 0 < x by linarith [h.1,h.2])).ne'
  have h₂ := (gapL_pos he h.1).ne'
  have h₃ := (gapL_pos he (neg_pos.mpr h.2)).ne'
  dsimp only [interiorLinear,InteriorJet.mul,InteriorJet.ofX,InteriorJet.ofQ,InteriorJet.ofBeta,
    prefactor,invEll,interiorZ4,ellM,ellT,iA]
  simp only [neg_neg,add_neg_cancel_right]
  field_simp [h₁,h₂,h₃]
  ring

def interiorP (e : ℝ) (he : 0 < e) (β q : ℝ) : ℝ :=
  let h := boundaryH e he
  let α := β+q
  let la := gapL e α
  let lb := gapL e β
  let a := iA e α
  let b := iA e β
  let ua := h.val α
  let ub := h.val β
  let va := la*h.d α - 2*a*ua
  let vb := lb*h.d β - 2*b*ub
  let wb := lb^2*h.dd β-4*lb*b*h.d β + (6*b^2+2*e*b*lb)*ub
  let mb := vb+lb*ub
  (lb*ub*va + la*ua*mb)*mb + 2*la*ua*(ub*wb-vb^2)

def interiorRoot (e : ℝ) (he : 0 < e) (hh : ∀ u, 0 < u → 0 < (boundaryH e he).val u) :=
  let g := (boundaryH e he).sqrt hh
  (InteriorJet.ofX ((invEll e he).mul g)).mul (InteriorJet.ofBeta ((prefactor e he).mul g))

/-- The mixed derivative of the geometric mean contributes P with its exact positive divisors. -/
theorem interior_root_xy (e : ℝ) (he : 0 < e) (hh : ∀ u, 0 < u → 0 < (boundaryH e he).val u)
    {x y : ℝ} (h : Chart x y) :
    (interiorRoot e he hh).xy x y = Real.exp ((x+y)/2)*interiorP e he (x+y) (-y) /
      (4*gapL e x^2*gapL e (x+y)^3 *
        Real.sqrt ((boundaryH e he).val x) * Real.sqrt ((boundaryH e he).val (x+y))^3) := by
  have hx : 0 < x := by linarith [h.1,h.2]
  have h₁ := (gapL_pos he hx).ne'
  have h₂ := (gapL_pos he h.1).ne'
  have hA := Real.sq_sqrt (hh x hx).le
  have hB := Real.sq_sqrt (hh _ h.1).le
  have ha := (Real.sqrt_pos.mpr (hh x hx)).ne'
  have hb := (Real.sqrt_pos.mpr (hh _ h.1)).ne'
  dsimp only [interiorRoot,InteriorJet.mul,InteriorJet.ofX,InteriorJet.ofBeta,
    Jet.sqrt,Jet.mul,prefactor,invEll,interiorP,ellM,ellT,iA]
  simp only [add_neg_cancel_right,zero_mul,zero_add]
  field_simp [h₁,h₂,ha,hb]
  generalize h₀ : (boundaryH e he).val x = A at *
  generalize h₀' : (boundaryH e he).val (x+y) = B at *
  generalize hsa : Real.sqrt A = SA at *
  generalize hsb : Real.sqrt B = SB at *
  rw [← hA,← hB]
  ring

def uniformInteriorSquare (e : ℝ) (he : 0 < e) (β q : ℝ) :=
  (interiorZ4 e he β q)^2 * (boundaryH e he).val (β+q) * ((boundaryH e he).val β)^3 -
    (gapL e q)^4 * (interiorP e he β q)^2

theorem interior_curvature_of_square (e : ℝ) (he : 0 < e) (hh : ∀ u, 0 < u → 0 < (boundaryH e he).val u)
    {x y : ℝ} (h : Chart x y) (hz : 0 ≤ interiorZ4 e he (x+y) (-y))
    (hc : 0 ≤ uniformInteriorSquare e he (x+y) (-y)) :
    0 ≤ (interiorLinear e he).xy x y - (interiorRoot e he hh).xy x y := by
  have hx : 0 < x := by linarith [h.1,h.2]
  let a := Real.sqrt ((boundaryH e he).val x)
  let b := Real.sqrt ((boundaryH e he).val (x+y))
  let q := gapL e (-y)
  let z := interiorZ4 e he (x+y) (-y)
  let p := interiorP e he (x+y) (-y)
  have ha : 0 < a := Real.sqrt_pos.mpr (hh x hx)
  have hb : 0 < b := Real.sqrt_pos.mpr (hh _ h.1)
  have hq : 0 < q := gapL_pos he (neg_pos.mpr h.2)
  have hA : a^2 = (boundaryH e he).val x := Real.sq_sqrt (hh x hx).le
  have hB : b^2 = (boundaryH e he).val (x+y) := Real.sq_sqrt (hh _ h.1).le
  unfold uniformInteriorSquare at hc
  rw [add_neg_cancel_right,← hA,← hB] at hc
  change 0 ≤ z^2*a^2*(b^2)^3-q^4*p^2 at hc
  have hsq : (q^2*p)^2 ≤ (z*a*b^3)^2 := by nlinarith only [hc]
  have hpq : q^2*p ≤ z*a*b^3 := by
    have : 0 ≤ z*a*b^3 := mul_nonneg (mul_nonneg hz ha.le) (pow_nonneg hb.le _)
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg this))
  rw [interior_linear_xy e he h,interior_root_xy e he hh h]
  change 0 ≤ Real.exp _*z/(4*gapL e x^2*gapL e (x+y)^3*q^2) -
    Real.exp _*p/(4*gapL e x^2*gapL e (x+y)^3*a*b^3)
  have hL := gapL_pos he hx
  have hM := gapL_pos he h.1
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (4*Real.exp ((x+y)/2)*gapL e x^2*gapL e (x+y)^3)*(q^2*p) := by ring
    _ ≤ (4*Real.exp ((x+y)/2)*gapL e x^2*gapL e (x+y)^3)*(z*a*b^3) :=
      mul_le_mul_of_nonneg_left hpq (by positivity)
    _ = _ := by ring

end
end RefinedBMV.AllNCubic
