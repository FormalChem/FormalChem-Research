import BoxSeries
import BoxExpressions

namespace RefinedBMV.AllNCubic.Interior
open BoxExpr
noncomputable section

open BoxChartFormula

private theorem evAdd (e β q : ℝ) (u v : E) :
    value e β q (u+v) = value e β q u + value e β q v := rfl
private theorem evMul (e β q : ℝ) (u v : E) :
    value e β q (u*v) = value e β q u * value e β q v := rfl
private theorem evSub (e β q : ℝ) (u v : E) :
    value e β q (u-v) = value e β q u - value e β q v := rfl
private theorem evNeg (e β q : ℝ) (u : E) : value e β q (-u) = -value e β q u := by
  change (((0:ℕ):ℚ):ℝ) - value e β q u = -value e β q u
  simp
private theorem evNum (e β q : ℝ) (n : ℕ) :
    value e β q (OfNat.ofNat n : E) = (n:ℝ) := by
  change ((n:ℚ):ℝ) = _
  simp
private theorem evAlpha (e β q : ℝ) (he : 0 < e) :
    value e β q alphaGap = gapL e (β+q) := by
  simp [alphaGap,bA,evAdd,evMul,value,chart_add he]

private theorem evRates (e β q : ℝ) :
    value e β q aA = Real.exp (-e*(β+q)) ∧
    value e β q (.expRate (-1) (-1) (-1) (-1)) = Real.exp ((-1-e)*(β+q)) ∧
    value e β q (.expRate (-2/3) 0 (-2/3) 0) = Real.exp ((-2/3)*(β+q)) ∧
    value e β q (.expRate (-2/3) 0 (-1/3) 0) = Real.exp ((-2/3)*(β+q)+(-1/3)*(-q)) := by
  norm_num [aA,value] <;> repeat' apply And.intro
  all_goals ring_nf

private theorem evBoundary (e β q : ℝ) (he : 0 < e) :
    value e β q ua.v = (boundaryH e he).val (β+q) ∧
    value e β q ua.d = (boundaryH e he).d (β+q) ∧
    value e β q ub.v = (boundaryH e he).val β ∧
    value e β q ub.d = (boundaryH e he).d β ∧
    value e β q ub.dd = (boundaryH e he).dd β := by
  obtain ⟨rA,rT,rC,_⟩ := evRates e β q
  simp only [ua,ub,u,js,jc,jm,ja,jscale,jr,la,lb,jgap,evSub,evMul,evAdd,evNeg,evNum,
    evAlpha e β q he,rA,rT,rC,rTail,massE,half,third,bA,value,
    boundaryH,Jet.const,Jet.sub,Jet.rate,Jet.add,Jet.mul,ellJet,Jet.smul]
  norm_num <;> repeat' apply And.intro
  all_goals ring_nf

private theorem evMixed (e β q : ℝ) (he : 0 < e) :
    value e β q mixed.v = (iD e he).val (β+q) (-q) ∧
    value e β q mixed.x = (iD e he).dx (β+q) (-q) ∧
    value e β q mixed.y = (iD e he).dy (β+q) (-q) ∧
    value e β q mixed.xy = (iD e he).xy (β+q) (-q) := by
  obtain ⟨rA,rT,_,rC⟩ := evRates e β q
  simp only [mixed,subM,addM,mulM,scaleM,atQ,atB,atX,jr,la,lb,lq,jgap,evSub,evMul,
    evAdd,evNeg,evNum,evAlpha e β q he,rA,rT,rC,rTail,massE,half,third,bA,vA,value,
    iD,InteriorJet.sub,InteriorJet.add,InteriorJet.smul,InteriorJet.mul,InteriorJet.ofX,
    InteriorJet.ofQ,InteriorJet.ofBeta,InteriorJet.rate,ellJet,Jet.rate]
  norm_num <;> repeat' apply And.intro
  all_goals ring_nf

theorem box_physical_factors (e β q : ℝ) (he : 0 < e) :
    value e β q boxGExpr = Real.exp (9*β+q) * boxG e he β q ∧
    value e β q boxHExpr = Real.exp (2*β+2*q) * boxH e he β q ∧
    value e β q boxPExpr = Real.exp (10*β+2*q) * boxP e he β q ∧
    value e β q boxQExpr = boxQ e q := by
  obtain ⟨hA,hAd,hB,hBd,hBdd⟩ := evBoundary e β q he
  obtain ⟨hv,hx,hy,hxy⟩ := evMixed e β q he
  obtain ⟨rA,_,_,_⟩ := evRates e β q
  simp only [boxGExpr,boxHExpr,boxPExpr,boxQExpr,pExpr,z4,evAdd,evSub,evMul,evNeg,evNum,
    hA,hAd,hB,hBd,hBdd,hv,hx,hy,hxy,evAlpha e β q he,rA,bA,vA,half,value,
    boxG,boxH,boxP,boxQ,interiorZ4,interiorP,iA]
  norm_num <;> repeat' apply And.intro
  all_goals ring_nf <;> simp

def boxExactPoly (k l : ℕ) :=
  ((boxGExpr*boxGExpr*boxHExpr)-(boxPExpr*boxPExpr*boxQExpr)).poly k l

theorem box_physical_coeff {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (e : ℝ) (he : InRange 22 e) (K L : ℕ) :
    coeff Finset.univ term 20 4 K L e =
      (K.factorial:ℝ)*L.factorial*evalRat (boxExactPoly K L) (22*e) := by
  let expr := (boxGExpr*boxGExpr*boxHExpr)-(boxPExpr*boxPExpr*boxQExpr)
  apply box_coeff_of_represents term hrep he (a := fun k l => evalRat (expr.poly k l) (22*e))
  convert expr.poly_represents he.1 using 1 <;> first | rfl | skip
  funext β q
  obtain ⟨hg,hh,hp,hv⟩ := box_physical_factors e β q he.1
  simp only [expr,evSub,evMul,hg,hh,hp,hv]
  rw [show Real.exp (20*β+4*q) = Real.exp (9*β+q)^2 * Real.exp (2*β+2*q) by
    rw [sq,← Real.exp_add,← Real.exp_add]; congr 1 <;> ring]
  have h : Real.exp (10*β+2*q)^2 = Real.exp (9*β+q)^2 * Real.exp (2*β+2*q) := by
    simp only [sq,← Real.exp_add]
    congr 1 <;> ring
  linear_combination (boxP e he.1 β q ^ 2 * boxQ e q) * h

end
end RefinedBMV.AllNCubic.Interior
