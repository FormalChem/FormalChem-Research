import Phase4AFactors
namespace RefinedBMV.AllNCubic.Interior.Phase4ASource
noncomputable section

def root (x : ℝ) := Real.exp (-x/3)
def step (e x : ℝ) := Real.exp (-e*x)

private theorem step_atom (e x : ℝ) : Real.exp (-e*x) = step e x := rfl

private theorem tail_atom (e x : ℝ) :
    Real.exp ((-1-e)*x) = root x^3*step e x := by
  unfold root step
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

private theorem center_atom (x : ℝ) : Real.exp ((-2/3)*x) = root x^2 := by
  unfold root
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem mixed_atom (x y : ℝ) :
    Real.exp ((-2/3)*(x+y)+(-1/3)*(-y)) = root x^2 * root y := by
  unfold root
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

private theorem root_add (x y : ℝ) : root (x+y) = root x * root y := by
  unfold root
  rw [← Real.exp_add]
  congr 1
  ring

private theorem step_add (e x y : ℝ) : step e (x+y) = step e x * step e y := by
  unfold step
  rw [← Real.exp_add,mul_add]

def atChart (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (e β q : ℝ) : ℝ :=
  F (root β) (root q) (step e β) (step e q) (gapL e β) (gapL e q) e

private theorem gap_add (e β q : ℝ) (he : 0 < e) :
    gapL e (β+q) = gapL e β + step e β * gapL e q := chart_add he β q

macro "physical_atoms" he:term : tactic =>
  `(tactic| simp only [add_neg_cancel_right,neg_neg,tail_atom,center_atom,mixed_atom,
      step_atom,root_add,step_add,gap_add _ _ _ $he])

macro "diagonal" he:term : tactic =>
  `(tactic| (dsimp only [boundaryH,ellJet,Jet.smul,Jet.mul,Jet.rate,Jet.const,Jet.add,Jet.sub,atChart]
             physical_atoms $he
             ring))

theorem ua_value (e β q : ℝ) (he : 0 < e) :
    2*(boundaryH e he).val (β+q) = atChart ua e β q := by
  unfold ua
  diagonal he

theorem ub_value (e β q : ℝ) (he : 0 < e) :
    2*(boundaryH e he).val β = atChart ub e β q := by
  unfold ub
  diagonal he

theorem dua_value (e β q : ℝ) (he : 0 < e) :
    2*(boundaryH e he).d (β+q) = atChart dua e β q := by
  unfold dua
  diagonal he

theorem dub_value (e β q : ℝ) (he : 0 < e) :
    2*(boundaryH e he).d β = atChart dub e β q := by
  unfold dub
  diagonal he

theorem ddub_value (e β q : ℝ) (he : 0 < e) :
    2*(boundaryH e he).dd β = atChart ddub e β q := by
  unfold ddub
  diagonal he

theorem z4_value (e β q : ℝ) (he : 0 < e) :
    18*interiorZ4 e he β q = atChart z4 e β q := by
  dsimp only [z4,atChart,interiorZ4,iA,iD,InteriorJet.ofX,InteriorJet.ofBeta,
    InteriorJet.ofQ,InteriorJet.rate,InteriorJet.sub,InteriorJet.mul,InteriorJet.smul,
    InteriorJet.add,ellJet,Jet.rate]
  physical_atoms he
  ring

def p72 (X Y U V b q e : ℝ) : ℝ :=
  let a := b+U*q
  let A := U*V
  let ha := ua X Y U V b q e
  let hb := ub X Y U V b q e
  let hbd := dub X Y U V b q e
  let va := a*dua X Y U V b q e-2*A*ha
  let vb := b*hbd-2*U*hb
  let wb := b^2*ddub X Y U V b q e-4*b*U*hbd+(6*U^2+2*e*U*b)*hb
  let mb := vb+b*hb
  9*((b*hb*va+a*ha*mb)*mb+2*a*ha*(hb*wb-vb^2))

theorem p72_value (e β q : ℝ) (he : 0 < e) :
    72*interiorP e he β q = atChart p72 e β q := by
  dsimp only [p72,atChart,interiorP,iA]
  have ha := ua_value e β q he
  have hb := ub_value e β q he
  have had := dua_value e β q he
  have hbd := dub_value e β q he
  have hbdd := ddub_value e β q he
  unfold atChart at ha hb had hbd hbdd
  rw [← ha,← hb,← had,← hbd,← hbdd]
  physical_atoms he
  ring

theorem square_value (e β q : ℝ) (he : 0 < e) :
    5184*uniformInteriorSquare e he β q =
      (atChart z4 e β q)^2 * atChart ua e β q * (atChart ub e β q)^3 -
        gapL e q^4*(atChart p72 e β q)^2 := by
  rw [← z4_value e β q he,← ua_value e β q he,← ub_value e β q he,← p72_value e β q he]
  unfold uniformInteriorSquare
  ring

end
end RefinedBMV.AllNCubic.Interior.Phase4ASource
