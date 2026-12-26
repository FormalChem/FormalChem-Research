module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Tangents

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Five
noncomputable section

def deviation (a b c d e f g : ℝ) :=
  (a-1)^2+(b-1)^2+(c-1)^2+(d-1)^2+(e-1)^2+(f-1)^2+(g-1)^2

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_five (u v w x y : ℝ) :
    (u+v+w+x-y)^2 ≤ 5*(u^2+v^2+w^2+x^2+y^2) := by
  linarith only [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (u-x),sq_nonneg (u+y),
    sq_nonneg (v-w),sq_nonneg (v-x),sq_nonneg (v+y),sq_nonneg (w-x),sq_nonneg (w+y),sq_nonneg (x+y)]

abbrev nearOne := Set.Icc (925/1000:ℝ) (111/100)

set_option maxHeartbeats 3000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_concentrate {a b c d e f g x y z u v w : ℝ}
    (ha : a ∈ nearOne) (hb : b ∈ nearOne) (hc : c ∈ nearOne) (hd : d ∈ nearOne)
    (he : e ∈ nearOne) (hf : f ∈ nearOne) (hg : g ∈ nearOne)
    (hx : 268/100 ≤ x) (hy : 268/100 ≤ y) (hz : 367/100 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (du : u ≤ 8/5*deviation a b c d e f g) (dv : v ≤ 8/5*deviation a b c d e f g)
    (dw : w ≤ 32/5*deviation a b c d e f g)
    (ex : x+u = a+c+e+g-f) (ey : y+v = b+d+e+f-g) (ez : z+w = 2*(a+b))
    (cost : ljPair x+ljPair y+ljPair z+ljPair a+ljPair b+ljPair c+ljPair d+
      ljPair e+ljPair f+ljPair g ≤ -717802375449/100000000000) :
    deviation a b c d e f g ≤ 56/100000 ∧ (x+u-3)^2+(y+v-3)^2+(z+w-4)^2 ≤ 18*(56/100000) := by
  have A := inner ha (Curvature.g 3+2*Curvature.g 4) (by norm_num [Curvature.g])
  have B := inner hb (Curvature.g 3+2*Curvature.g 4) (by norm_num [Curvature.g])
  have C := inner hc (Curvature.g 3) (by norm_num [Curvature.g])
  have D := inner hd (Curvature.g 3) (by norm_num [Curvature.g])
  have E := inner he (2*Curvature.g 3) (by norm_num [Curvature.g])
  have F := inner hf 0 le_rfl
  have G := inner hg 0 le_rfl
  have X := outer hx hu
  have Y := outer hy hv
  have Z := base hz hw
  have xx : (x+u-3)^2 ≤ 5*deviation a b c d e f g := by
    rw [ex]
    unfold deviation
    linarith only [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_five (a-1) (c-1) (e-1) (g-1) (f-1),sq_nonneg (b-1),sq_nonneg (d-1)]
  have yy : (y+v-3)^2 ≤ 5*deviation a b c d e f g := by
    rw [ey]
    unfold deviation
    linarith only [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_five (b-1) (d-1) (e-1) (f-1) (g-1),sq_nonneg (a-1),sq_nonneg (c-1)]
  have zz : (z+w-4)^2 ≤ 8*deviation a b c d e f g := by
    rw [ez]
    unfold deviation
    linarith only [sq_nonneg (a-b),sq_nonneg (c-1),sq_nonneg (d-1),sq_nonneg (e-1),
      sq_nonneg (f-1),sq_nonneg (g-1)]
  norm_num [Curvature.g,show ljPair 3 = -(53:ℝ)/729 by norm_num [ljPair],
    show ljPair 4 = -(127:ℝ)/4096 by norm_num [ljPair]] at A B C D E X Y Z
  have close : deviation a b c d e f g ≤ 56/100000 := by
    unfold deviation at du dv dw xx yy zz ⊢
    linarith only [A,B,C,D,E,F,G,X,Y,Z,xx,yy,zz,ex,ey,ez,du,dv,dw,cost]
  exact ⟨close,by linarith only [xx,yy,zz,close]⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss (x m z : ℝ) :
    (x-z)^2 ≤ 14/10*(x-m)^2 + 35/10*(m-z)^2 := by
  linarith only [sq_nonneg (2*(x-m)-5*(m-z))]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_unit {a : ℝ} (h : (a-1)^2 ≤ 56/100000) :
    a ∈ Set.Icc (976/1000:ℝ) (1024/1000) := by
  constructor <;> nlinarith

def region (X : Config 2 5) : Prop :=
  let s := Set.Icc (976/1000:ℝ) (1024/1000);
  268/100 ≤ sqDist X 0 1 ∧ 268/100 ≤ sqDist X 0 3 ∧ 268/100 ≤ sqDist X 1 2 ∧
  sqDist X 0 4 ∈ s ∧ sqDist X 1 4 ∈ s ∧ sqDist X 0 2 ∈ s ∧ sqDist X 1 3 ∈ s ∧
  sqDist X 2 3 ∈ s ∧ sqDist X 2 4 ∈ s ∧ sqDist X 3 4 ∈ s

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_small {x y z a b c d e f g u v w : ℝ}
    (h : deviation a b c d e f g ≤ 56/100000)
    (t : (x+u-3)^2+(y+v-3)^2+(z+w-4)^2 ≤ 18*(56/100000:ℝ))
    (lu : 0 ≤ u) (lv : 0 ≤ v) (lw : 0 ≤ w)
    (hu : u ≤ 8/5*deviation a b c d e f g) (hv : v ≤ 8/5*deviation a b c d e f g)
    (hw : w ≤ 32/5*deviation a b c d e f g) :
    (x-sqDist trapezoid 0 3)^2+(y-sqDist trapezoid 1 2)^2+(z-sqDist trapezoid 0 1)^2+
    (a-sqDist trapezoid 0 4)^2+(b-sqDist trapezoid 1 4)^2+(c-sqDist trapezoid 0 2)^2+
    (d-sqDist trapezoid 1 3)^2+(e-sqDist trapezoid 2 3)^2+(f-sqDist trapezoid 2 4)^2+
    (g-sqDist trapezoid 3 4)^2 ≤ 2*(104/1000:ℝ)^2 := by
  have A : (3-u-sqDist trapezoid 0 3)^2 ≤ (19/1000:ℝ)^2 := by
    norm_num [trapezoid,sqDist,Fin.sum_univ_two]
    nlinarith only [lu,hu,h,mul_nonneg lu (show 0 ≤ 1/1000-u by linarith)]
  have B : (3-v-sqDist trapezoid 1 2)^2 ≤ (19/1000:ℝ)^2 := by
    norm_num [trapezoid,sqDist,Fin.sum_univ_two]
    nlinarith only [lv,hv,h,mul_nonneg lv (show 0 ≤ 1/1000-v by linarith)]
  have C : (4-w-sqDist trapezoid 0 1)^2 ≤ (26/1000:ℝ)^2 := by
    norm_num [trapezoid,sqDist,Fin.sum_univ_two]
    nlinarith only [lw,hw,h,mul_nonneg lw (show 0 ≤ 4/1000-w by linarith)]
  have S : deviation (sqDist trapezoid 0 4) (sqDist trapezoid 1 4) (sqDist trapezoid 0 2)
      (sqDist trapezoid 1 3) (sqDist trapezoid 2 3) (sqDist trapezoid 2 4) (sqDist trapezoid 3 4) ≤
      18/100000 := by norm_num [deviation,sqDist,trapezoid,Fin.sum_univ_two]
  unfold deviation at S h
  linarith only [A,B,C,S,h,t,_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss x (3-u) (sqDist trapezoid 0 3),
    _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss y (3-v) (sqDist trapezoid 1 2),_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss z (4-w) (sqDist trapezoid 0 1),
    _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss a 1 (sqDist trapezoid 0 4),_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss b 1 (sqDist trapezoid 1 4),
    _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss c 1 (sqDist trapezoid 0 2),_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss d 1 (sqDist trapezoid 1 3),
    _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss e 1 (sqDist trapezoid 2 3),_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss f 1 (sqDist trapezoid 2 4),
    _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_triangleLoss g 1 (sqDist trapezoid 3 4)]

set_option maxHeartbeats 4000000 in
theorem candidate_region (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X)
    (hm : mask X = 21) : region X ∧ distanceError X trapezoid ≤ 2*(104/1000:ℝ)^2 := by
  obtain ⟨z,x,y,edges,_⟩ := lj5_candidate_bounds X h hm
  have a : sqDist X 0 4 ∈ nearOne := edges (0,4) (by decide)
  have b : sqDist X 1 4 ∈ nearOne := edges (1,4) (by decide)
  have c : sqDist X 0 2 ∈ nearOne := edges (0,2) (by decide)
  have d : sqDist X 1 3 ∈ nearOne := edges (1,3) (by decide)
  have e : sqDist X 2 3 ∈ nearOne := edges (2,3) (by decide)
  have f : sqDist X 2 4 ∈ nearOne := edges (2,4) (by decide)
  have g : sqDist X 3 4 ∈ nearOne := edges (3,4) (by decide)
  have band' {q : ℝ} (m : q ∈ nearOne) : band q := ⟨by linarith [m.1],by linarith [m.2]⟩
  let u := defect X 0 2 3
  let v := defect X 1 3 2
  let w := (X 0 0+X 1 0-2*X 4 0)^2+(X 0 1+X 1 1-2*X 4 1)^2
  let S := deviation (sqDist X 0 4) (sqDist X 1 4) (sqDist X 0 2) (sqDist X 1 3)
    (sqDist X 2 3) (sqDist X 2 4) (sqDist X 3 4)
  have lu : 0 ≤ u := by unfold u defect; positivity
  have lv : 0 ≤ v := by unfold v defect; positivity
  have lw : 0 ≤ w := by unfold w; positivity
  have hu : u ≤ 8/5*S := by
    have l := reflect_bound X 0 2 3 (band' f) (band' a) (band' c) (band' g) (band' e) x
    unfold u S deviation
    linarith only [l,sq_nonneg (sqDist X 1 4-1),sq_nonneg (sqDist X 1 3-1),
      sq_nonneg (sqDist X 2 4-1)]
  have hv : v ≤ 8/5*S := by
    have l := reflect_bound X 1 3 2 (band' g) (band' b) (band' d) (band' f)
      (by rw [Five.sym X 2 3]; exact band' e) y
    rw [Five.sym X 2 3] at l
    unfold v S deviation
    linarith only [l,sq_nonneg (sqDist X 0 4-1),sq_nonneg (sqDist X 0 2-1),
      sq_nonneg (sqDist X 3 4-1)]
  have hw : w ≤ 32/5*S := by
    unfold w
    simp only [u,v,defect] at hu hv
    linarith only [hu,hv,sq_nonneg (X 0 0-X 1 0+2*X 3 0-2*X 2 0),
      sq_nonneg (X 0 1-X 1 1+2*X 3 1-2*X 2 1)]
  have cost := lj5_minimum_upper X h
  norm_num [ljEnergy,pairs5] at cost
  obtain ⟨l,t⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_concentrate a b c d e f g x y z lu lv lw hu hv hw
    (by simp only [u,defect,sqDist,Fin.sum_univ_two]; ring)
    (by simp only [v,defect,sqDist,Fin.sum_univ_two]; ring)
    (by simp only [w,sqDist,Fin.sum_univ_two]; ring)
    (by linarith only [cost])
  refine ⟨⟨by linarith only [z],x,y,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals first
    | apply _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_unit; unfold deviation at l; nlinarith only [l,sq_nonneg (sqDist X 0 4-1),
        sq_nonneg (sqDist X 1 4-1),sq_nonneg (sqDist X 0 2-1),sq_nonneg (sqDist X 1 3-1),
        sq_nonneg (sqDist X 2 3-1),sq_nonneg (sqDist X 2 4-1),sq_nonneg (sqDist X 3 4-1)]
    | norm_num [distanceError,pairs5]; linarith only [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Region_small l t lu lv lw hu hv hw]

end
end MorseAnd2DLJ.Five
