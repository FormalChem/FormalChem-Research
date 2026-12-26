module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Geometry

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8.Rigidity
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

def T (u v : ℝ) := u*v^3 + u^2*v^2 + u^3*v
def H (u v : ℝ) := 3*u*v^4 + 2*u^2*v^3 + u^3*v^2

theorem expansion {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    ljPair x = ljPair b + Pure3DSubclusters.slope b * (x-b) +
      (T x⁻¹ b⁻¹ ^2 + 2*(b⁻¹^3-1)*H x⁻¹ b⁻¹) * (x-b)^2 := by
  unfold ljPair Pure3DSubclusters.slope T H
  field_simp
  ring

def sLow (l h : ℝ) := 6 * ((l^3 - 1) / (if l ≤ 1 then l^7 else h^7))
def curvature (l h r : ℝ) :=
  T (h+r)⁻¹ h⁻¹ ^ 2 + 2 * min (h⁻¹^3 - 1) 0 * H (l-r)⁻¹ l⁻¹

theorem pair_lower {x b l h r : ℝ}
    (lp : 0 < l-r) (rp : 0 < r) (hl : l ≤ b) (hh : b ≤ h)
    (hx : l-r ≤ x) (hy : x ≤ h+r) :
    sLow l h ≤ Pure3DSubclusters.slope b ∧
    ljPair b + Pure3DSubclusters.slope b * (x-b) + curvature l h r * (x-b)^2 ≤ ljPair x := by
  have hx' := lp.trans_le hx
  have hl' : 0 < l := by linarith
  have hb := hl'.trans_le hl
  have hh' := hb.trans_le hh
  constructor
  · have es : Pure3DSubclusters.slope b = 6 * ((b^3-1)/b^7) := by unfold Pure3DSubclusters.slope; field_simp
    rw [es,sLow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans (b := (l^3-1)/b^7) ?_ (by gcongr)
    split_ifs with hs
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonpos_left (by gcongr) (by nlinarith [pow_le_pow_left₀ hl'.le hs 3])
    · exact div_le_div_of_nonneg_left (by nlinarith [pow_le_pow_left₀ zero_le_one (le_of_not_ge hs) 3])
        (by positivity) (by gcongr)
  rw [expansion hx' hb]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold curvature
  apply add_le_add
  · have h₁ := inv_anti₀ hx' hy
    have h₂ := inv_anti₀ hb hh
    unfold T
    gcongr
  · have h₁ := inv_anti₀ lp hx
    have h₂ := inv_anti₀ hl' hl
    have ht : H x⁻¹ b⁻¹ ≤ H (l-r)⁻¹ l⁻¹ := by unfold H; gcongr
    refine le_trans (mul_le_mul_of_nonpos_left ht
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (min_le_right _ _))) ?_
    apply mul_le_mul_of_nonneg_right _ (by unfold H; positivity)
    exact mul_le_mul_of_nonneg_left (min_le_of_left_le (sub_le_sub_right
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hb hh) 3) 1)) (by norm_num)

def radius (localBox : Bool) (i : Fin 6) : ℝ :=
  if localBox then 1/10000 else ![12/100,12/100,12/100,12/100,20/100,235/1000] i

def defect (localBox : Bool) : ℝ := if localBox then 1/10000000 else 34/10000
def weights (localBox : Bool) := if localBox then inner else outer
def budget (localBox : Bool) : ℝ := if localBox then 1/10000000000 else 2/625

theorem constants (localBox : Bool) (i : Fin 6) :
    let l := (limits i).1
    let h := (limits i).2
    let r := radius localBox i
    let c := curvature l h r
    let a := (weights localBox i).1
    let t := sLow l h - (weights localBox i).2
    0 < l-r ∧ 0 < r ∧ budget localBox < r ∧
    4*h*budget localBox ≤ (r-budget localBox)^2 ∧
    102/100*budget localBox + 408/10^10 ≤ defect localBox ∧
    0 < 4*c-a ∧ 0 ≤ t ∧ 0 ≤ (4*c-a)*t-a*c*defect localBox := by
  cases localBox <;> fin_cases i <;>
    norm_num [radius,limits,curvature,sLow,min_def,T,H,defect,weights,inner,outer,budget]

theorem young {p z d t a c e : ℝ}
    (hd : 0 ≤ d) (hz : z^2 ≤ e*d) (hp : 0 < 4*c-a) (ht : 0 ≤ t)
    (he : 0 ≤ (4*c-a)*t-a*c*e) : a*p^2 ≤ c*(2*p+z)^2 + t*d := by
  apply le_of_mul_le_mul_left _ hp
  have h : 0 ≤ (4*c-a)*t*d-a*c*z^2 := by
    rcases le_total 0 (a*c) with ha|ha
    · linarith only [mul_le_mul_of_nonneg_left hz ha,mul_nonneg he hd]
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _)).trans
        (mul_nonneg (mul_nonneg hp.le ht) hd))
  linarith only [h,sq_nonneg ((4*c-a)*p+2*c*z)]

def Near (X : Point) := frobSq (X-frame : Point) ≤ 1/10^10

theorem frame_bands (p : Pair) (hp : p ∈ unorderedPairs 8) :
    (limits (band p)).1 + 1/10000 ≤ sqDist frame p.1 p.2 ∧
      sqDist frame p.1 p.2 ≤ (limits (band p)).2 - 1/10000 ∧ sqDist frame p.1 p.2 ≤ 4 := by
  simp only [pairs,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [limits,band,frame,sqDist,Fin.sum_univ_three]

theorem delta (X D : Point) (i j : Fin 8) :
    sqDist (X+D) i j = sqDist X i j + 2 * projD X D i j + sqDist D i j := by
  simp only [sqDist,projD,Pi.add_apply,Fin.sum_univ_three]
  ring

theorem near_bounds {X : Point} (hx : Near X) (p : Pair) (hp : p ∈ unorderedPairs 8) :
    (limits (band p)).1 ≤ sqDist X p.1 p.2 ∧ sqDist X p.1 p.2 ≤ (limits (band p)).2 := by
  have hd := (edgeBound (X-frame) p.1 p.2 (mem_filter.mp hp).2.ne).trans
    (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hn := sq_nonnegative (X-frame) p.1 p.2
  obtain ⟨hl,hh,h4⟩ := frame_bands p hp
  have hq := (cauchy frame (X-frame) p.1 p.2).trans (mul_le_mul h4 hd hn (by norm_num))
  have he := delta frame (X-frame) p.1 p.2
  rw [add_sub_cancel] at he
  constructor <;> nlinarith only [hl,hh,hd,hn,hq,he]

theorem near_free {X : Point} (hx : Near X) : CollisionFree X := by
  have pos (i : Fin 6) : 0 < (limits i).1 := by fin_cases i <;> norm_num [limits]
  have lt (i j : Fin 8) (h : i < j) : 0 < sqDist X i j :=
    (pos _).trans_le (near_bounds hx (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩)).1
  intro i j ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact lt i j h
  · rw [Pure3DSubclusters.sq_symm]; exact lt j i h

theorem support {X D : Point} (hx : Near X) (localBox : Bool)
    (hD : 2*frobSq D ≤ budget localBox) (p : Pair) (hp : p ∈ unorderedPairs 8) :
    ljPair (sqDist X p.1 p.2) + 2*Pure3DSubclusters.slope (sqDist X p.1 p.2)*projD X D p.1 p.2 +
      form (weights localBox) D p ≤ ljPair (sqDist (X+D) p.1 p.2) := by
  let b := sqDist X p.1 p.2
  let d := sqDist D p.1 p.2
  let x := sqDist (X+D) p.1 p.2
  let a := projD X D p.1 p.2
  let t := projD frame D p.1 p.2
  let z := 2*(a-t)+d
  have hne := (mem_filter.mp hp).2.ne
  have hn : 0 ≤ d := sq_nonnegative D _ _
  have hd : d ≤ budget localBox := (edgeBound D _ _ hne).trans hD
  obtain ⟨hl,hh⟩ := near_bounds hx p hp
  obtain ⟨lp,rp,br,rad,loss,cp,st,det⟩ := constants localBox (band p)
  have ha : (2*a)^2 ≤ (radius localBox (band p)-budget localBox)^2 := by
    rw [mul_pow]
    refine le_trans ?_ rad
    rw [mul_assoc,show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left ((cauchy X D p.1 p.2).trans
      (mul_le_mul hh hd hn (by linarith only [hl,hh,lp,rp]))) (by norm_num)
  have ha' := abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs]) (sub_nonneg.mpr br.le) : |2*a| ≤ _)
  have ex : x = b + 2*a + d := delta X D _ _
  change (limits (band p)).1 ≤ b at hl
  change b ≤ (limits (band p)).2 at hh
  obtain ⟨hs,hc⟩ := pair_lower (x := x) lp rp hl hh
    (by linarith only [hl,ex,ha'.1,hn,hd]) (by linarith only [hh,ex,ha'.2,hd])
  have hu : (a-t)^2 ≤ 2/10^10*d := by
    have he : a-t = projD (X-frame) D p.1 p.2 := by
      simp only [a,t,projD,Pi.sub_apply,Fin.sum_univ_three]; ring
    rw [he]
    apply (cauchy _ _ _ _).trans
    apply mul_le_mul_of_nonneg_right _ hn
    unfold Near at hx
    linarith only [edgeBound (X-frame) _ _ hne,hx]
  have hz : z^2 ≤ defect localBox*d := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_right loss hn, mul_le_mul_of_nonneg_right hd hn,hu,
      sq_nonneg (d-100*(a-t))]
  have h := young (p := t) hn hz cp st det
  have eq : x-b = 2*t+z := by unfold z; linarith only [ex]
  rw [eq] at hc
  change ljPair b + 2*Pure3DSubclusters.slope b*a + ((weights localBox (band p)).1*t^2 +
    (weights localBox (band p)).2*d) ≤ ljPair x
  unfold z at hc h
  linarith only [hc,h,mul_le_mul_of_nonneg_right hs hn]

end
end Pure3DLJ8.Rigidity
