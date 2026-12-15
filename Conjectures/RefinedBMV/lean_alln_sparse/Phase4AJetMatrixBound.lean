import Phase4AJetMatrixValue
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
open Finset
noncomputable section

private theorem hom_at (d h : Nat) (c : Int) (le : h ≤ d) (x t : ℝ) (tx : x*(1+t)=t) :
    (homTerm d h c).realValue t=(c:ℝ)*x^h*(1+t)^d := by
  have eq : t^h=x^h*(1+t)^h := by rw [←mul_pow,tx]
  have pow : (1+t)^h*(1+t)^(d-h)=(1+t)^d := by rw [←pow_add,Nat.add_sub_cancel' le]
  simp only [homTerm,onePlus,Expression.realValue,Int.cast_one,eq]
  linear_combination (c:ℝ)*x^h*pow

private theorem segment_at {seg : Segment} {rev : Bool} {fixed n : Nat} {bases : Nat→Basis}
    (h : seg.check rev fixed n bases=true) (x t : ℝ) (tx : x*(1+t)=t) :
    (segmentExpr rev seg).realValue t=weightValue rev seg x*(1+t)^14 := by
  obtain ⟨ab,_⟩ := Bool.and_eq_true_iff.mp h
  have shape := (Bool.and_eq_true_iff.mp ab).2
  simp only [segmentExpr,Expression.realSum,List.map_map,Function.comp_def,weightValue,←List.sum_map_mul_right]
  apply congrArg List.sum; apply List.map_congr_left
  intro i hi
  exact hom_at _ _ _ (of_decide_eq_true (List.all_eq_true.mp shape i hi)).2.2.2 x t tx

private theorem jet_at (j : Jet) (t x : ℝ) (tx : x*(1+t)=t) :
    (jetExpr j).realValue t=j.approx x*(1+t)^32 := by
  simp only [jetExpr,Expression.realSum,List.map_map,Function.comp_def,Jet.approx,sum_mul]
  rw [←List.sum_toFinset _ (List.nodup_range (n:=33)),List.toFinset_range]
  exact sum_congr rfl (fun i hi => hom_at 32 i _ (by have := mem_range.mp hi; omega) x t tx)

private theorem product_at (rev : Bool) (fixed n : Nat) (gs : List Segment) (bases : Nat→Basis) (jets : Nat→Jet)
    (ok : ∀ s∈gs,s.check rev fixed n bases=true) (x t : ℝ) (tx : x*(1+t)=t) :
    (productExpr rev gs jets).realValue t=
      (gs.map (fun s => weightValue rev s x*(jets s.axis).approx x)).sum*(1+t)^46 := by
  simp only [productExpr,Expression.realSum,List.map_map,Function.comp_def,←List.sum_map_mul_right]
  apply congrArg List.sum; apply List.map_congr_left
  intro s hs
  simp only [Expression.realValue,segment_at (ok s hs) x t tx,jet_at _ t x tx]
  rw [show (1+t)^46=(1+t)^14*(1+t)^32 from pow_add (1+t) 14 32]
  ring

theorem matrix_projection (rev : Bool) (fixed n k peak : Nat) (target : Target) (g : Group)
    (bases : Nat→Basis) (jets : Nat→Jet) (r : Phase4AChargeRow) (code : Nat)
    (hp : 0 < peak) (valid : g.check target rev fixed n bases=true)
    (vb : ∀ i < n,(bases i).valid=true) (vj : ∀ i < n,(jets i).check (bases i) k peak=true)
    (checked : matrixCheck g.segments jets r code=true)
    (e : ℝ) (he : InRange 22 e) :
    modelValue (tagControl r code) (r.controls-1) (22*e) ≤ scale k peak*groupValue rev target fixed k e := by
  apply extend_group_bound rev target k fixed peak (r.controls-1) _ _ e he
  intro z hz hez
  let x := 22*z
  let t := x/(1-x)
  have hx : 0 < x := by dsimp [x]; positivity
  have h1 : x < 1 := by dsimp [x]; linarith
  have ht : 0 < t := div_pos hx (sub_pos.mpr h1)
  have tx : x*(1+t)=t := by dsimp [t]; field_simp [(sub_pos.mpr h1).ne']; ring
  have yx : (1-x)*(1+t)=1 := by dsimp [t]; field_simp [(sub_pos.mpr h1).ne']; ring
  have vs := (Bool.and_eq_true_iff.mp valid).2
  have ok (s : Segment) (h : s∈g.segments) := List.all_eq_true.mp vs s h
  have pos := matrix_poly_positive rev fixed n k peak g.segments bases jets r code ok vj checked t ht.le
  have hd := (of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1).1
  let d := r.controls-1
  let m := modelValue (tagControl r code) d x
  let a := (g.segments.map fun s => weightValue rev s x*(jets s.axis).approx x).sum
  let err := (matrixError g.segments jets:ℝ)
  have pow : (1+t)^(46-d)*(1+t)^d=(1+t)^46 := by rw [←pow_add,Nat.sub_add_cancel hd]
  simp only [matrixExpr,onePlus,Expression.realValue,Int.cast_natCast,Int.cast_one,Int.cast_ofNat,
    product_at rev fixed n g.segments bases jets ok x t tx,model_real _ _ t x tx yx] at pos
  change 0 ≤ a*(1+t)^46-err*(1+t)^46-2*(1+t)^(46-d)*(m*(1+t)^d) at pos
  have reduced : 0 ≤ (a-err-2*m)*(1+t)^46 := by
    calc
      _ ≤ _ := pos
      _ = _ := by linear_combination -2*m*pow
  have pm := nonneg_of_mul_nonneg_left reduced (by positivity : 0 < (1+t)^46)
  have lower := controlled_sum rev fixed n k peak g target bases jets valid vb vj z ⟨hz,hez.le⟩
  rw [scaled_eq k peak hp] at lower
  change a-err ≤ 2*scale k peak*groupValue rev target fixed k z at lower
  change m ≤ scale k peak*groupValue rev target fixed k z
  linarith

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
