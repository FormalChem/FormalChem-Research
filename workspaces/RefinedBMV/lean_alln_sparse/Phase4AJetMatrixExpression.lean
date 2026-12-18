import Phase4AJetMatrixData
import Phase4AStripBudgetSound
import Phase4AExpressionSound
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets

def onePlus : Expression := .add (.constant 1) .coord
def homTerm (d h : Nat) (c : Int) : Expression :=
  .mul (.constant c) (.mul (.pow .coord h) (.pow onePlus (d-h)))
def segmentExpr (rev : Bool) (seg : Segment) := Expression.listSum (seg.ids.map fun i =>
  let w := rawWord rev i; homTerm 14 (phase4aWordDigit w 6) (rawCoefficient w))
def jetExpr (j : Jet) := Expression.listSum ((List.range 33).map (fun i => homTerm 32 i (j.signed i)))
def productExpr (rev : Bool) (gs : List Segment) (jets : Nat→Jet) :=
  Expression.listSum (gs.map fun s => Expression.mul (segmentExpr rev s) (jetExpr (jets s.axis)))
def matrixExpr (rev : Bool) (gs : List Segment) (jets : Nat→Jet) (r : Phase4AChargeRow) (code : Nat) : Expression :=
  let d := r.controls-1
  .sub (.sub (productExpr rev gs jets) (.mul (.constant (matrixError gs jets)) (.pow onePlus 46)))
    (.mul (.mul (.constant 2) (.pow onePlus (46-d))) (modelExpr d (tagControl r code)))

private theorem int_sum (xs : List Expression) (B : Int) :
    (Expression.listSum xs).integer B=(xs.map (Expression.integer B)).sum := by
  induction xs with
  | nil => simp [Expression.listSum,Expression.integer]
  | cons a xs ih => change _+(Expression.listSum xs).integer B=_; simp [ih]

private theorem hdegree (d h : Nat) (c : Int) (hi : h ≤ d) :
    (homTerm d h c).degree ≤ d ∧ (homTerm d h c).bound ≤ c.natAbs*2^d := by
  constructor
  · simp [homTerm,onePlus,Expression.degree]; omega
  · simp only [homTerm,onePlus,Expression.bound,one_pow,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide +kernel : 0 < 2) (Nat.sub_le ..))

private theorem h_eval (d h : Nat) (c : Int) : (homTerm d h c).integer homBase=c*hWeight d h := rfl

private theorem segment_shape {s : Segment} {rev : Bool} {fixed n : Nat} {bases : Nat→Basis}
    (h : s.check rev fixed n bases=true) :
    s.axis < n ∧ s.ids.all (segmentedShape rev fixed (bases s.axis))=true ∧
    (segmentExpr rev s).integer homBase=s.weight ∧ (s.ids.map (fun i => rawMass (rawWord rev i))).sum=s.mass := by
  obtain ⟨ab,cd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨c,d⟩ := of_decide_eq_true cd
  exact ⟨of_decide_eq_true a,b,by simpa only [segmentExpr,int_sum,List.map_map,Function.comp_def,h_eval] using c,d⟩

private theorem segment_bounds {s : Segment} {rev : Bool} {fixed n : Nat} {bases : Nat→Basis}
    (h : s.check rev fixed n bases=true) :
    (segmentExpr rev s).degree ≤ 14 ∧ (segmentExpr rev s).bound ≤ s.mass*2^14 := by
  obtain ⟨_,shape,_,mass⟩ := segment_shape h
  have b := list_degree_bound s.ids (fun i => homTerm 14 (phase4aWordDigit (rawWord rev i) 6) (rawCoefficient (rawWord rev i)))
    (fun i => rawMass (rawWord rev i)*2^14) 14 (by
      intro i hi
      have e := (of_decide_eq_true (List.all_eq_true.mp shape i hi)).2.2.2
      have v := hdegree 14 _ (rawCoefficient (rawWord rev i)) e
      simpa [rawCoefficient,rawMass,Int.natAbs_mul,Int.natAbs_pow] using v)
  simpa only [segmentExpr,List.sum_map_mul_right,mass] using b

private theorem jet_data {b : Basis} {j : Jet} {k peak : Nat} (h : j.check b k peak=true) :
    (jetExpr j).integer homBase=j.homogeneous ∧ (jetExpr j).degree ≤ 32 ∧ (jetExpr j).bound ≤ j.mass*2^32 := by
  obtain ⟨_,vals⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨mass,word⟩ := of_decide_eq_true vals
  have bnd := list_degree_bound (List.range 33) (fun i => homTerm 32 i (j.signed i)) (fun i => j.get i*2^32) 32 (by
    intro i hi
    have w := hdegree 32 i (j.signed i) (by have := List.mem_range.mp hi; omega)
    simpa [Jet.signed,Int.natAbs_mul,Int.natAbs_pow] using w)
  refine ⟨?_,bnd.1,?_⟩
  · simpa only [jetExpr,int_sum,List.map_map,Function.comp_def,h_eval] using word.symm
  · rw [List.sum_map_mul_right] at bnd
    exact bnd.2.trans (Nat.mul_le_mul_right _ (by omega))

theorem matrix_poly_positive (rev : Bool) (fixed n k peak : Nat) (gs : List Segment) (bases : Nat→Basis)
    (jets : Nat→Jet) (r : Phase4AChargeRow) (code : Nat)
    (segs : ∀ s∈gs,s.check rev fixed n bases=true)
    (okJet : ∀ i < n,(jets i).check (bases i) k peak=true)
    (h : matrixCheck gs jets r code=true) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (matrixExpr rev gs jets r code).realValue t := by
  obtain ⟨room,ds⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨degree,room⟩ := of_decide_eq_true room
  have jd (s : Segment) (hs : s∈gs) := jet_data (okJet s.axis (segment_shape (segs s hs)).1)
  have prod := list_degree_bound gs (fun s => Expression.mul (segmentExpr rev s) (jetExpr (jets s.axis)))
    (fun s => (s.mass*(jets s.axis).mass)*2^46) 46 (by
      intro s hs
      obtain ⟨a,b⟩ := segment_bounds (segs s hs)
      obtain ⟨_,c,d⟩ := jd s hs
      exact ⟨Nat.add_le_add a c,by
        calc
          _ ≤ _ := Nat.mul_le_mul b d
          _ = _ := by ring⟩)
  have m := model_degree_bound r code
  apply Expression.checked_value _ homBase _ t ht
  apply check_of_budget _ _ 46 _ _ _
  · change max (max (productExpr rev gs jets).degree (0+46*max 0 1))
        (0+(46-(r.controls-1))*max 0 1+(modelExpr (r.controls-1) (tagControl r code)).degree) ≤ 46
    have hp : (productExpr rev gs jets).degree ≤ 46 := prod.1
    have hm := m.1
    simp only [zero_add,show max (0:Nat) 1=1 from rfl,mul_one]; omega
  · have pb : (productExpr rev gs jets).bound ≤ matrixMass gs jets*2^46 := by
      simpa only [productExpr,matrixMass,List.sum_map_mul_right] using prod.2
    have total : (matrixExpr rev gs jets r code).bound ≤ (matrixMass gs jets+matrixError gs jets)*2^46+
        2*2^(46-(r.controls-1))*modelBudget (r.controls-1) r.bits := by
      simp only [matrixExpr,onePlus,Expression.bound,Int.natAbs_natCast,Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add_right pb _) (Nat.mul_le_mul_left _ m.2)
    have cast : ((matrixExpr rev gs jets r code).bound:Int) ≤
        (((matrixMass gs jets+matrixError gs jets)*2^46+2*2^(46-(r.controls-1))*modelBudget (r.controls-1) r.bits:Nat):Int) :=
      by exact_mod_cast total
    omega
  · have vals : (productExpr rev gs jets).integer homBase=matrixWord gs jets := by
      unfold productExpr matrixWord; rw [int_sum,List.map_map]
      apply congrArg List.sum; apply List.map_congr_left
      intro s hs
      simp only [Function.comp_apply,Expression.integer,(segment_shape (segs s hs)).2.2.1,(jd s hs).1]
    simpa only [matrixExpr,onePlus,Expression.integer,vals] using ds

end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
