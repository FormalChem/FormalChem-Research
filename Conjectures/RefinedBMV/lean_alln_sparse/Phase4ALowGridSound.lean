import Phase4ALowMoment
namespace RefinedBMV.AllNCubic.Interior.LowOrders
open Finset
noncomputable section

private theorem cell_zero_of_empty (c : Cell) (e : ℝ) (k l : Nat) (h : c.coefficients = []) :
    c.term.moment 20 4 k l e = 0 := by simp [Term.moment,Cell.term,h,coeffPoly]

theorem sparse_moments (cs : List Cell) (e : ℝ) (k l : Nat) :
    ((cs.filter (fun c => !c.coefficients.isEmpty)).map fun c => c.term.moment 20 4 k l e).sum =
      (cs.map fun c => c.term.moment 20 4 k l e).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    by_cases empty : c.coefficients=[]
    · simp [empty,cell_zero_of_empty c e k l empty,ih]
    · simpa [List.filter_cons,List.isEmpty_iff,empty,ih]

theorem two_beta (cs : List Cell) (k : Nat) : twoMoment cs k 0 = betaMoment cs k := by
  simp [twoMoment,betaMoment]
theorem two_gap (cs : List Cell) (l : Nat) : twoMoment cs 0 l = gapMoment cs l := by
  simp [twoMoment,gapMoment]

theorem axial_zero (cs : List Cell) (k l : Nat) (e : ℝ) (he : 0<e) (hkl : k+l≤30)
    (h : cs.all Cell.valid=true) (small : (cs.map Cell.mass).sum < 2^60)
    (legal : ∀ c ∈ cs, c.beta.legal ∧ c.gap.legal) (numeric : twoMoment cs k l=0) :
    (cs.map fun c => c.term.moment 20 4 k l e).sum = 0 := by
  apply zero_of_moment_poly _ _ _ _ he legal
  apply moment_poly_zero _ _ _ hkl h (small.trans (by decide +kernel))
  exact numeric

private theorem axis_zero (r : Rate) (s : Nat) (e : ℝ) : (r.axis s).moment s 0 e = 1 := by
  simp [Rate.axis,Axis.moment,RefinedBMV.AllNCubic.gapMoment,cubeMean]

theorem extend_beta (cs : List Cell) (g : Rate) (e : ℝ) (k l : Nat)
    (common : ∀ c ∈ cs, c.gap=g) (zero : (cs.map fun c => c.term.moment 20 4 k 0 e).sum=0) :
    (cs.map fun c => c.term.moment 20 4 k l e).sum=0 := by
  have eq : (cs.map fun c => c.term.moment 20 4 k l e) =
      (cs.map fun c => c.term.moment 20 4 k 0 e * (g.axis 4).moment 4 l e) := by
    apply List.map_congr_left; intro c hc
    simp [Term.moment,Cell.term,common c hc,axis_zero]
  rw [eq,List.sum_map_mul_right,zero,zero_mul]

theorem extend_gap (cs : List Cell) (b : Rate) (e : ℝ) (k l : Nat)
    (common : ∀ c ∈ cs, c.beta=b) (zero : (cs.map fun c => c.term.moment 20 4 0 l e).sum=0) :
    (cs.map fun c => c.term.moment 20 4 k l e).sum=0 := by
  have eq : (cs.map fun c => c.term.moment 20 4 k l e) =
      (cs.map fun c => c.term.moment 20 4 0 l e * (b.axis 20).moment 20 k e) := by
    apply List.map_congr_left; intro c hc
    simp [Term.moment,Cell.term,common c hc,axis_zero,mul_right_comm]
  rw [eq,List.sum_map_mul_right,zero,zero_mul]

theorem cell_sum_dense {a b : Nat} (f : Fin a → Fin b → Cell) (k l : Nat) (e : ℝ) :
    ∑ j, ∑ i, (f i j).term.moment 20 4 k l e =
      ((List.ofFn fun j => List.ofFn fun i => f i j).flatten.map
        fun c => c.term.moment 20 4 k l e).sum := by
  simp [List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn]

end
end RefinedBMV.AllNCubic.Interior.LowOrders
