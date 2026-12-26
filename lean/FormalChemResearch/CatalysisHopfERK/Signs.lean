module

public import FormalChemResearch.CatalysisHopfERK.Secant

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Slope
open Matrix Filter Polynomial

theorem hurwitz_det (J : Block)
    (hs : ∀ z : ℂ, (J.map Complex.ofReal).charpoly.IsRoot z → z.re < 0) : J.det < 0 := by
  have hp : 0 < J.charpoly.degree := by simp [charpoly_degree_eq_dim,Nine]
  have hl : 0 ≤ J.charpoly.leadingCoeff := by rw [J.charpoly_monic.leadingCoeff]; norm_num
  obtain ⟨t,ht,hv⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((J.charpoly.tendsto_atTop_of_leadingCoeff_nonneg hp hl).eventually_gt_atTop 0)).exists
  by_contra! h
  have h0 : J.charpoly.eval 0 ≤ 0 := by
    norm_num [eval_charpoly,Matrix.det_neg,Nine]; exact h
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ht.le J.charpoly.continuous.continuousOn ⟨h0,hv.le⟩
  have root : (J.map Complex.ofReal).charpoly.IsRoot u := by
    change (J.map Complex.ofRealHom).charpoly.IsRoot (Complex.ofRealHom u)
    rw [Matrix.charpoly_map]
    exact Polynomial.IsRoot.map Complex.ofRealHom eq
  exact (hs _ root).not_ge hu.1

theorem entries_cont (k : Rates (Fin 18)) : Continuous (entries k) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [entries] <;> fun_prop

theorem orientation_cont (k : Rates (Fin 18)) {x : State} (hx : IsPos x) :
    ContinuousAt (orientation k) x := by
  have c : Continuous (fun p : State × ℝ =>
      (border (row p.2) (colE k p.1) (entries k p.1)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    rintro (i | i) (j | j)
    · exact continuous_const
    · fin_cases j <;> norm_num [border,row] <;> fun_prop
    · fin_cases i <;> norm_num [border,colE,colV] <;> fun_prop
    · exact ((entries_cont k).matrix_elem i j).comp continuous_fst
  have hc : ContinuousAt (fun y : State => (y,y 1 / y 2)) x := (continuousAt_id.prodMk
    ((continuous_apply 1).continuousAt.div (continuous_apply 2).continuousAt (hx 2).ne'))
  have result := ContinuousAt.comp (x := x) (f := fun y : State => (y,y 1 / y 2)) (g := fun p : State × ℝ =>
    (border (row p.2) (colE k p.1) (entries k p.1)).det) c.continuousAt hc
  unfold orientation
  simpa only [Function.comp_def] using result

end Slope

end CatalysisHopfERK.ERK
