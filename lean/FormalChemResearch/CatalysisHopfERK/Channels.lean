module

public import FormalChemResearch.CatalysisHopfERK.Network

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

theorem differentiable_field (k : Rates R) : Differentiable ℝ (N.massActionVF k) := by
  rw [show N.massActionVF k = fun x => ∑ r, (k r * monomial (N.complexVec (N.source r)) x) •
      N.rxnVec r from funext (N.massActionVF_eq_sum k)]
  unfold monomial
  fun_prop

def massActionJac (k : Rates R) (x : S → ℝ) : Matrix S S ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (N.massActionVF k) x).toLinearMap

theorem hasFDerivAt_massActionVF (k : Rates R) (x : S → ℝ) :
    HasFDerivAt (N.massActionVF k) (massActionJac N k x).toLin'.toContinuousLinearMap x := by
  rw [massActionJac, Matrix.toLin'_toMatrix']
  exact (differentiable_field N k x).hasFDerivAt

def omitChannel (r : R) : ReactionNetwork S C {i // i ≠ r} where
  complexVec := N.complexVec
  source i := N.source i.val
  target i := N.target i.val

variable {N} {f r o : R}

/-- Only reversal of the reaction vector is required, even with extra intermediates. -/
theorem removal_preserves_stoich (hf : f ≠ r) (rev : N.rxnVec r = -N.rxnVec f) :
    (omitChannel N r).stoichSubspace = N.stoichSubspace := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i = r
    · rw [h,rev]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩)
    exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

/-- At stationarity a third active channel lies in the span of all the others.
Omitting it and the reverse leaves at least the stoichiometric rank many channels. -/
theorem four_channels_needed (hf : f ≠ r) (ho : o ≠ r) (hfo : f ≠ o)
    (rev : N.rxnVec r = -N.rxnVec f) {k : Rates R} {x : S → ℝ}
    (hk : PosRates k) (he : N.IsPosEquilibrium k x)
    (hd : 2 ≤ Module.finrank ℝ N.stoichSubspace) : 4 ≤ Fintype.card R := by
  let T := (Finset.univ.erase r).erase o
  let v : T → S → ℝ := fun i => N.rxnVec i.val
  let W := Submodule.span ℝ (Set.range v)
  have mem (i : R) (hi : i ≠ o) : N.rxnVec i ∈ W := by
    by_cases h : i = r
    · rw [h,rev]
      exact W.neg_mem (Submodule.subset_span ⟨⟨f,by simp [T,hf,hfo]⟩,rfl⟩)
    exact Submodule.subset_span ⟨⟨i,by simp [T,h,hi]⟩,rfl⟩
  let w := fun i => k i * monomial (N.complexVec (N.source i)) x
  have eq : ∑ i, w i • N.rxnVec i = 0 := (N.massActionVF_eq_sum k x).symm.trans he.2
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o)] at eq
  have hm : N.rxnVec o ∈ W := by
    have hp : 0 < w o := mul_pos (hk o) (Finset.prod_pos fun i _ => pow_pos (he.1 i) _)
    apply (W.smul_mem_iff hp.ne').mp
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)]
    exact W.neg_mem (Submodule.sum_mem W fun i hi =>
      W.smul_mem _ (mem i (Finset.mem_erase.mp hi).1))
  have le : N.stoichSubspace ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact if h : i = o then h.symm ▸ hm else mem i h
  have bound := hd.trans ((Submodule.finrank_mono le).trans (finrank_range_le_card v))
  rw [Fintype.card_coe] at bound
  simp [T, Finset.card_erase_of_mem, ho] at bound
  omega

end CatalysisHopfERK.FeliuKaihnsa
