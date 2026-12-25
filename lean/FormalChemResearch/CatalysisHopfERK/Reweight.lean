module

public import FormalChemResearch.CatalysisHopfERK.PlanarSpectrum

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

variable {C R : Type*} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]
  {N : ReactionNetwork (Fin 2) C R} {f r o : R} {a b : ℕ}

def strip (g : R → ℝ) (f r i : R) :=
  g i - (if i = f then g r else 0) - (if i = r then g r else 0)

theorem strip_sum (g : R → ℝ) (f r : R) (d : R → ℝ) :
    ∑ i, strip g f r i * d i = ∑ i, g i*d i - g r*d f - g r*d r := by
  simp [strip,sub_mul,ite_mul,Finset.sum_sub_distrib]

theorem Motif.reverse_vector (h : Motif N f r o a b) : N.rxnVec r = -N.rxnVec f := by
  funext i
  simp [ReactionNetwork.rxnVec,h.forward,h.intermediate,h.reverse,h.back]

theorem Motif.reweight (h : Motif N f r o a b) {k : Rates R} {x y : V2}
    (hk : PosRates k) (he : N.IsPosEquilibrium k x) (hy : IsPos y) :
    ∃ k' : Rates {i // i ≠ r}, PosRates k' ∧ (omitChannel N r).IsPosEquilibrium k' y ∧
      extendFlow r (flow (omitChannel N r) k' y) = strip (flow N k x) f r := by
  let g := flow N k x
  have hg : ∀ i, 0 < g i := flow_pos N hk he.1
  have eq (j : Fin 2) : ∑ i, g i*N.rxnVec i j = 0 :=
    (N.massActionVF_apply k x j).symm.trans (congrFun he.2 j)
  have bal := (h.components g).1.symm.trans (eq 1)
  let M := omitChannel N r
  let rate := fun i : {i // i ≠ r} =>
    strip g f r i.val / Chemlib.Kinetics.monomial (M.complexVec (M.source i)) y
  have pos (i : {i // i ≠ r}) :
      0 < Chemlib.Kinetics.monomial (M.complexVec (M.source i)) y :=
    Finset.prod_pos fun j _ => pow_pos (hy j) _
  have zero : strip g f r r = 0 := by simp [strip,h.fr.symm]
  have flux (i : {i // i ≠ r}) : flow M rate y i = strip g f r i.val :=
    div_mul_cancel₀ _ (pos i).ne'
  refine ⟨rate,?_,⟨hy,?_⟩,?_⟩
  · intro i
    apply div_pos _ (pos i)
    simp only [strip,ite_eq_right i.property,sub_zero]
    split
    · rename_i e; rw [e]; linarith [hg o]
    · simpa using hg i.val
  · funext j
    rw [ReactionNetwork.massActionVF_apply]
    change ∑ i, flow M rate y i*N.rxnVec i.val j = 0
    simp_rw [flux]
    rw [sum_deleted r (fun i => strip g f r i*N.rxnVec i j) (by simp [zero]),
      strip_sum g f r (fun i => N.rxnVec i j), eq, h.reverse_vector,Pi.neg_apply]
    ring
  · funext i
    unfold extendFlow
    split
    · exact flux _
    · rename_i e
      exact (not_ne_iff.mp e) ▸ zero.symm

theorem strip_elasticity (h : Motif N f r o a b) (g : R → ℝ) :
    elasticity N (strip g f r) 0 0 = elasticity N g 0 0 + a^2*g r := by
  unfold elasticity
  simp_rw [mul_assoc]
  rw [strip_sum g f r (fun i => (N.complexVec (N.source i) 0 : ℝ) * N.rxnVec i 0)]
  simp [ReactionNetwork.rxnVec,h.forward,h.intermediate,h.reverse,h.back]
  ring

end CatalysisHopfERK.FeliuKaihnsa
