module

public import FormalChemResearch.CoupledCluster.Exterior.Orbit
public import FormalChemResearch.CoupledCluster.Exterior.Invariants

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Quotient
open Cartan Chart Certificates Cone Reduction Orbit Invariants
noncomputable section

structure Z412TwoGITPremises where
  chevalley_image_subset : ∀ k : Fin 29,
    polyMap z412CasimirPoly '' z412RankLocus ℂ k ⊆
    polyMap z412CasimirPoly '' z412CartanSlice k
  nullcone_classification : ∀ x : Z412Alpha,
    (∀ i : Fin 7, aeval x (z412CasimirPoly i) = 0) →
    x = 0 ∨ ∃ i : Fin 94, x ∈ sl8Orbit i

def Z412TwoGITPremises.toMinimalGIT (G : Z412TwoGITPremises) : Z412MinimalGITPremises where
  p := z412CasimirSub
  chevalley_image k := Set.Subset.antisymm (G.chevalley_image_subset k) (chevalley_image_superset k)
  nullcone_classification := G.nullcone_classification
  orbit_dimension := sl8Orbit_krullDim

theorem z412_complete_intersection_of_two_git (G : Z412TwoGITPremises) :
    (∀ k : Fin 29, krullDim (z412RankLocus ℂ k) ≤ 3 * k.val) ∧
    incidenceDim ≤ 83 ∧ zeroDim z412ZeroLocus = 98 :=
  z412_complete_intersection_of_minimal_git G.toMinimalGIT

theorem z412_ccdeg_of_two_git (G : Z412TwoGITPremises) :
    zeroDim z412ZeroLocus = 98 ∧
    (∑ k ∈ Finset.range 169, Segre.delta (Segre.sigma 70) k) = 118059162071741130342399 :=
  ⟨(z412_complete_intersection_of_two_git G).2.2, Segre.z412_sum⟩

private theorem independent_of_trdeg_eq {K : Type} [Field K] [Algebra ℂ K] {n : ℕ}
    (f : Fin n → K) (hc : Algebra.trdeg ℂ K = Fintype.card (Fin n))
    (ht : (Fintype.card (Fin n) : Cardinal) = Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range f))) :
    AlgebraicIndependent ℂ f := by
  let A := Algebra.adjoin ℂ (Set.range f)
  have : FaithfulSMul ℂ A := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (algebraMap ℂ A).injective
  have ha : Algebra.IsAlgebraic A K := by
    apply trdeg_eq_zero_iff.mp
    have h := trdeg_add_eq ℂ A (A := K)
    rw [← ht, hc, Cardinal.add_eq_left_iff] at h
    exact h.resolve_left fun he => Cardinal.natCast_lt_aleph0.not_ge (le_max_left _ _ |>.trans he)
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ f
    (by rw [Cardinal.mk_fintype, hc])).1

private theorem independent_of_full_rank {n : ℕ} (p : Fin n → Ordered.Poly n) (x : Point n)
    (hr : (Matrix.of fun i j => aeval x (pderiv j (p i))).rank = n) :
    AlgebraicIndependent ℂ p := by
  let J := Matrix.of fun i j => pderiv j (p i)
  let ev : Ordered.Poly n →ₐ[ℂ] ℂ := aeval x
  have hdet : J.det ≠ 0 := by
    have hu : IsUnit (J.map ev) := by
      rw [← linearIndependent_row_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
        Set.finrank, ← rank_eq_finrank_span_row, Fintype.card_fin]
      exact hr.symm
    intro h
    apply ((isUnit_iff_isUnit_det _).mp hu).ne_zero
    exact (ev.map_det J).symm.trans (by rw [h, map_zero])
  let K := FractionRing (Ordered.Poly n)
  let e := Algebra.algHom ℂ (Ordered.Poly n) K
  obtain ⟨D, hd⟩ := exists_coordinate_derivations (F := ℂ) (K := K) (σ := Fin n)
  have hz (i j) : D i (e (X j)) = if i = j then 1 else 0 := hd i j
  have hj : jacobian D (e ∘ p) = J.map e := by
    ext i j
    change D j (e (p i)) = e (pderiv j (p i))
    simpa [← aeval_unique e, hz] using multivariate_chain_rule (D j) (e ∘ X) (p i)
  have hrank : (jacobian D (e ∘ p)).rank = Fintype.card (Fin n) := by
    rw [hj]
    apply rank_of_det_ne_zero
    exact (e.map_det J).symm.trans_ne
      ((map_ne_zero_iff e (IsFractionRing.injective (Ordered.Poly n) K)).mpr hdet)
  have hc : Algebra.trdeg ℂ K = Fintype.card (Fin n) := by
    have : Algebra.IsAlgebraic (Ordered.Poly n) K := IsLocalization.isAlgebraic K (nonZeroDivisors _)
    rw [← trdeg_add_eq ℂ (Ordered.Poly n), trdeg_eq_zero (A := K), add_zero]
    simp [Ordered.Poly]
  have ht := jacobian_rank_eq_trdeg D (e ∘ X) hz hc (e ∘ p)
  rw [hrank] at ht
  exact AlgebraicIndependent.of_comp e (independent_of_trdeg_eq _ hc ht)

theorem z412CasimirPoly_cartan_algebraicIndependent :
    AlgebraicIndependent ℂ (fun i : Fin 7 =>
      aeval (cartanEmbed (X : Fin 7 → Ordered.Poly 7)) (z412CasimirPoly i)) :=
  independent_of_full_rank _ cartanWitness z412CasimirPoly_cartan_jacobian_rank

theorem z412CasimirPoly_algebraicIndependent : AlgebraicIndependent ℂ z412CasimirPoly :=
  AlgebraicIndependent.of_comp (aeval (cartanEmbed (X : Fin 7 → Ordered.Poly 7)))
    z412CasimirPoly_cartan_algebraicIndependent


end
end FormalChemResearch.CoupledCluster.Exterior.Quotient
