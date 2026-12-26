module

public import FormalChemResearch.CoupledCluster.Small
public import FormalChemResearch.CoupledCluster.Boundary.Components
public import FormalChemResearch.CoupledCluster.Incidence.FiveTen
public import FormalChemResearch.CoupledCluster.SixVirtual
public import FormalChemResearch.CoupledCluster.Exterior.Chevalley
public import FormalChemResearch.CoupledCluster.Exterior.Filter

public section
namespace FormalChemResearch.CoupledCluster
open Ordered Exterior Exterior.Chart Exterior.Cartan Exterior.Reduction
open CCSD (krullDim)

theorem z412_complete_intersection_unconditional :
    (∀ k : Fin 29, krullDim (z412RankLocus ℂ k) ≤ 3 * k.val) ∧
    incidenceDim ≤ 83 ∧ krullDim (ccdZeroLocus 4 8) = 98 := by
  rw [z412_dimension_transport]
  apply Exterior.Quotient.z412_complete_intersection_of_two_git
  refine ⟨Reflection.z412_chevalley_image_subset, ?_⟩
  intro x h
  obtain ⟨hw,hc⟩ := Reflection.z412_nullcone_matrix_nilpotent x h
  exact Nullcone.z412_nullcone_classification_of_nilpotent x hw hc

theorem z411_dimension_and_segre_sum :
    krullDim (ccdZeroLocus 4 7) = 91 ∧
    (∑ k ∈ Finset.range 127, Segre.delta (Segre.sigma 35) k) = 93*2^35-1 ∧
    (93 : ℤ)*2^35-1 = 3195455668223 :=
  Ordered.Projection.z411_of_z412 z412_complete_intersection_unconditional.2.2.le

theorem ccd_complete_intersection_iff_in_six (d v : ℕ) (hd : 4 ≤ d) (hv : d ≤ v) :
    krullDim (ccdZeroLocus d v) = ccdVars d v - ccdQuads d v ↔ CCD.six d (d+v) := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => (ccd_strict_excess_outside_six hd hv hn).ne h.symm
  · intro h
    unfold CCD.six at h
    rcases h with ⟨rfl,h₁,h₂⟩ | ⟨rfl,hv'⟩
    · have hle : v ≤ 8 := by omega
      interval_cases v
      · exact z48_complete_intersection_krullDim
      · exact z49_complete_intersection_krullDim
      · exact SixVirtual.z410_complete_intersection_krullDim
      · exact z411_dimension_and_segre_sum.1
      · exact z412_complete_intersection_unconditional.2.2
    · obtain rfl : v = 5 := by omega
      exact Incidence.z510_complete_intersection_krullDim


namespace Projective

/-- Applying the formal Segre number to a graph count still requires
regularity, the intersection formula and identification with that count. -/
theorem six_count (d v : ℕ) (hd : 4 ≤ d) (hv : d ≤ v) (h : CCD.six d (d+v))
    (hr : RegularityBridge (family d v)) {g n : ℤ}
    (hf : FultonBridge (liftQuadrics (family d v)) g)
    (he : ProjectivelySaturated (family d v) → n = g) :
    ProjectivelySaturated (family d v) ∧
    n = ((ccdVars d v : ℤ) - ccdQuads d v + 2) * 2 ^ ccdQuads d v - 1 := by
  have hc := (ccd_complete_intersection_iff_in_six d v hd hv).mpr h
  rw [← family_locus] at hc
  have hs : ccdQuads d v < ccdVars d v := by
    unfold CCD.six at h
    rcases h with ⟨rfl,h₁,h₂⟩ | ⟨rfl,hv'⟩
    · have hle : v ≤ 8 := by omega
      interval_cases v <;> decide
    · obtain rfl : v = 5 := by omega
      decide
  exact count_of_graph _ hs family_quadratic hc hr hf n he

end Projective
end FormalChemResearch.CoupledCluster
