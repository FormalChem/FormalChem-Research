module

public import FormalChemResearch.ZZUnimodality.Matching
public import FormalChemResearch.ZZUnimodality.Geometry

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Polynomial Finset FormalChem.Structure.HosoyaIndex
open scoped Classical

theorem sextet_size {H S : System} (h : S ∈ sextets H) :
    (vertices S).card = S.card * 6 := by
  have hd := (mem_filter.mp h).2
  simp only [vertices, singleton_biUnion] at hd
  rw [vertices, card_biUnion hd]
  exact sum_const_nat (m := 6) fun a _ => by
    simpa only [vertices, singleton_biUnion] using six_vertices a

theorem residual_size {H S : System} (h : Catacondensed H) (hs : S ∈ sextets H) :
    Fintype.card ↥(vertices H \ vertices S) = 2*(2*H.card+1-3*S.card) := by
  have sub : vertices S ⊆ vertices H := by
    intro v hv
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨a,mem_powerset.mp (mem_filter.mp hs).1 ha,he⟩
  rw [Fintype.card_coe, card_sdiff_of_subset sub, (counts h).1, sextet_size hs]
  omega

/-- Each disjoint sextet selection leaves a graph of even order. The
largest possible matching size in that graph is forced by the number of
remaining carbons, whether or not that size is attained. -/
theorem zz_hosoya {H : System} (h : Catacondensed H) :
    zzPoly H = ∑ S ∈ sextets H,
      C ((matchingGeneratingPoly (residual H S)).coeff (2*H.card+1-3*S.card))*X^S.card := by
  apply Finset.sum_congr rfl
  intro S hs
  rw [(dimers_coeff H S (residual_size h hs)).1]

theorem degree_bound (H : System) : (zzPoly H).natDegree ≤ (vertices H).card / 6 := by
  apply natDegree_sum_le_of_forall_le
  intro S hs
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  have hv : vertices S ⊆ vertices H := by
    intro v hv
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨a,hsub ha,he⟩
  have hc := card_le_card hv
  rw [sextet_size hs] at hc
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

end FormalChemResearch.ZZ
