module

public import FormalChemResearch.CoupledCluster.CCD
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster
open PrimeSpectrum MvPolynomial

/-- On the affine cone the boundary has one more equation than on the hyperplane. -/
theorem cone_chart_dense {R ι : Type*} [CommRing R] [IsNoetherianRing R] [Fintype ι]
    (f : ι → R) (z : R)
    (codim : (Fintype.card ι : ℕ∞) <
      (Ideal.span (Set.range f) ⊔ Ideal.span {z}).height) :
    zeroLocus (Set.range f) = closure (zeroLocus (Set.range f) ∩ basicOpen z) := by
  refine Set.Subset.antisymm ?_ (closure_minimal Set.inter_subset_left (isClosed_zeroLocus _))
  intro p hp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span (Set.range f) ≤ p.asIdeal from Ideal.span_le.mpr hp)
  have bound : q.height ≤ Fintype.card ι := by
    refine (Ideal.height_le_encard_of_mem_minimalPrimes_span hq).trans ?_
    rw [← Set.image_univ]
    simpa using Set.encard_image_le (f := f) (s := Set.univ)
  have hz : z ∉ q := fun h => codim.not_ge
    ((Ideal.height_mono (sup_le hq.1.2 ((q.span_singleton_le_iff_mem).mpr h))).trans bound)
  let x : PrimeSpectrum R := ⟨q, hq.1.1⟩
  have hx : x ∈ zeroLocus (Set.range f) ∩ basicOpen z := ⟨Ideal.span_le.mp hq.1.2, hz⟩
  apply closure_mono (Set.singleton_subset_iff.mpr hx)
  rw [PrimeSpectrum.closure_singleton]
  exact hqp

namespace CCD
variable {d v : ℕ} {K : Type*} [Field K]

abbrev Cone (d v : ℕ) (K : Type*) [Field K] :=
  MvPolynomial (Option (Exc d v 2 ⊕ Exc d v 4)) K

def graphForm (i : Exc d v 4) : Cone d v K :=
  rename (fun j => some (Sum.inl j)) (quadric i) - X none * X (some (.inr i))

theorem projective_bridge (d v : ℕ) (K : Type*) [Field K]
    (codim : (Ideal.span (Set.range (graphForm (d := d) (v := v) (K := K))) ⊔
      Ideal.span {X none}).height = ↑(d.choose 4 * v.choose 4 : ℕ) + 1) :
    let V := zeroLocus (Set.range (graphForm (d := d) (v := v) (K := K)))
    V = closure (V ∩ basicOpen (X none : Cone d v K)) := by
  apply cone_chart_dense
  rw [codim, card_exc]
  exact_mod_cast Nat.lt_succ_self _

end CCD
end FormalChemResearch.CoupledCluster
