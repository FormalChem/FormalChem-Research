module

public import FormalChemResearch.PerdewSunFx.Sharp.Spin

public section
namespace FormalChemResearch.PerdewSunFx.Sharp

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling (fockExchange)
open MeasureTheory Real
noncomputable section

@[expose] def UnitDensity (f : Space → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1 ∧ Integrable (fun x => f x ^ (4/3 : ℝ))

@[expose] def oneRatios : Set ℝ :=
  (fun f => pairing f f / moment f) '' {f | UnitDensity f}

@[expose] def twoRatios : Set ℝ :=
  (fun u => -fockExchange u / moment (density u)) ''
    {u : Pair | Filled u ∧ (∀ i, MemLp (u i) 2 volume) ∧
      Integrable (fun x => density u x ^ (4/3 : ℝ))}

@[expose] def C1 := sSup oneRatios
@[expose] def C2 := sSup twoRatios

theorem UnitDensity.pos {f} (h : UnitDensity f) : 0 < moment f :=
  moment_pos f h.1 (by rw [h.2.2.1]; norm_num) h.2.2.2

theorem UnitDensity.energy {f} (h : UnitDensity f) : FiniteEnergy f :=
  energy_finite f h.1 h.2.1 h.2.2.2

theorem one_bounded : BddAbove oneRatios := by
  refine ⟨4*π^2+1, ?_⟩
  rintro _ ⟨f,h,rfl⟩
  change UnitDensity f at h
  apply (div_le_iff₀ h.pos).mpr
  simpa only [h.2.2.1] using (cost_bound _ h.1 h.2.1 h.2.2.2).2

theorem C1_nonneg : 0 ≤ C1 := by
  rcases oneRatios.eq_empty_or_nonempty with h|⟨_,f,h,rfl⟩
  · simp [C1,h]
  change UnitDensity f at h
  exact (div_nonneg (signedCoulomb _ h.2.1.aestronglyMeasurable h.energy)
    h.pos.le).trans (le_csSup one_bounded ⟨f,h,rfl⟩)

theorem one_sharp : UnitBound C1 := by
  intro f hn hi hm _ he
  have hf : UnitDensity f := ⟨hn,hi,hm,he⟩
  exact (div_le_iff₀ hf.pos).mp (le_csSup one_bounded ⟨f,hf,rfl⟩)

theorem complex_pair_sharp {u : Pair} (h : Filled u)
    (hm : Integrable fun x => density u x ^ (4/3 : ℝ)) :
    -fockExchange u ≤ C1 * moment (density u) :=
  pair_bound h hm one_sharp C1_nonneg

theorem two_upper : C1 ∈ upperBounds twoRatios := by
  rintro _ ⟨u,⟨h,_,hm⟩,rfl⟩
  have hp : 0 < moment (density u) :=
    moment_pos _ (density_nonneg u) (by rw [pair_mass h]; norm_num) hm
  exact (div_le_iff₀ hp).mpr (complex_pair_sharp h hm)

theorem two_bounded : BddAbove twoRatios := ⟨C1,two_upper⟩

theorem C2_le_C1 : C2 ≤ C1 := by
  rcases twoRatios.eq_empty_or_nonempty with h|h
  · simpa [C2,h] using C1_nonneg
  exact csSup_le h two_upper

end
end FormalChemResearch.PerdewSunFx.Sharp
