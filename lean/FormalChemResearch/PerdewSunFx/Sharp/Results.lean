module

public import FormalChemResearch.PerdewSunFx.Sharp.Lower

public section

namespace FormalChemResearch.PerdewSunFx.Sharp

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Filter Set
open scoped Topology

noncomputable section
set_option maxHeartbeats 900000

open scoped ComplexConjugate
open FormalChem.QuantumChemistry.CoordinateScaling (fockExchange hartree)

theorem C1_as_hartree : C1 =
    sSup ((fun f => hartree f / moment f) '' {f | UnitDensity f}) := by
  unfold C1 oneRatios
  congr 1
  exact Set.image_congr fun f (h : UnitDensity f) => by rw [pairing_eq_hartree _ h.energy]

theorem filled_iff (u : Pair) (hi : ∀ i, MemLp (u i) 2 volume) :
    Filled u ↔ ∀ i j, (∫ x, conj (u i x) * u j x) = if i = j then 1 else 0 := by
  constructor
  · intro h i j
    simpa only [Complex.star_def, mul_comm, Complex.ofReal_one, eq_comm] using h.gram j i
  · intro h
    refine ⟨fun _ => ⟨by norm_num,le_rfl⟩, ?_, ?_⟩
    · intro i j
      exact (hi i).integrable_mul (hi j).star
    · intro i j
      simpa only [Complex.star_def, mul_comm, Complex.ofReal_one, eq_comm] using h j i

theorem C2_as_pairs : C2 = sSup ((fun u => -fockExchange u / moment (density u)) ''
    {u : Pair | (∀ i, MemLp (u i) 2 volume) ∧
      (∀ i j, (∫ x, conj (u i x) * u j x) = if i = j then 1 else 0) ∧
      Integrable (fun x => density u x ^ (4/3 : ℝ))}) := by
  unfold C2 twoRatios
  congr 2
  ext u
  exact ⟨fun ⟨hp,hi,hm⟩ => ⟨hi,(filled_iff u hi).mp hp,hm⟩,
    fun ⟨hi,hg,hm⟩ => ⟨(filled_iff u hi).mpr hg,hi,hm⟩⟩

theorem complex_pair_le (u : Pair) (hi : ∀ i, MemLp (u i) 2 volume)
    (hg : ∀ i j, (∫ x, conj (u i x) * u j x) = if i = j then 1 else 0)
    (hm : Integrable (fun x => density u x ^ (4/3 : ℝ))) :
    -fockExchange u ≤ C1 * moment (density u) :=
  complex_pair_sharp ((filled_iff u hi).mpr hg) hm

theorem unpolarized (f : Space → ℝ) (hu : UnitDensity f) :
    2 * pairing f f ≤ C1 / 2^(1/3:ℝ) * moment (fun x => 2*f x) := by
  have h := one_sharp _ hu.1 hu.2.1 hu.2.2.1 hu.energy hu.2.2.2
  have e : moment (fun x => 2*f x) = 2^(4/3:ℝ) * moment f := by
    unfold moment
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => Real.mul_rpow (by norm_num) (hu.1 x))
  rw [e,show (4/3:ℝ) = 1/3+1 by norm_num,Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold moment
  field_simp

theorem doubly_occupied (ψ : Space → ℂ) (hψ : MemLp ψ 2 volume)
    (hm : (∫ x, ‖ψ x‖^2) = 1) (hi : Integrable fun x => (‖ψ x‖^2)^(4/3:ℝ)) :
    2 * pairing (fun x => ‖ψ x‖^2) (fun x => ‖ψ x‖^2) ≤
      C1 / 2^(1/3:ℝ) * moment (fun x => 2*‖ψ x‖^2) :=
  unpolarized _ ⟨fun _ => sq_nonneg _,(memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ,hm,hi⟩

theorem spin_exchange (ψ : Space → ℂ) (hψ : MemLp ψ 2 volume)
    (hm : (∫ x, ‖ψ x‖^2) = 1) (hi : Integrable fun x => (‖ψ x‖^2)^(4/3:ℝ)) :
    (∫ x, ∫ y, interaction x y * (2 * ‖ψ x * conj (ψ y)‖^2)) ≤
      C1 / 2^(1/3:ℝ) * moment (fun x => 2*‖ψ x‖^2) := by
  have hd := energy_finite (fun x => ‖ψ x‖^2) (fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ) hi
  refine le_trans (le_of_eq ?_) (doubly_occupied ψ hψ hm hi)
  unfold pairing
  rw [Measure.volume_eq_prod,integral_prod _ hd,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp [mul_pow]
  ring

end
end FormalChemResearch.PerdewSunFx.Sharp
