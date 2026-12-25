module

public import Mathlib
public import FormalChemResearch.UniversalIonization.Radii.FormDomain.Add

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/FieldAnalysis/PotentialAddRsmul.lean (Apache-2.0). Imports narrowed. -/



namespace OAI

section
section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical NNReal ComplexConjugate
namespace Coulomb
open ContinuousLinearMap
open scoped Convolution

lemma potential_add_rsmul {n : ℕ} (ψ φ : H1Vector n) (t : ℝ)
    (s : Spins n) (V : Configuration n → ℝ)
    (hψ : Integrable (fun x => V x * ‖ψ.value s x‖^2))
    (hφ : Integrable (fun x => V x * ‖φ.value s x‖^2))
    (hadd : Integrable (fun x => V x * ‖(ψ.add φ).value s x‖^2)) :
    (∫ x, V x * ‖(ψ.add (φ.rsmul t)).value s x‖^2) =
      (1-t)*(∫ x, V x * ‖ψ.value s x‖^2) +
      (t^2-t)*(∫ x, V x * ‖φ.value s x‖^2) +
      t*(∫ x, V x * ‖(ψ.add φ).value s x‖^2) := by
  have heq : ∀ x, V x * ‖(ψ.add (φ.rsmul t)).value s x‖^2 =
      (1-t)*(V x*‖ψ.value s x‖^2) + (t^2-t)*(V x*‖φ.value s x‖^2) +
      t*(V x*‖(ψ.add φ).value s x‖^2) := by
    intro x
    change V x * ‖ψ.value s x + (t : ℂ)*φ.value s x‖^2 = _
    rw [norm_add_rsmul_sq]
    change _ = (1-t)*(V x*‖ψ.value s x‖^2) + (t^2-t)*(V x*‖φ.value s x‖^2) +
      t*(V x*‖ψ.value s x + φ.value s x‖^2)
    ring
  simp_rw [heq]
  have hsum : Integrable (fun x => (1-t)*(V x*‖ψ.value s x‖^2) +
      (t^2-t)*(V x*‖φ.value s x‖^2)) := (hψ.const_mul _).add (hφ.const_mul _)
  rw [integral_add hsum (hadd.const_mul t),
    integral_add (hψ.const_mul (1-t)) (hφ.const_mul (t^2-t))]
  simp only [integral_const_mul]

lemma nuclearEnergy_add_rsmul {M n : ℕ} (S : Nuclei M) (ψ φ : H1Vector n) (t : ℝ) :
    nuclearEnergy S (ψ.add (φ.rsmul t)) =
      (1-t)*nuclearEnergy S ψ + (t^2-t)*nuclearEnergy S φ +
      t*nuclearEnergy S (ψ.add φ) := by
  unfold nuclearEnergy
  simp_rw [potential_add_rsmul ψ φ t _ _ (ψ.nuclear_integrable S _)
    (φ.nuclear_integrable S _) ((ψ.add φ).nuclear_integrable S _)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

lemma pairEnergy_add_rsmul {n : ℕ} (ψ φ : H1Vector n) (t : ℝ) :
    pairEnergy (ψ.add (φ.rsmul t)) =
      (1-t)*pairEnergy ψ + (t^2-t)*pairEnergy φ + t*pairEnergy (ψ.add φ) := by
  unfold pairEnergy
  simp_rw [potential_add_rsmul ψ φ t _ _ (ψ.pair_integrable _)
    (φ.pair_integrable _) ((ψ.add φ).pair_integrable _)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

lemma form_add_rsmul {M n : ℕ} (S : Nuclei M) (ψ φ : H1Vector n) (t : ℝ) :
    form S (ψ.add (φ.rsmul t)) =
      (1-t)*form S ψ + (t^2-t)*form S φ + t*form S (ψ.add φ) := by
  rw [form, kinetic_add_rsmul, nuclearEnergy_add_rsmul, pairEnergy_add_rsmul]
  unfold form
  ring

open scoped Topology

lemma linear_term_zero_of_eventually_quadratic_nonneg (A B : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ A*t+B*t^2) : A = 0 := by
  have hc : ContinuousAt (fun t : ℝ => A+B*t) 0 := by fun_prop
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ A+B*t := by
    filter_upwards [h.filter_mono inf_le_left, self_mem_nhdsWithin] with t ht hpos
    have hpos' : 0 < t := hpos
    have heq : A*t+B*t^2 = (A+B*t)*t := by ring
    rw [heq] at ht
    exact nonneg_of_mul_nonneg_left ht hpos'
  have hm : ∀ᶠ t : ℝ in 𝓝[<] 0, A+B*t ≤ 0 := by
    filter_upwards [h.filter_mono inf_le_left, self_mem_nhdsWithin] with t ht hneg
    have hneg' : t < 0 := hneg
    have heq : A*t+B*t^2 = (- (A+B*t))*(-t) := by ring
    rw [heq] at ht
    have hu := nonneg_of_mul_nonneg_left ht (neg_pos.mpr hneg')
    linarith
  have htp : Filter.Tendsto (fun t : ℝ => A+B*t) (𝓝[>] (0 : ℝ)) (𝓝 (A+B*0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have htm : Filter.Tendsto (fun t : ℝ => A+B*t) (𝓝[<] (0 : ℝ)) (𝓝 (A+B*0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hge := ge_of_tendsto htp hp
  have hle := le_of_tendsto htm hm
  simp only [mul_zero, add_zero] at hge hle
  exact le_antisymm hle hge

end Coulomb

end
end

end OAI
