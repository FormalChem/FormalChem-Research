import Conjectures.ElectrocatalysisGlobalLimits.TafelNoGo
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# C2: Parallel-pathway selectivity slope and curvature bounds

This file formalises Candidate Theorem C2. It reuses the existing modules of
`Conjectures.ElectrocatalysisGlobalLimits.TafelNoGo`:

* `alphaTilde_envelope_unit_n` (Theorem 2A.2, unit electron counts),
* `parallel_log_sum_second_deriv_identity` (Theorem 2C.1),
* `parallel_two_cycle_positive_curvature_witness` (Theorem 2C.2).

For two parallel positive currents `J_A`, `J_B` with logarithmic derivatives
`a_A = d ln J_A / dη` and `a_B = d ln J_B / dη`, the logarithmic derivative of
the selectivity ratio is `a_A - a_B`. When both branches are unicyclic
mechanisms with `n_i = 1`, the branch apparent transfer coefficients
`α_app = α̃ + n_tot / (exp (n_tot f η) - 1)` are confined to the unit-electron
envelopes of `alphaTilde_envelope_unit_n`, which yields a global box bound on
the selectivity slope.

Finally, `parallel_paths_escape_unicyclic_nogo` records that the parallel
two-cycle witness has strictly positive total log curvature at `η₀ = log 64`,
whereas every single unicyclic mechanism is strictly log-concave there.
-/

namespace Conjectures.MechanismFalsification.Selectivity

open scoped BigOperators Fin.NatCast
open Conjectures.ElectrocatalysisGlobalLimits

noncomputable section

/-! ### Logarithmic slope of a selectivity ratio -/

/-- **C2, selectivity slope identity.** If `J_A` and `J_B` are strictly positive
currents with logarithmic derivatives `a_A` and `a_B` at `η`, then
`d/dη log (J_A / J_B) = a_A - a_B`. -/
theorem hasDerivAt_log_ratio_eq {J_A J_B : ℝ → ℝ} {aA aB η : ℝ}
    (hA : HasDerivAt J_A (J_A η * aA) η)
    (hB : HasDerivAt J_B (J_B η * aB) η)
    (hpA : 0 < J_A η) (hpB : 0 < J_B η) :
    HasDerivAt (fun t => Real.log (J_A t / J_B t)) (aA - aB) η := by
  have hlogA := hA.log hpA.ne'
  have hlogA' : HasDerivAt (fun t => Real.log (J_A t)) aA η := by
    convert hlogA using 1
    field_simp
  have hlogB := hB.log hpB.ne'
  have hlogB' : HasDerivAt (fun t => Real.log (J_B t)) aB η := by
    convert hlogB using 1
    field_simp
  have hsub := hlogA'.sub hlogB'
  refine hsub.congr_of_eventuallyEq ?_
  have hevA : ∀ᶠ t in nhds η, 0 < J_A t :=
    hA.continuousAt.eventually (Ioi_mem_nhds hpA)
  have hevB : ∀ᶠ t in nhds η, 0 < J_B t :=
    hB.continuousAt.eventually (Ioi_mem_nhds hpB)
  filter_upwards [hevA, hevB] with t htA htB
  exact Real.log_div htA.ne' htB.ne'

/-- **C2, selectivity slope as a derivative.** -/
theorem selectivity_slope_eq {J_A J_B : ℝ → ℝ} {aA aB η : ℝ}
    (hA : HasDerivAt J_A (J_A η * aA) η)
    (hB : HasDerivAt J_B (J_B η * aB) η)
    (hpA : 0 < J_A η) (hpB : 0 < J_B η) :
    deriv (fun t => Real.log (J_A t / J_B t)) η = aA - aB :=
  (hasDerivAt_log_ratio_eq hA hB hpA hpB).deriv

/-! ### Unit-electron envelope of the unicyclic apparent transfer coefficient -/

private theorem nTotal_eq_card_of_unit {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, p.n i = 1) : p.nTotal = (m : ℝ) := by
  unfold UnicyclicECatParams.nTotal
  simp [hn]

/-- Apparent transfer coefficient envelope for unit electron counts, obtained by
adding the Nernst term to `alphaTilde_envelope_unit_n`. -/
theorem alphaApp_envelope_unit_n {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {αMin αMax η : ℝ} (hη : 0 < η) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, αMin ≤ p.α i ∧ p.α i ≤ αMax) :
    αMin + (m : ℝ) / (Real.exp ((m : ℝ) * p.f * η) - 1) ≤ p.alphaApp η ∧
      p.alphaApp η ≤ ((m - 1 : ℕ) : ℝ) + αMax +
        (m : ℝ) / (Real.exp ((m : ℝ) * p.f * η) - 1) := by
  have henv := p.alphaTilde_envelope_unit_n η hn hα
  have hnt : p.nTotal = (m : ℝ) := nTotal_eq_card_of_unit p hn
  have htern : 0 ≤ p.nTotal / (Real.exp (p.nTotal * p.f * η) - 1) :=
    (p.nernstTerm_pos hη).le
  unfold UnicyclicECatParams.alphaApp
  rw [hnt]
  constructor
  · linarith [henv.1]
  · linarith [henv.2]

/-! ### Selectivity slope box bound for two parallel unicyclic branches -/

/-- **C2, selectivity slope box bound.** For two parallel unicyclic branches
with unit electron counts and transfer coefficients in `[αMin, αMax]`, the
selectivity slope `d/dη log (J_A / J_B)` equals
`f_A α_app,A - f_B α_app,B` and is confined to the box determined by the two
branch envelopes of `alphaApp_envelope_unit_n`. -/
theorem selectivity_slope_box_bound
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (pA : UnicyclicECatParams m₁) (pB : UnicyclicECatParams m₂)
    (hnA : ∀ i, pA.n i = 1) (hnB : ∀ i, pB.n i = 1)
    {αMinA αMaxA αMinB αMaxB : ℝ}
    (hαA : ∀ i, αMinA ≤ pA.α i ∧ pA.α i ≤ αMaxA)
    (hαB : ∀ i, αMinB ≤ pB.α i ∧ pB.α i ≤ αMaxB)
    {η : ℝ} (hη : 0 < η) :
    let νA : ℝ := (m₁ : ℝ) / (Real.exp ((m₁ : ℝ) * pA.f * η) - 1)
    let νB : ℝ := (m₂ : ℝ) / (Real.exp ((m₂ : ℝ) * pB.f * η) - 1)
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η
        = pA.f * pA.alphaApp η - pB.f * pB.alphaApp η ∧
    pA.f * (αMinA + νA) - pB.f * (((m₂ - 1 : ℕ) : ℝ) + αMaxB + νB) ≤
        deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ∧
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ≤
        pA.f * (((m₁ - 1 : ℕ) : ℝ) + αMaxA + νA) - pB.f * (αMinB + νB) := by
  intro νA νB
  have hA := pA.hasDerivAt_flux hη
  have hB := pB.hasDerivAt_flux hη
  have hpA : 0 < pA.flux η := pA.flux_pos_of_eta_pos hη
  have hpB : 0 < pB.flux η := pB.flux_pos_of_eta_pos hη
  have hslope : deriv (fun t => Real.log (pA.flux t / pB.flux t)) η
      = pA.f * pA.alphaApp η - pB.f * pB.alphaApp η :=
    selectivity_slope_eq hA hB hpA hpB
  have henvA := alphaApp_envelope_unit_n pA hη hnA hαA
  have henvB := alphaApp_envelope_unit_n pB hη hnB hαB
  refine ⟨hslope, ?_, ?_⟩
  · rw [hslope]
    have h1 : pA.f * (αMinA + νA) ≤ pA.f * pA.alphaApp η :=
      mul_le_mul_of_nonneg_left henvA.1 pA.f_pos.le
    have h2 : pB.f * pB.alphaApp η ≤
        pB.f * (((m₂ - 1 : ℕ) : ℝ) + αMaxB + νB) :=
      mul_le_mul_of_nonneg_left henvB.2 pB.f_pos.le
    linarith
  · rw [hslope]
    have h1 : pA.f * pA.alphaApp η ≤
        pA.f * (((m₁ - 1 : ℕ) : ℝ) + αMaxA + νA) :=
      mul_le_mul_of_nonneg_left henvA.2 pA.f_pos.le
    have h2 : pB.f * (αMinB + νB) ≤ pB.f * pB.alphaApp η :=
      mul_le_mul_of_nonneg_left henvB.1 pB.f_pos.le
    linarith

/-- Common-`f` form: when both branches share the same `f`, the selectivity slope
is `f (α_app,A - α_app,B)`. -/
theorem selectivity_slope_eq_common_f
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (pA : UnicyclicECatParams m₁) (pB : UnicyclicECatParams m₂)
    (hf : pA.f = pB.f) {η : ℝ} (hη : 0 < η) :
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η
      = pA.f * (pA.alphaApp η - pB.alphaApp η) := by
  have hA := pA.hasDerivAt_flux hη
  have hB := pB.hasDerivAt_flux hη
  have hpA : 0 < pA.flux η := pA.flux_pos_of_eta_pos hη
  have hpB : 0 < pB.flux η := pB.flux_pos_of_eta_pos hη
  rw [selectivity_slope_eq hA hB hpA hpB, hf]
  ring

/-! ### Parallel paths escape the unicyclic no-go -/

/-- **C2, parallel curvature decomposition.** Besides the branch contributions,
the log curvature of a parallel sum contains the nonnegative variance term
`p_A p_B (a_A - a_B)^2`; when both branch log curvatures are nonpositive the
total curvature is bounded above by this competition term. -/
theorem parallel_curvature_le_variance_term
    (J1 J2 : ℝ → ℝ) (f a1 a2 c1 c2 η : ℝ)
    (hdiff1 : ∀ᶠ t in nhds η, DifferentiableAt ℝ J1 t)
    (hdiff2 : ∀ᶠ t in nhds η, DifferentiableAt ℝ J2 t)
    (hJ1 : HasDerivAt J1 (J1 η * (f * a1)) η)
    (hJ2 : HasDerivAt J2 (J2 η * (f * a2)) η)
    (hlog1 : HasDerivAt (fun t => Real.log (J1 t)) (f * a1) η)
    (hlog2 : HasDerivAt (fun t => Real.log (J2 t)) (f * a2) η)
    (hu1 : HasDerivAt (fun t => deriv (fun s => Real.log (J1 s)) t) (f ^ 2 * c1) η)
    (hu2 : HasDerivAt (fun t => deriv (fun s => Real.log (J2 s)) t) (f ^ 2 * c2) η)
    (hp1 : 0 < J1 η) (hp2 : 0 < J2 η) (hc1 : c1 ≤ 0) (hc2 : c2 ≤ 0) :
    deriv (fun t => deriv (fun s => Real.log (J1 s + J2 s)) t) η ≤
      f ^ 2 * ((J1 η / (J1 η + J2 η)) * (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2) := by
  have hsum := UnicyclicECatParams.parallel_log_sum_second_deriv_identity J1 J2 f a1 a2 c1 c2 η
    hdiff1 hdiff2 hJ1 hJ2 hlog1 hlog2 hu1 hu2 hp1 hp2
  have hS : 0 < J1 η + J2 η := by linarith
  have hq1 : 0 ≤ J1 η / (J1 η + J2 η) := div_nonneg hp1.le hS.le
  have hq2 : 0 ≤ J2 η / (J1 η + J2 η) := div_nonneg hp2.le hS.le
  have hf2 : 0 ≤ f ^ 2 := sq_nonneg f
  have hterm1 : f ^ 2 * (J1 η / (J1 η + J2 η) * c1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hf2 (mul_nonpos_of_nonneg_of_nonpos hq1 hc1)
  have hterm2 : f ^ 2 * (J2 η / (J1 η + J2 η) * c2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hf2 (mul_nonpos_of_nonneg_of_nonpos hq2 hc2)
  have hV : 0 ≤ f ^ 2 * ((J1 η / (J1 η + J2 η)) *
      (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2) :=
    mul_nonneg hf2 (mul_nonneg (mul_nonneg hq1 hq2) (sq_nonneg _))
  rw [hsum.deriv]
  have hsplit : f ^ 2 * (J1 η / (J1 η + J2 η) * c1 + J2 η / (J1 η + J2 η) * c2 +
        (J1 η / (J1 η + J2 η)) * (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2)
      = f ^ 2 * (J1 η / (J1 η + J2 η) * c1) +
        f ^ 2 * (J2 η / (J1 η + J2 η) * c2) +
        f ^ 2 * ((J1 η / (J1 η + J2 η)) *
          (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2) := by ring
  rw [hsplit]
  linarith

/-- **C2, parallel paths escape the unicyclic no-go.** At `η₀ = log 64`, every
single unicyclic mechanism has strictly negative logarithmic curvature, while
the parallel sum of the two witness cycles has strictly positive logarithmic
curvature, equal to `1/16 - 64/63^2 > 0`. -/
theorem parallel_paths_escape_unicyclic_nogo :
    (∀ {m : ℕ} [NeZero m] (p : UnicyclicECatParams m),
      deriv (fun t => deriv (fun s => Real.log (p.flux s)) t) parallelWitnessEta < 0) ∧
    (deriv (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t) parallelWitnessEta
        = 1 / 16 - 64 / 63 ^ 2 ∧
      0 < deriv (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t)
        parallelWitnessEta) := by
  have hη : 0 < parallelWitnessEta := by
    unfold parallelWitnessEta
    exact Real.log_pos (by norm_num)
  obtain ⟨_, _, hEq, hPos⟩ := parallel_two_cycle_positive_curvature_witness
  exact ⟨fun p => p.log_flux_second_deriv_neg hη, hEq, hPos⟩

end

end Conjectures.MechanismFalsification.Selectivity
