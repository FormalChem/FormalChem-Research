module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part II: continuous-time slow-pulse selectivity no-go. Extends the finite-phase
Faradaic-efficiency bound (II.C1) and the slow-modulation averaging limit to
continuous periodic orbits and to families of continuous orbits with diverging
periods.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part2Selectivity
public import FormalChemResearch.ElectrocatalysisLimits.Part2SlowModulation

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open MeasureTheory Filter Topology Set
open scoped BigOperators

noncomputable section

/-! ## §1. Continuous-time weighted-average bound -/

/-- **Continuous-time II.C1 (integral weighted-average bound).** If the
instantaneous total electron flux `D` is nonnegative on `[0,T]` with positive
integral, and the instantaneous product-electron flux `P` satisfies
`P t ≤ M * D t` on `[0,T]`, then the cycle-averaged Faradaic efficiency
`(∫ P)/(∫ D)` is at most `M`. -/
theorem intervalIntegral_weighted_le {T M : ℝ} {P D : ℝ → ℝ} (hT : 0 < T)
    (hP : IntervalIntegrable P volume 0 T) (hD : IntervalIntegrable D volume 0 T)
    (hden : 0 < ∫ t in (0 : ℝ)..T, D t)
    (hle : ∀ t ∈ Icc (0 : ℝ) T, P t ≤ M * D t) :
    (∫ t in (0 : ℝ)..T, P t) / (∫ t in (0 : ℝ)..T, D t) ≤ M := by
  rw [div_le_iff₀ hden]
  have hmono : ∫ t in (0 : ℝ)..T, P t ≤ ∫ t in (0 : ℝ)..T, M * D t :=
    intervalIntegral.integral_mono_on hT.le hP (hD.const_mul M) hle
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono

/-- **Continuous-time II.C1 for the five-species CO2RR/HER network.** For a
periodic overpotential waveform whose instantaneous total electron flux is
nonnegative with positive integral and whose instantaneous Faradaic efficiency
is bounded by `M` on the period, the slow-pulse Faradaic efficiency
`(∫ D FE)/(∫ D)` is at most `M`. -/
theorem continuous_pulse_co2rr_fe_nogo (p : CO2RRBVParams) {T M : ℝ} (hT : 0 < T)
    {η : ℝ → ℝ}
    (hP : IntervalIntegrable (fun t => totalElectronFlux (p.ratesAt (η t)) *
      co2FaradaicEfficiency (p.ratesAt (η t))) volume 0 T)
    (hD : IntervalIntegrable (fun t => totalElectronFlux (p.ratesAt (η t))) volume 0 T)
    (hD0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ totalElectronFlux (p.ratesAt (η t)))
    (hden : 0 < ∫ t in (0 : ℝ)..T, totalElectronFlux (p.ratesAt (η t)))
    (hM : ∀ t ∈ Icc (0 : ℝ) T, co2FaradaicEfficiency (p.ratesAt (η t)) ≤ M) :
    (∫ t in (0 : ℝ)..T, totalElectronFlux (p.ratesAt (η t)) *
        co2FaradaicEfficiency (p.ratesAt (η t))) /
      (∫ t in (0 : ℝ)..T, totalElectronFlux (p.ratesAt (η t))) ≤ M := by
  refine intervalIntegral_weighted_le hT hP hD hden ?_
  intro t ht
  calc totalElectronFlux (p.ratesAt (η t)) * co2FaradaicEfficiency (p.ratesAt (η t))
      ≤ totalElectronFlux (p.ratesAt (η t)) * M :=
        mul_le_mul_of_nonneg_left (hM t ht) (hD0 t ht)
    _ = M * totalElectronFlux (p.ratesAt (η t)) := by ring

/-! ## §2. Continuous periodic orbits and cycle-averaged Faradaic efficiency -/

/-- Instantaneous electron-weighted edge flux `∑ i, c i * J_i(t)` along a
continuous periodic orbit. -/
def orbitFlux {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}
    (O : ContinuousPeriodicOrbit Kp Km) (c : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i, c i * edgeFlux (O.kp t) (O.km t) (O.θ t) i

theorem orbitFlux_integrable {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}
    (O : ContinuousPeriodicOrbit Kp Km) (c : Fin m → ℝ) :
    IntervalIntegrable (orbitFlux O c) volume 0 O.T := by
  unfold orbitFlux
  convert IntervalIntegrable.sum Finset.univ
    (fun i _ => (O.flux_integrable i).const_mul (c i)) using 1
  funext t
  simp

/-- Cycle average `T⁻¹ ∫₀ᵀ f` of a function along a continuous periodic orbit. -/
def orbitCycleAverage {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}
    (O : ContinuousPeriodicOrbit Kp Km) (f : ℝ → ℝ) : ℝ :=
  O.T⁻¹ * ∫ t in (0 : ℝ)..O.T, f t

/-- Cycle-averaged Faradaic efficiency: the cycle-averaged product-electron
flux divided by the cycle-averaged total-electron flux. -/
def orbitFE {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}
    (O : ContinuousPeriodicOrbit Kp Km) (a c : Fin m → ℝ) : ℝ :=
  orbitCycleAverage O (orbitFlux O a) / orbitCycleAverage O (orbitFlux O c)

/-- **Continuous-orbit II.C1.** If the cycle-averaged total electron flux is
positive and the instantaneous product-electron flux is bounded by `M` times
the total-electron flux everywhere on the period, then the cycle-averaged
Faradaic efficiency is at most `M`. -/
theorem continuousPeriodicOrbit_fe_nogo {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}
    (O : ContinuousPeriodicOrbit Kp Km) (a c : Fin m → ℝ) {M : ℝ}
    (hden : 0 < ∫ t in (0 : ℝ)..O.T, orbitFlux O c t)
    (hle : ∀ t ∈ Icc (0 : ℝ) O.T, orbitFlux O a t ≤ M * orbitFlux O c t) :
    orbitFE O a c ≤ M := by
  unfold orbitFE orbitCycleAverage
  rw [mul_div_mul_left _ _ (inv_ne_zero O.T_pos.ne')]
  exact intervalIntegral_weighted_le O.T_pos (orbitFlux_integrable O a)
    (orbitFlux_integrable O c) hden hle

/-! ## §3. Slow-modulation families of continuous periodic orbits -/

namespace BindingEnergyWaveform.Family

variable {m : ℕ} [NeZero m] {W : BindingEnergyWaveform m} {ι : Type*}
  (F : W.Family ι)

/-- Normalized-time electron-weighted flux along the family. -/
def familyFlux (a : Fin m → ℝ) (A : ι) (s : ℝ) : ℝ :=
  ∑ i, a i * F.current i A s

/-- Frozen steady-state electron-weighted flux at binding energies `G`. -/
def staticFlux (W : BindingEnergyWaveform m) (a : Fin m → ℝ) (G : Fin m → ℝ) : ℝ :=
  ∑ i, a i * edgeFlux (W.fwd G) (W.rev G) (unicyclicSteady (W.fwd G) (W.rev G)) i

theorem staticFlux_eq (a : Fin m → ℝ) (G : Fin m → ℝ) :
    staticFlux W a G = (∑ i, a i) * W.staticFlux G := by
  unfold staticFlux BindingEnergyWaveform.staticFlux
  have hp : ∀ j, 0 < W.fwd G j := fun j => bepFwd_pos (W.ν_pos j)
  have hm : ∀ j, 0 < W.rev G j := fun j => bepRev_pos (W.ν_pos j)
  have hss := (unicyclic_steady_exists_unique hp hm).2.2.1
  have hsum : ∑ i, a i * edgeFlux (W.fwd G) (W.rev G) (unicyclicSteady (W.fwd G) (W.rev G)) i
      = ∑ i, a i * unicyclicNetFlux (W.fwd G) (W.rev G) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [edgeFlux]
    rw [hss i]
  rw [hsum, Finset.sum_mul]

theorem familyFlux_integrable (a : Fin m → ℝ) (A : ι) :
    IntervalIntegrable (familyFlux F a A) volume 0 1 := by
  have h := IntervalIntegrable.sum (μ := volume) (a := (0 : ℝ)) (b := 1) Finset.univ
    (f := fun i => fun s => a i * F.current i A s)
    (fun i _ => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (F.current_integrable i A).const_mul (a i))
  have hfun : (∑ i, fun s => a i * F.current i A s) = familyFlux F a A := by
    funext s
    simp [familyFlux, Finset.sum_apply]
  rwa [hfun] at h

/-- Rescaling of the cycle average: `orbitCycleAverage` along the orbit equals
the normalized-time integral of `familyFlux`. -/
theorem familyFlux_rescale (a : Fin m → ℝ) (A : ι) :
    orbitCycleAverage (F.orbit A) (orbitFlux (F.orbit A) a) =
      ∫ s in (0 : ℝ)..1, familyFlux F a A s := by
  let O := F.orbit A
  have h1 : orbitCycleAverage O (orbitFlux O a) = ∑ i, a i * O.avgFlux i := by
    unfold orbitCycleAverage orbitFlux ContinuousPeriodicOrbit.avgFlux
    rw [intervalIntegral.integral_finsetSum
      (fun i _ => (O.flux_integrable i).const_mul (a i))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  have h2 : ∑ i, a i * O.avgFlux i = ∑ i, a i * ∫ s in (0 : ℝ)..1, F.current i A s := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.rescale i A, intervalIntegral.integral_of_le zero_le_one]
  rw [h1, h2]
  simp only [familyFlux]
  rw [intervalIntegral.integral_finsetSum
    (fun i _ => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (F.current_integrable i A).const_mul (a i))]
  simp only [intervalIntegral.integral_const_mul]

theorem familyFlux_bound (a : Fin m → ℝ) (A : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖familyFlux F a A s‖ ≤ ∑ i, |a i| * (W.fwd W.lo i + W.rev W.hi i) := by
  unfold familyFlux
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (F.current_bound i A hs) (abs_nonneg (a i))

theorem familyFlux_tendsto_static (a : Fin m → ℝ)
    (track : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ j : Fin m,
      Tendsto (fun A => (F.orbit A).θ ((F.orbit A).T * s) j) F.slow
        (𝓝 (unicyclicSteady (W.fwd (W.energy s)) (W.rev (W.energy s)) j))) :
    ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1),
      Tendsto (fun A => familyFlux F a A s) F.slow
        (𝓝 (staticFlux W a (W.energy s))) := by
  filter_upwards [track, (ae_restrict_mem measurableSet_Ioc).mono
    (fun _ hs => Ioc_subset_Icc_self hs)] with s htr hs
  have hflux : ∀ A, familyFlux F a A s =
      ∑ i, a i * edgeFlux (W.fwd (W.energy s)) (W.rev (W.energy s))
        ((F.orbit A).θ ((F.orbit A).T * s)) i := by
    intro A
    simp only [familyFlux, current]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.forward A s hs, F.reverse A s hs]
  simp_rw [hflux]
  unfold staticFlux edgeFlux
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((htr i).const_mul (W.fwd (W.energy s) i)).sub
    ((htr (i + 1)).const_mul (W.rev (W.energy s) i))).const_mul (a i)

theorem slow_neBot : F.slow.NeBot := by
  apply comap_neBot_iff.mpr
  intro t ht
  obtain ⟨b, hb⟩ := mem_atTop_sets.mp ht
  obtain ⟨a, ha⟩ := F.unbounded b
  exact ⟨a, hb _ ha⟩

theorem staticFlux_energy_integrable (a : Fin m → ℝ)
    (track : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ j : Fin m,
      Tendsto (fun A => (F.orbit A).θ ((F.orbit A).T * s) j) F.slow
        (𝓝 (unicyclicSteady (W.fwd (W.energy s)) (W.rev (W.energy s)) j))) :
    Integrable (fun s => staticFlux W a (W.energy s)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have : F.slow.NeBot := F.slow_neBot
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let B := ∑ i, |a i| * (W.fwd W.lo i + W.rev W.hi i)
  have hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs
  have hlim := F.familyFlux_tendsto_static a track
  have hmeas : ∀ A, AEStronglyMeasurable (familyFlux F a A) μ := fun A =>
    (F.familyFlux_integrable a A).aestronglyMeasurable
  refine (integrable_const B).mono'
    (aestronglyMeasurable_of_tendsto_ae F.slow hmeas hlim) ?_
  filter_upwards [hμ, hlim] with s hs h
  exact le_of_tendsto h.norm (Eventually.of_forall fun A => F.familyFlux_bound a A hs)

theorem familyFlux_tendsto_integral (a : Fin m → ℝ)
    (track : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ j : Fin m,
      Tendsto (fun A => (F.orbit A).θ ((F.orbit A).T * s) j) F.slow
        (𝓝 (unicyclicSteady (W.fwd (W.energy s)) (W.rev (W.energy s)) j))) :
    Tendsto (fun A => ∫ s in (0 : ℝ)..1, familyFlux F a A s) F.slow
      (𝓝 (∫ s in (0 : ℝ)..1, staticFlux W a (W.energy s))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let B := ∑ i, |a i| * (W.fwd W.lo i + W.rev W.hi i)
  have hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs
  have hlim := F.familyFlux_tendsto_static a track
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  have hseq := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun n => familyFlux F a (x n))
    (f := fun s => staticFlux W a (W.energy s))
    (fun _ => B)
    (fun n => (F.familyFlux_integrable a (x n)).aestronglyMeasurable)
    (integrable_const B)
    (fun n => hμ.mono fun _ hs => F.familyFlux_bound a (x n) hs)
    (hlim.mono fun _ h => h.comp hx)
  simpa only [intervalIntegral.integral_of_le zero_le_one, Function.comp_def] using hseq

/-- **Continuous slow-pulse selectivity limit.** Along a slow-modulation family
of continuous periodic orbits whose occupations track the frozen steady state,
the cycle-averaged Faradaic efficiency converges to the frozen steady-state
ratio of electron-weighted fluxes. -/
theorem continuous_slow_pulse_fe_limit (a c : Fin m → ℝ)
    (track : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ j : Fin m,
      Tendsto (fun A => (F.orbit A).θ ((F.orbit A).T * s) j) F.slow
        (𝓝 (unicyclicSteady (W.fwd (W.energy s)) (W.rev (W.energy s)) j)))
    (hden : ∫ s in (0 : ℝ)..1, staticFlux W c (W.energy s) ≠ 0) :
    Tendsto (fun A => orbitFE (F.orbit A) a c) F.slow
      (𝓝 ((∫ s in (0 : ℝ)..1, staticFlux W a (W.energy s)) /
        (∫ s in (0 : ℝ)..1, staticFlux W c (W.energy s)))) := by
  have hA := F.familyFlux_tendsto_integral a track
  have hC := F.familyFlux_tendsto_integral c track
  have heq : (fun A => orbitFE (F.orbit A) a c) =
      fun A => (∫ s in (0 : ℝ)..1, familyFlux F a A s) /
        (∫ s in (0 : ℝ)..1, familyFlux F c A s) := by
    funext A
    unfold orbitFE
    rw [F.familyFlux_rescale a A, F.familyFlux_rescale c A]
  rw [heq]
  exact hA.div hC hden

/-- **Continuous slow-pulse selectivity no-go (II.C1, continuous family form).**
If the frozen steady-state electron-weighted flux satisfies
`staticFlux a ≤ M * staticFlux c` throughout the pulse window and the total
electron flux has positive integral, then the slow-pulse Faradaic efficiency is
at most `M` and the cycle-averaged efficiencies converge to it. -/
theorem continuous_slow_pulse_fe_nogo (a c : Fin m → ℝ)
    (track : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ j : Fin m,
      Tendsto (fun A => (F.orbit A).θ ((F.orbit A).T * s) j) F.slow
        (𝓝 (unicyclicSteady (W.fwd (W.energy s)) (W.rev (W.energy s)) j)))
    (hden : 0 < ∫ s in (0 : ℝ)..1, staticFlux W c (W.energy s))
    {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, staticFlux W a (W.energy s) ≤ M * staticFlux W c (W.energy s)) :
    (∫ s in (0 : ℝ)..1, staticFlux W a (W.energy s)) /
        (∫ s in (0 : ℝ)..1, staticFlux W c (W.energy s)) ≤ M ∧
      Tendsto (fun A => orbitFE (F.orbit A) a c) F.slow
        (𝓝 ((∫ s in (0 : ℝ)..1, staticFlux W a (W.energy s)) /
          (∫ s in (0 : ℝ)..1, staticFlux W c (W.energy s)))) := by
  have hintA : IntervalIntegrable (fun s => staticFlux W a (W.energy s)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (F.staticFlux_energy_integrable a track)
  have hintC : IntervalIntegrable (fun s => staticFlux W c (W.energy s)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (F.staticFlux_energy_integrable c track)
  refine ⟨intervalIntegral_weighted_le zero_lt_one hintA hintC hden hM, ?_⟩
  exact F.continuous_slow_pulse_fe_limit a c track hden.ne'

end BindingEnergyWaveform.Family

end

end FormalChemResearch.ElectrocatalysisLimits
