module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part II: continuous slow-modulation limit of binding-energy waveforms.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part2Envelope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open MeasureTheory Filter Topology Set
open FormalChemResearch.ElectrocatalysisLimits

noncomputable section

/-- A fixed BEP waveform on normalized time, with a bounded energy window. -/
structure BindingEnergyWaveform (m : ℕ) where
  α : Fin m → ℝ
  ν : Fin m → ℝ
  Ea : Fin m → ℝ
  n : Fin m → ℝ
  β : ℝ
  u : ℝ
  ν_pos : ∀ i, 0 < ν i
  β_pos : 0 < β
  α_mem : ∀ i, α i ∈ Icc (0 : ℝ) 1
  lo : Fin m → ℝ
  hi : Fin m → ℝ
  energy : ℝ → Fin m → ℝ
  window : ∀ s ∈ Icc (0 : ℝ) 1, energy s ∈ Icc lo hi

namespace BindingEnergyWaveform

variable {m : ℕ} [NeZero m] (W : BindingEnergyWaveform m)

def fwd (G : Fin m → ℝ) (i : Fin m) :=
  bepFwd (W.ν i) (W.Ea i) (W.α i) W.β (G i) W.u (W.n i)

def rev (G : Fin m → ℝ) (i : Fin m) :=
  bepRev (W.ν i) (W.Ea i) (W.α i) W.β (G i) W.u (W.n i)

def staticFlux (G : Fin m → ℝ) := unicyclicNetFlux (W.fwd G) (W.rev G)

theorem staticFlux_continuous : Continuous W.staticFlux := by
  have hp (G : Fin m → ℝ) (i : Fin m) : 0 < W.fwd G i := bepFwd_pos (W.ν_pos i)
  have hm (G : Fin m → ℝ) (i : Fin m) : 0 < W.rev G i := bepRev_pos (W.ν_pos i)
  have cp (i : Fin m) : Continuous (fun G => W.fwd G i) := by simp only [fwd, bepFwd_eq]; fun_prop
  have cm (i : Fin m) : Continuous (fun G => W.rev G i) := by simp only [rev, bepRev_eq]; fun_prop
  unfold staticFlux unicyclicNetFlux
  have ratio (j : Fin m) : Continuous (fun G => W.rev G j / W.fwd G j) :=
    (cm j).div (cp j) (fun G => (hp G j).ne')
  have den : Continuous (fun G => christiansenDenom (W.fwd G) (W.rev G)) := by
    unfold christiansenDenom christiansenWeight christiansenTerm
    refine continuous_finsetSum Finset.univ fun j _ => continuous_finsetSum Finset.univ fun i _ => ?_
    refine ((cp i).inv₀ (fun G => (hp G i).ne')).mul ?_
    exact continuous_finsetProd Finset.univ (fun _ _ => ratio _)
  exact (continuous_const.sub (continuous_finsetProd Finset.univ (fun i _ => ratio i))).div den
    (fun G => (christiansenDenom_pos (hp G) (hm G)).ne')

/-- Each orbit follows the same waveform stretched over its own physical period.
The period filter below allows continuous or discrete families. -/
structure Family (ι : Type*) where
  orbit : ι → ContinuousPeriodicOrbit (W.fwd W.lo) (W.rev W.lo)
  unbounded : ∀ b : ℝ, ∃ a, b ≤ (orbit a).T
  forward : ∀ a s, s ∈ Icc (0 : ℝ) 1 →
    (orbit a).kp ((orbit a).T * s) = W.fwd (W.energy s)
  reverse : ∀ a s, s ∈ Icc (0 : ℝ) 1 →
    (orbit a).km ((orbit a).T * s) = W.rev (W.energy s)

end BindingEnergyWaveform

namespace BindingEnergyWaveform.Family

variable {m : ℕ} [NeZero m] {W : BindingEnergyWaveform m} {ι : Type*} (F : W.Family ι)

/-- Pull back the real limit at infinity by the period map. Unboundedness makes this
filter nontrivial, even when the family has many orbits at a single period. -/
abbrev slow := comap (fun a => (F.orbit a).T) atTop

def current (i : Fin m) (a : ι) (s : ℝ) :=
  let O := F.orbit a
  edgeFlux (O.kp (O.T * s)) (O.km (O.T * s)) (O.θ (O.T * s)) i

theorem rescale (i : Fin m) (a : ι) :
    (F.orbit a).avgFlux i = ∫ s in Ioc (0 : ℝ) 1, F.current i a s := by
  let O := F.orbit a
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simpa +unfoldPartialApp only [current, ContinuousPeriodicOrbit.avgFlux, mul_zero, mul_one, smul_eq_mul] using
    (intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun t => edgeFlux (O.kp t) (O.km t) (O.θ t) i) O.T_pos.ne').symm

theorem current_integrable (i : Fin m) (a : ι) :
    IntegrableOn (F.current i a) (Ioc 0 1) := by
  let O := F.orbit a
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
  simpa +unfoldPartialApp only [current, zero_div, div_self O.T_pos.ne'] using
    (O.flux_integrable i).comp_mul_left (c := O.T)

theorem current_bound (i : Fin m) (a : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖F.current i a s‖ ≤ W.fwd W.lo i + W.rev W.hi i := by
  let O := F.orbit a
  have ht : O.T * s ∈ Icc 0 O.T :=
    ⟨mul_nonneg O.T_pos.le hs.1, mul_le_of_le_one_right O.T_pos.le hs.2⟩
  have hθ (j : Fin m) : O.θ (O.T * s) j ≤ 1 :=
    (Finset.single_le_sum (f := O.θ (O.T * s)) (fun k _ => O.nonneg _ ht k)
      (Finset.mem_univ j)).trans_eq (O.sum_eq_one _ ht)
  have hp : 0 < W.fwd (W.energy s) i := bepFwd_pos (W.ν_pos i)
  have hm : 0 < W.rev (W.energy s) i := bepRev_pos (W.ν_pos i)
  have bp : W.fwd (W.energy s) i ≤ W.fwd W.lo i :=
    bepFwd_le_of_dG_ge _ _ _ _ _ _ _ _ (W.ν_pos i).le W.β_pos
      (W.α_mem i).1 ((W.window s hs).1 i)
  have bm : W.rev (W.energy s) i ≤ W.rev W.hi i :=
    bepRev_mono_of_dG_ge _ _ _ _ _ _ _ _ (W.ν_pos i).le W.β_pos
      (W.α_mem i).2 ((W.window s hs).2 i)
  simp only [current, F.forward a s hs, F.reverse a s hs, edgeFlux]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg hp.le (O.nonneg _ ht i))]
    exact (mul_le_of_le_one_right hp.le (hθ i)).trans bp
  · rw [Real.norm_of_nonneg (mul_nonneg hm.le (O.nonneg _ ht (i + 1)))]
    exact (mul_le_of_le_one_right hm.le (hθ (i + 1))).trans bm

/-- Corollary 2. Only occupations are assumed to track the frozen steady state.
The period tends to infinity along the family of supplied closed orbits. -/
theorem continuous_slow_modulation_limit (i : Fin m)
    (track : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ j : Fin m,
      Tendsto (fun a => (F.orbit a).θ ((F.orbit a).T * s) j) F.slow
        (𝓝 (unicyclicSteady (W.fwd (W.energy s)) (W.rev (W.energy s)) j))) :
    Tendsto (fun a => (F.orbit a).avgFlux i) F.slow
      (𝓝 (∫ s in (0 : ℝ)..1, W.staticFlux (W.energy s))) ∧
    ∃ G ∈ Icc W.lo W.hi, IsMaxOn W.staticFlux (Icc W.lo W.hi) G ∧
      (∫ s in (0 : ℝ)..1, W.staticFlux (W.energy s)) ≤ W.staticFlux G := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let J := fun s => W.staticFlux (W.energy s)
  let B := W.fwd W.lo i + W.rev W.hi i
  have hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun a => F.current i a s) F.slow (𝓝 (J s)) := by
    filter_upwards [hμ, track] with s hs h
    have hss := (unicyclic_steady_exists_unique
      (show ∀ j, 0 < W.fwd (W.energy s) j from fun j => bepFwd_pos (W.ν_pos j))
      (show ∀ j, 0 < W.rev (W.energy s) j from fun j => bepRev_pos (W.ν_pos j))).2.2.1 i
    simp only [J, BindingEnergyWaveform.staticFlux, ← hss, current, edgeFlux,
      F.forward _ s hs, F.reverse _ s hs]
    exact ((h i).const_mul _).sub ((h (i + 1)).const_mul _)
  have hB : Integrable (fun _ => B) μ := integrable_const _
  have hmeas (a : ι) : AEStronglyMeasurable (F.current i a) μ :=
    (F.current_integrable i a).aestronglyMeasurable
  rw [intervalIntegral.integral_of_le zero_le_one]
  constructor
  · simp_rw [F.rescale i]
    apply tendsto_iff_seq_tendsto.mpr
    intro x hx
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n => F.current i (x n)) (f := J) (fun _ => B)
      (fun n => hmeas (x n)) hB
      (fun n => hμ.mono fun _ hs => F.current_bound i (x n) hs)
      (hlim.mono fun _ h => h.comp hx)
  · have : F.slow.NeBot := by
      apply comap_neBot_iff.mpr
      intro t ht
      obtain ⟨b, hb⟩ := mem_atTop_sets.mp ht
      obtain ⟨a, ha⟩ := F.unbounded b
      exact ⟨a, hb _ ha⟩
    have hint : Integrable J μ := by
      refine hB.mono' (aestronglyMeasurable_of_tendsto_ae F.slow hmeas hlim) ?_
      filter_upwards [hμ, hlim] with s hs h
      exact le_of_tendsto h.norm (Eventually.of_forall fun a => F.current_bound i a hs)
    obtain ⟨G, hG, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨_, W.window 0 (left_mem_Icc.mpr zero_le_one)⟩ W.staticFlux_continuous.continuousOn
    refine ⟨G, hG, hmax, ?_⟩
    calc
      _ ≤ ∫ _ in Ioc (0 : ℝ) 1, W.staticFlux G :=
        integral_mono_ae hint (integrable_const _) (hμ.mono fun s hs => hmax (W.window s hs))
      _ = _ := by rw [← intervalIntegral.integral_of_le zero_le_one]; simp

end BindingEnergyWaveform.Family
end
end FormalChemResearch.ElectrocatalysisLimits
