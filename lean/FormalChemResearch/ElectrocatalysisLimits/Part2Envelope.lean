module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part II: Universal Dynamic Envelope Bound (Theorem U), pure-potential pulsing
no-go (Corollary 1) and binding-energy modulation envelope (Corollary 2).
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part2Defs
public import Chemlib.SurfaceAndCatalysis.CatalyticCycle
public import FormalChem.SurfaceAndCatalysis.SabatierOptimum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open scoped BigOperators Fin.NatCast
open Chemlib.Electrochemistry
open FormalChemResearch.ElectrocatalysisLimits

noncomputable section

/-! ## §1. Lemma L: sign propagation on a positive cycle -/

/-- **Lemma L (sign propagation).** On a cycle with positive rates `Kp, Km > 0`, if
`∑ i, δ i = 0` and every edge flux `Kp i * δ i - Km i * δ (i + 1)` is nonnegative,
then `δ = 0`.

Independent proof (does not modify the locked `Core.lean`). -/
theorem sign_propagation_lemma {m : ℕ} [NeZero m] {Kp Km δ : Fin m → ℝ}
    (hp : ∀ i, 0 < Kp i) (hm : ∀ i, 0 < Km i) (hsum : ∑ i, δ i = 0)
    (hflux : ∀ i, 0 ≤ Kp i * δ i - Km i * δ (i + 1)) : δ = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, δ j ≤ 0 := by
    by_contra! h
    exact (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty).ne' hsum
  have hstep (d : ℕ) : δ (j + (d : Fin m)) ≤ 0 := by
    induction d with
    | zero => simpa using hj
    | succ d ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have h := (sub_nonneg.mp (hflux (j + (d : Fin m)))).trans
        (mul_nonpos_of_nonneg_of_nonpos (hp _).le ih)
      exact nonpos_of_mul_nonpos_right h (hm _)
  have hnonpos (i : Fin m) : δ i ≤ 0 := by
    simpa using hstep ((i - j).val)
  funext i
  have h := Finset.sum_eq_zero_iff_of_nonneg (f := fun i => -δ i)
    (s := Finset.univ) (fun j _ => neg_nonneg.mpr (hnonpos j))
  rw [Finset.sum_neg_distrib, hsum, neg_zero] at h
  simpa using h.mp rfl i (Finset.mem_univ i)

/-! ## §2. Theorem U: Universal Dynamic Envelope Bound -/

/-- **Theorem U (Universal Dynamic Envelope Bound).** Let `Kp, Km > 0` and let `μ`
be an occupation measure (`μ i ≥ 0`, `∑ i, μ i = 1`) whose cycle-averaged edge
flux `J` satisfies `J ≤ Kp i * μ i - Km i * μ (i + 1)` for every edge. Then
`J ≤ unicyclicNetFlux Kp Km`.

No assumption on period, waveform, or number of steps `m` is needed. -/
theorem universal_dynamic_envelope_bound {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}
    (hp : ∀ i, 0 < Kp i) (hm : ∀ i, 0 < Km i)
    {μ : Fin m → ℝ} {J : ℝ}
    (_hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ Kp i * μ i - Km i * μ (i + 1)) :
    J ≤ unicyclicNetFlux Kp Km := by
  obtain ⟨-, hθsum, hθflux, -⟩ := unicyclic_steady_exists_unique hp hm
  set θ := unicyclicSteady Kp Km
  set Jstar := unicyclicNetFlux Kp Km
  by_contra hlt
  push Not at hlt
  set δ : Fin m → ℝ := fun i => μ i - θ i
  have hδsum : ∑ i, δ i = 0 := by
    simp only [δ, Finset.sum_sub_distrib, hsum, hθsum, sub_self]
  have hδflux : ∀ i, 0 ≤ Kp i * δ i - Km i * δ (i + 1) := by
    intro i
    have h1 : Kp i * δ i - Km i * δ (i + 1) =
        (Kp i * μ i - Km i * μ (i + 1)) - (Kp i * θ i - Km i * θ (i + 1)) := by
      simp only [δ]; ring
    rw [h1, hθflux i]
    linarith [hJ i]
  have hzero := sign_propagation_lemma hp hm hδsum hδflux
  have hstrict : 0 < Kp 0 * δ 0 - Km 0 * δ (0 + 1) := by
    have h1 : Kp 0 * δ 0 - Km 0 * δ (0 + 1) =
        (Kp 0 * μ 0 - Km 0 * μ (0 + 1)) - (Kp 0 * θ 0 - Km 0 * θ (0 + 1)) := by
      simp only [δ]; ring
    rw [h1, hθflux 0]
    linarith [hJ 0]
  rw [hzero] at hstrict
  simp at hstrict

/-- Theorem U in terms of the `PeriodicOccupation` hypothesis package. -/
theorem envelope_bound_of_periodicOccupation {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}
    (hp : ∀ i, 0 < Kp i) (hm : ∀ i, 0 < Km i)
    {μ : Fin m → ℝ} {J : ℝ} (h : PeriodicOccupation Kp Km μ J) :
    J ≤ unicyclicNetFlux Kp Km :=
  universal_dynamic_envelope_bound hp hm h.nonneg h.sum_eq_one h.flux_le

/-- Explicit finite-phase periodic-orbit special case of Theorem U. -/
theorem finitePeriodOrbit_envelope_bound {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    {Kp Km : Fin m → ℝ} (hp : ∀ i, 0 < Kp i) (hm : ∀ i, 0 < Km i)
    (O : FinitePeriodOrbit (ι := ι) Kp Km) :
    O.flux ≤ unicyclicNetFlux Kp Km :=
  envelope_bound_of_periodicOccupation hp hm O.toPeriodicOccupation

/-! ## §3. Homogeneity of `unicyclicNetFlux` -/

theorem christiansenTerm_smul {m : ℕ} [NeZero m] (kp km : Fin m → ℝ) (c : ℝ)
    (hc : c ≠ 0) (i j : Fin m) :
    christiansenTerm (fun i => c * kp i) (fun i => c * km i) i j =
      c⁻¹ * christiansenTerm kp km i j := by
  have hprod : (∏ r : Fin (cyclicDist j i),
      (c * km (j + (r.val : Fin m))) / (c * kp (j + (r.val : Fin m)))) =
      ∏ r : Fin (cyclicDist j i), km (j + (r.val : Fin m)) / kp (j + (r.val : Fin m)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [mul_div_mul_left _ _ hc]
  simp only [christiansenTerm, hprod, mul_inv_rev]
  ring

/-- Positive homogeneity of `unicyclicNetFlux`: scaling all forward and reverse rates
by `c > 0` scales the net flux by `c`. -/
theorem unicyclicNetFlux_smul {m : ℕ} [NeZero m] {kp km : Fin m → ℝ}
    (hp : ∀ i, 0 < kp i) (hm : ∀ i, 0 < km i) (c : ℝ) (hc : 0 < c) :
    unicyclicNetFlux (fun i => c * kp i) (fun i => c * km i) = c * unicyclicNetFlux kp km := by
  have hcne : c ≠ 0 := hc.ne'
  have hprod : (∏ i, (c * km i) / (c * kp i)) = ∏ i, km i / kp i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_div_mul_left _ _ hcne]
  have hden : christiansenDenom (fun i => c * kp i) (fun i => c * km i) =
      c⁻¹ * christiansenDenom kp km := by
    unfold christiansenDenom christiansenWeight
    simp_rw [christiansenTerm_smul kp km c hcne]
    simp_rw [Finset.mul_sum]
  unfold unicyclicNetFlux
  rw [hprod, hden]
  have hD := christiansenDenom_pos hp hm
  field_simp [hcne, hD.ne']

/-! ## §4. Corollary 1: pure-potential pulsing No-Go -/

/-- Forward-rate monotonicity in overpotential: for `n_i = 1`, `α_i ≥ 0`,
`η₁ ≤ η₂` implies `kFwd η₁ i ≤ kFwd η₂ i`. -/
theorem UnicyclicECatParams.kFwd_mono_eta {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, 0 ≤ p.α i) {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) (i : Fin m) :
    p.kFwd η₁ i ≤ p.kFwd η₂ i := by
  unfold UnicyclicECatParams.kFwd bvForward
  apply mul_le_mul_of_nonneg_left _ (p.k0Fwd_pos i).le
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ p.α i * (p.n i * p.f) :=
    mul_nonneg (hα i) (by rw [hn i, one_mul]; exact p.f_pos.le)
  exact mul_le_mul_of_nonneg_left h hcoef

/-- Reverse-rate anti-monotonicity in overpotential: for `n_i = 1`, `α_i ≤ 1`,
`η₁ ≤ η₂` implies `kRev η₂ i ≤ kRev η₁ i`. -/
theorem UnicyclicECatParams.kRev_anti_eta {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i ≤ 1) {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) (i : Fin m) :
    p.kRev η₂ i ≤ p.kRev η₁ i := by
  unfold UnicyclicECatParams.kRev bvReverse
  apply mul_le_mul_of_nonneg_left _ (p.k0Rev_pos i).le
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ (1 - p.α i) * (p.n i * p.f) :=
    mul_nonneg (sub_nonneg.mpr (hα i)) (by rw [hn i, one_mul]; exact p.f_pos.le)
  have h' : (1 - p.α i) * (p.n i * p.f) * η₁ ≤ (1 - p.α i) * (p.n i * p.f) * η₂ :=
    mul_le_mul_of_nonneg_left h hcoef
  nlinarith

/-- Strict forward-rate monotonicity in overpotential for `n_i = 1`, `α_i > 0`. -/
theorem UnicyclicECatParams.kFwd_strictMono_eta {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) (hn : ∀ i, p.n i = 1) (hα : ∀ i, 0 < p.α i)
    {η₁ η₂ : ℝ} (h : η₁ < η₂) (i : Fin m) :
    p.kFwd η₁ i < p.kFwd η₂ i := by
  unfold UnicyclicECatParams.kFwd bvForward
  apply mul_lt_mul_of_pos_left _ (p.k0Fwd_pos i)
  apply Real.exp_lt_exp.mpr
  have hcoef : 0 < p.α i * (p.n i * p.f) :=
    mul_pos (hα i) (by rw [hn i, one_mul]; exact p.f_pos)
  exact mul_lt_mul_of_pos_left h hcoef

/-- Strict reverse-rate anti-monotonicity in overpotential for `n_i = 1`, `α_i < 1`. -/
theorem UnicyclicECatParams.kRev_strictAnti_eta {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i < 1)
    {η₁ η₂ : ℝ} (h : η₁ < η₂) (i : Fin m) :
    p.kRev η₂ i < p.kRev η₁ i := by
  unfold UnicyclicECatParams.kRev bvReverse
  apply mul_lt_mul_of_pos_left _ (p.k0Rev_pos i)
  apply Real.exp_lt_exp.mpr
  have hcoef : 0 < (1 - p.α i) * (p.n i * p.f) :=
    mul_pos (sub_pos.mpr (hα i)) (by rw [hn i, one_mul]; exact p.f_pos)
  have h' : (1 - p.α i) * (p.n i * p.f) * η₁ < (1 - p.α i) * (p.n i * p.f) * η₂ :=
    mul_lt_mul_of_pos_left h hcoef
  nlinarith

/-- **Corollary 1 (pure-potential pulsing No-Go).** For `n_i = 1`,
`0 ≤ α_i ≤ 1`, `η_max > 0`, any periodic occupation measure `μ` with cycle-averaged
flux `J` bounded by the pointwise envelope `kFwd η_max`, `kRev η_max` satisfies
`J ≤ p.flux η_max`. -/
theorem pure_potential_pulsing_nogo {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {ηmax : ℝ} (_hn : ∀ i, p.n i = 1) (_hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1)
    (_hη : 0 < ηmax) {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax := by
  have h := universal_dynamic_envelope_bound (p.kFwd_pos ηmax) (p.kRev_pos ηmax) hμ0 hsum hJ
  simpa only [UnicyclicECatParams.flux] using h

/-- Orbit form of Corollary 1: a finite-phase periodic orbit dominated by the
endpoint envelope at `η_max` cannot exceed the static flux at `η_max`. -/
theorem pure_potential_pulse_finiteOrbit_nogo {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {ηmax : ℝ} (_hη : 0 < ηmax)
    {ι : Type*} [Fintype ι]
    (O : FinitePeriodOrbit (ι := ι) (p.kFwd ηmax) (p.kRev ηmax)) :
    O.flux ≤ p.flux ηmax := by
  have h := finitePeriodOrbit_envelope_bound (p.kFwd_pos ηmax) (p.kRev_pos ηmax) O
  simpa only [UnicyclicECatParams.flux] using h

/-- Corollary 1 with the equal-`α` Sabatier ceiling (`thm1a_sabatier_global_ceiling`). -/
theorem pure_potential_pulsing_nogo_equal_alpha {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {α ηmax : ℝ}
    (hn : ∀ i, p.n i = 1) (hαeq : ∀ i, p.α i = α) (hα0 : 0 < α) (hα1 : α < 1)
    (hη : 0 < ηmax) {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax ∧ J ≤ p.sabatierCeiling α ηmax := by
  have hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1 := fun i => by
    rw [hαeq i]; exact ⟨hα0.le, hα1.le⟩
  have h1 := pure_potential_pulsing_nogo p hn hα hη hμ0 hsum hJ
  refine ⟨h1, h1.trans ?_⟩
  exact p.sabatier_global_ceiling hn hαeq hη

/-- Corollary 1 with the heterogeneous harmonic ceiling (`thm1a_het_global_ceiling`). -/
theorem pure_potential_pulsing_nogo_het {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {ηmax : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < ηmax)
    {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax ∧
      J ≤ (1 - Real.exp (-(m : ℝ) * p.f * ηmax)) /
        (p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * ηmax) +
         p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * ηmax)) := by
  have hα0 : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1 := fun i => ⟨(hα i).1.le, (hα i).2.le⟩
  have h1 := pure_potential_pulsing_nogo p hn hα0 hη hμ0 hsum hJ
  refine ⟨h1, h1.trans ?_⟩
  exact p.sabatier_het_global_ceiling hm hn hα hη

/-! ## §5. Corollary 2: binding-energy modulation envelope bounds -/

theorem bepFwd_pos {ν Ea α β dG u n : ℝ} (hν : 0 < ν) :
    0 < bepFwd ν Ea α β dG u n := by
  rw [bepFwd_eq]
  exact mul_pos (mul_pos hν (Real.exp_pos _)) (Real.exp_pos _)

theorem bepRev_pos {ν Ea α β dG u n : ℝ} (hν : 0 < ν) :
    0 < bepRev ν Ea α β dG u n := by
  rw [bepRev_eq]
  exact mul_pos (mul_pos hν (Real.exp_pos _)) (Real.exp_pos _)

/-- Forward BEP rate is nonincreasing in `ΔG` when `α ≥ 0`. -/
theorem bepFwd_le_of_dG_ge (ν Ea α β dG dGmin u n : ℝ) (hν : 0 ≤ ν) (hβ : 0 < β)
    (hα : 0 ≤ α) (h : dGmin ≤ dG) :
    bepFwd ν Ea α β dG u n ≤ bepFwd ν Ea α β dGmin u n := by
  rw [bepFwd_eq, bepFwd_eq]
  have hle : Ea + α * dGmin ≤ Ea + α * dG := by
    have := mul_le_mul_of_nonneg_left h hα
    linarith
  have hle' := mul_le_mul_of_nonneg_left hle hβ.le
  have hexp : Real.exp (-β * (Ea + α * dG)) ≤ Real.exp (-β * (Ea + α * dGmin)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h1 : ν * Real.exp (-β * (Ea + α * dG)) ≤ ν * Real.exp (-β * (Ea + α * dGmin)) :=
    mul_le_mul_of_nonneg_left hexp hν
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Reverse BEP rate is nondecreasing in `ΔG` when `α ≤ 1`. -/
theorem bepRev_mono_of_dG_ge (ν Ea α β dG dGmin u n : ℝ) (hν : 0 ≤ ν) (hβ : 0 < β)
    (hα : α ≤ 1) (h : dGmin ≤ dG) :
    bepRev ν Ea α β dGmin u n ≤ bepRev ν Ea α β dG u n := by
  rw [bepRev_eq, bepRev_eq]
  have h1 : (1 - α) * dGmin ≤ (1 - α) * dG :=
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hα)
  have h2 : Ea - (1 - α) * dG ≤ Ea - (1 - α) * dGmin := by linarith
  have h2' := mul_le_mul_of_nonneg_left h2 hβ.le
  have hexp : Real.exp (-β * (Ea - (1 - α) * dGmin)) ≤ Real.exp (-β * (Ea - (1 - α) * dG)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h3 : ν * Real.exp (-β * (Ea - (1 - α) * dGmin)) ≤
      ν * Real.exp (-β * (Ea - (1 - α) * dG)) :=
    mul_le_mul_of_nonneg_left hexp hν
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- **Corollary 2 (Dauenhauer binding-energy envelope bound, occupation form).**
If `ΔG_i ≥ ΔG_i^{min}`, `0 ≤ α_i ≤ 1`, `n_i ≥ 0`, then the pointwise envelope
`K_i^+ = bepFwd(ΔG_i^{min})`, `K_i^- = bepRev(ΔG_i^{min})` dominates the cycle-averaged
flux. -/
theorem bindingEnergy_envelope_bound {m : ℕ} [NeZero m]
    (α ν Ea n : Fin m → ℝ) (β u : ℝ) (_hβ : 0 < β) (hν : ∀ i, 0 < ν i)
    (_hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (_hn : ∀ i, 0 ≤ n i)
    (dGmin : Fin m → ℝ)
    {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤
      bepFwd (ν i) (Ea i) (α i) β (dGmin i) u (n i) * μ i -
      bepRev (ν i) (Ea i) (α i) β (dGmin i) u (n i) * μ (i + 1)) :
    J ≤ unicyclicNetFlux
      (fun i => bepFwd (ν i) (Ea i) (α i) β (dGmin i) u (n i))
      (fun i => bepRev (ν i) (Ea i) (α i) β (dGmin i) u (n i)) :=
  universal_dynamic_envelope_bound
    (fun i => bepFwd_pos (hν i))
    (fun i => bepRev_pos (hν i)) hμ0 hsum hJ

/-- **Corollary 2 (Dauenhauer binding-energy envelope bound, time-varying orbit form).**
For any finite-phase periodic binding-energy modulation
`ΔG_i(t) ∈ [ΔG_i^{min}, ΔG_i^{max}]` at fixed dimensionless potential `u`, the
cycle-averaged flux is bounded by `unicyclicNetFlux` of the envelope rates taken at
`ΔG_i^{min}`. -/
theorem dauenhauer_binding_energy_envelope_bound {m : ℕ} [NeZero m]
    {ι : Type*} [Fintype ι]
    (α ν Ea n : Fin m → ℝ) (β u : ℝ) (hβ : 0 < β) (hν : ∀ i, 0 < ν i)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (_hn : ∀ i, 0 ≤ n i)
    (dGmin dGmax : Fin m → ℝ)
    (P : BindingEnergyPulse (ι := ι) α ν Ea n β u dGmin dGmax) :
    P.flux ≤ unicyclicNetFlux
      (fun i => bepFwd (ν i) (Ea i) (α i) β (dGmin i) u (n i))
      (fun i => bepRev (ν i) (Ea i) (α i) β (dGmin i) u (n i)) := by
  let μ : Fin m → ℝ := fun i => ∑ r, P.weight r * P.occ r i
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => Finset.sum_nonneg fun r _ =>
    mul_nonneg (P.weight_nonneg r) (P.occ_nonneg r i)
  have hsum : ∑ i, μ i = 1 := by
    simp only [μ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, P.occ_sum, mul_one]
    exact P.weight_sum
  apply universal_dynamic_envelope_bound
    (fun i => bepFwd_pos (hν i)) (fun i => bepRev_pos (hν i)) hμ0 hsum
  intro i
  rw [P.flux_eq i]
  have hterm : ∀ r, P.weight r *
      (bepFwd (ν i) (Ea i) (α i) β (P.dG r i) u (n i) * P.occ r i -
       bepRev (ν i) (Ea i) (α i) β (P.dG r i) u (n i) * P.occ r (i + 1)) ≤
      P.weight r *
      (bepFwd (ν i) (Ea i) (α i) β (dGmin i) u (n i) * P.occ r i -
       bepRev (ν i) (Ea i) (α i) β (dGmin i) u (n i) * P.occ r (i + 1)) := by
    intro r
    have hf := bepFwd_le_of_dG_ge (ν i) (Ea i) (α i) β (P.dG r i) (dGmin i) u (n i) (hν i).le hβ (hα i).1 (P.dG_low r i)
    have hr := bepRev_mono_of_dG_ge (ν i) (Ea i) (α i) β (P.dG r i) (dGmin i) u (n i) (hν i).le hβ (hα i).2 (P.dG_low r i)
    have h1 : bepFwd (ν i) (Ea i) (α i) β (P.dG r i) u (n i) * P.occ r i ≤
        bepFwd (ν i) (Ea i) (α i) β (dGmin i) u (n i) * P.occ r i :=
      mul_le_mul_of_nonneg_right hf (P.occ_nonneg r i)
    have h2 : bepRev (ν i) (Ea i) (α i) β (dGmin i) u (n i) * P.occ r (i + 1) ≤
        bepRev (ν i) (Ea i) (α i) β (P.dG r i) u (n i) * P.occ r (i + 1) :=
      mul_le_mul_of_nonneg_right hr (P.occ_nonneg r (i + 1))
    have hw := P.weight_nonneg r
    have hA := mul_le_mul_of_nonneg_left h1 hw
    have hB := mul_le_mul_of_nonneg_left h2 hw
    nlinarith
  refine (Finset.sum_le_sum fun r _ => hterm r).trans_eq ?_
  simp only [μ]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-! ## §6. Two-step LSR closed form -/

/-- Envelope forward rates for the two-step LSR model with `G₀ = G₂ = 0`, `G₁(t) = x(t)`,
`x(t) ∈ [xmin, xmax]`, equal `α`, `ν`, `E_a` and prefactor `A₀ = ν exp(-β E_a)`. -/
def twoStepKp (A0 α β u xmin xmax : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then A0 * Real.exp (-β * α * xmin) * Real.exp (α * u)
  else A0 * Real.exp (-β * α * (-xmax)) * Real.exp (α * u)

/-- Envelope reverse rates for the two-step LSR model. -/
def twoStepKm (A0 α β u xmin xmax : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then A0 * Real.exp (β * (1 - α) * xmin) * Real.exp (-(1 - α) * u)
  else A0 * Real.exp (β * (1 - α) * (-xmax)) * Real.exp (-(1 - α) * u)

@[simp] theorem twoStepKp_zero (A0 α β u xmin xmax : ℝ) :
    twoStepKp A0 α β u xmin xmax 0 =
      A0 * Real.exp (-β * α * xmin) * Real.exp (α * u) := by
  simp [twoStepKp]

@[simp] theorem twoStepKp_one (A0 α β u xmin xmax : ℝ) :
    twoStepKp A0 α β u xmin xmax 1 =
      A0 * Real.exp (-β * α * (-xmax)) * Real.exp (α * u) := by
  simp [twoStepKp, show (1 : Fin 2) ≠ 0 by decide]

@[simp] theorem twoStepKm_zero (A0 α β u xmin xmax : ℝ) :
    twoStepKm A0 α β u xmin xmax 0 =
      A0 * Real.exp (β * (1 - α) * xmin) * Real.exp (-(1 - α) * u) := by
  simp [twoStepKm]

@[simp] theorem twoStepKm_one (A0 α β u xmin xmax : ℝ) :
    twoStepKm A0 α β u xmin xmax 1 =
      A0 * Real.exp (β * (1 - α) * (-xmax)) * Real.exp (-(1 - α) * u) := by
  simp [twoStepKm, show (1 : Fin 2) ≠ 0 by decide]

/-- Closed-form `unicyclicNetFlux` on a two-state cycle:
`(kp 0 kp 1 - km 0 km 1) / (kp 0 + kp 1 + km 0 + km 1)`. -/
theorem unicyclicNetFlux_fin_two (kp km : Fin 2 → ℝ) (hp : ∀ i, 0 < kp i)
    (hm : ∀ i, 0 < km i) :
    unicyclicNetFlux kp km =
      (kp 0 * kp 1 - km 0 * km 1) / (kp 0 + kp 1 + km 0 + km 1) := by
  have hterm00 : christiansenTerm kp km 0 0 = (kp 0)⁻¹ := by
    unfold christiansenTerm
    rw [show cyclicDist (0 : Fin 2) 0 = 0 by decide]
    simp
  have hterm10 : christiansenTerm kp km 1 0 = (kp 1)⁻¹ * (km 0 / kp 0) := by
    unfold christiansenTerm
    rw [show cyclicDist (0 : Fin 2) 1 = 1 by decide, Fin.prod_univ_one]
    simp
  have hterm01 : christiansenTerm kp km 0 1 = (kp 0)⁻¹ * (km 1 / kp 1) := by
    unfold christiansenTerm
    rw [show cyclicDist (1 : Fin 2) 0 = 1 by decide, Fin.prod_univ_one]
    simp
  have hterm11 : christiansenTerm kp km 1 1 = (kp 1)⁻¹ := by
    unfold christiansenTerm
    rw [show cyclicDist (1 : Fin 2) 1 = 0 by decide]
    simp
  have hden : christiansenDenom kp km =
      (kp 0 + kp 1 + km 0 + km 1) / (kp 0 * kp 1) := by
    unfold christiansenDenom christiansenWeight
    simp only [Fin.sum_univ_two, hterm00, hterm10, hterm01, hterm11]
    field_simp [(hp 0).ne', (hp 1).ne']
    ring
  unfold unicyclicNetFlux
  rw [hden, Fin.prod_univ_two]
  have hsum : kp 0 + kp 1 + km 0 + km 1 ≠ 0 := by
    have := hp 0; have := hp 1; have := hm 0; have := hm 1; positivity
  field_simp [(hp 0).ne', (hp 1).ne', hsum]

/-- **Two-step LSR closed-form envelope** (exact cosh expression). -/
theorem dauenhauer_two_step_lsr_closed_form (A0 α β u xmin xmax : ℝ)
    (hA0 : 0 < A0) (_hα0 : 0 < α) (_hα1 : α < 1) (_hx : xmin ≤ xmax) :
    let s := β * (xmax - xmin)
    let xc := (xmin + xmax) / 2
    let p := Real.exp (α * u)
    let q := Real.exp (-(1 - α) * u)
    unicyclicNetFlux (twoStepKp A0 α β u xmin xmax) (twoStepKm A0 α β u xmin xmax) =
      A0 * (p ^ 2 * Real.exp (α * s) - q ^ 2 * Real.exp (-(1 - α) * s)) /
        (2 * (p * Real.exp (α * s / 2) * Real.cosh (β * α * xc) +
              q * Real.exp (-(1 - α) * s / 2) * Real.cosh (β * (1 - α) * xc))) := by
  intro s xc p q
  have hkp : ∀ i, 0 < twoStepKp A0 α β u xmin xmax i := by
    intro i; fin_cases i <;> simp [twoStepKp] <;> positivity
  have hkm : ∀ i, 0 < twoStepKm A0 α β u xmin xmax i := by
    intro i; fin_cases i <;> simp [twoStepKm] <;> positivity
  rw [unicyclicNetFlux_fin_two _ _ hkp hkm]
  simp only [twoStepKp_zero, twoStepKp_one, twoStepKm_zero, twoStepKm_one]
  -- exponent identities for the denominator factors
  have hden0 : Real.exp (-β * α * xmin) + Real.exp (-β * α * (-xmax)) =
      Real.exp (α * s / 2) * (2 * Real.cosh (β * α * xc)) := by
    rw [Real.cosh_eq]
    have h1 : -β * α * xmin = α * s / 2 + -(β * α * xc) := by dsimp [s, xc]; ring
    have h2 : -β * α * (-xmax) = α * s / 2 + (β * α * xc) := by dsimp [s, xc]; ring
    rw [h1, h2, Real.exp_add, Real.exp_add]
    ring
  have hden1 : Real.exp (β * (1 - α) * xmin) + Real.exp (β * (1 - α) * (-xmax)) =
      Real.exp (-(1 - α) * s / 2) * (2 * Real.cosh (β * (1 - α) * xc)) := by
    rw [Real.cosh_eq]
    have h1 : β * (1 - α) * xmin = -(1 - α) * s / 2 + β * (1 - α) * xc := by
      dsimp [s, xc]; ring
    have h2 : β * (1 - α) * (-xmax) = -(1 - α) * s / 2 + -(β * (1 - α) * xc) := by
      dsimp [s, xc]; ring
    rw [h1, h2, Real.exp_add, Real.exp_add]
    ring
  -- numerator exponent identities
  have hnum0 : Real.exp (-β * α * xmin) * Real.exp (-β * α * (-xmax)) =
      Real.exp (α * s) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [s]; ring
  have hnum1 : Real.exp (β * (1 - α) * xmin) * Real.exp (β * (1 - α) * (-xmax)) =
      Real.exp (-(1 - α) * s) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [s]; ring
  have hnum : (A0 * Real.exp (-β * α * xmin) * Real.exp (α * u)) *
        (A0 * Real.exp (-β * α * (-xmax)) * Real.exp (α * u)) -
      (A0 * Real.exp (β * (1 - α) * xmin) * Real.exp (-(1 - α) * u)) *
        (A0 * Real.exp (β * (1 - α) * (-xmax)) * Real.exp (-(1 - α) * u)) =
      A0 ^ 2 * (p ^ 2 * Real.exp (α * s) - q ^ 2 * Real.exp (-(1 - α) * s)) := by
    calc (A0 * Real.exp (-β * α * xmin) * Real.exp (α * u)) *
          (A0 * Real.exp (-β * α * (-xmax)) * Real.exp (α * u)) -
        (A0 * Real.exp (β * (1 - α) * xmin) * Real.exp (-(1 - α) * u)) *
          (A0 * Real.exp (β * (1 - α) * (-xmax)) * Real.exp (-(1 - α) * u)) =
        A0 ^ 2 * p ^ 2 * (Real.exp (-β * α * xmin) * Real.exp (-β * α * (-xmax))) -
          A0 ^ 2 * q ^ 2 * (Real.exp (β * (1 - α) * xmin) *
            Real.exp (β * (1 - α) * (-xmax))) := by simp only [p, q]; ring
      _ = A0 ^ 2 * p ^ 2 * Real.exp (α * s) -
          A0 ^ 2 * q ^ 2 * Real.exp (-(1 - α) * s) := by rw [hnum0, hnum1]
      _ = A0 ^ 2 * (p ^ 2 * Real.exp (α * s) - q ^ 2 * Real.exp (-(1 - α) * s)) := by ring
  have hden : A0 * Real.exp (-β * α * xmin) * Real.exp (α * u) +
        A0 * Real.exp (-β * α * (-xmax)) * Real.exp (α * u) +
        A0 * Real.exp (β * (1 - α) * xmin) * Real.exp (-(1 - α) * u) +
        A0 * Real.exp (β * (1 - α) * (-xmax)) * Real.exp (-(1 - α) * u) =
      A0 * (2 * (p * Real.exp (α * s / 2) * Real.cosh (β * α * xc) +
        q * Real.exp (-(1 - α) * s / 2) * Real.cosh (β * (1 - α) * xc))) := by
    calc A0 * Real.exp (-β * α * xmin) * Real.exp (α * u) +
          A0 * Real.exp (-β * α * (-xmax)) * Real.exp (α * u) +
          A0 * Real.exp (β * (1 - α) * xmin) * Real.exp (-(1 - α) * u) +
          A0 * Real.exp (β * (1 - α) * (-xmax)) * Real.exp (-(1 - α) * u) =
        A0 * p * (Real.exp (-β * α * xmin) + Real.exp (-β * α * (-xmax))) +
          A0 * q * (Real.exp (β * (1 - α) * xmin) +
            Real.exp (β * (1 - α) * (-xmax))) := by simp only [p, q]; ring
      _ = A0 * p * (Real.exp (α * s / 2) * (2 * Real.cosh (β * α * xc))) +
          A0 * q * (Real.exp (-(1 - α) * s / 2) *
            (2 * Real.cosh (β * (1 - α) * xc))) := by rw [hden0, hden1]
      _ = A0 * (2 * (p * Real.exp (α * s / 2) * Real.cosh (β * α * xc) +
          q * Real.exp (-(1 - α) * s / 2) * Real.cosh (β * (1 - α) * xc))) := by ring
  rw [hnum, hden]
  have hDpos : 0 < p * Real.exp (α * s / 2) * Real.cosh (β * α * xc) +
      q * Real.exp (-(1 - α) * s / 2) * Real.cosh (β * (1 - α) * xc) := by
    have h1 : 0 < p * Real.exp (α * s / 2) * Real.cosh (β * α * xc) :=
      mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.cosh_pos _)
    have h2 : 0 < q * Real.exp (-(1 - α) * s / 2) * Real.cosh (β * (1 - α) * xc) :=
      mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.cosh_pos _)
    exact add_pos h1 h2
  have hDne : (2 * (p * Real.exp (α * s / 2) * Real.cosh (β * α * xc) +
      q * Real.exp (-(1 - α) * s / 2) * Real.cosh (β * (1 - α) * xc))) ≠ 0 := by
    positivity
  field_simp [hA0.ne', hDne]

/-- The equal-`α` Sabatier profile `g` is strictly positive for `u > 0`. -/
theorem sabatierG_pos {α u : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (hu : 0 < u) :
    0 < sabatierG α u := by
  unfold sabatierG
  apply sub_pos.mpr
  apply Real.exp_lt_exp.mpr
  have : α * u - -(1 - α) * u = u := by ring
  linarith

/-- The equal-`α` Sabatier profile `g` is strictly increasing. -/
theorem sabatierG_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMono (sabatierG α) := by
  intro x y hxy
  unfold sabatierG
  have h1 : Real.exp (α * x) < Real.exp (α * y) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hα0)
  have h2 : Real.exp (-(1 - α) * y) < Real.exp (-(1 - α) * x) := by
    apply Real.exp_lt_exp.mpr
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    nlinarith
  linarith

/-- **Two-step LSR envelope bound.** For the equal-`α`, equal-prefactor two-step LSR
modulation with `x(t) ∈ [xmin, xmax]`, the envelope flux is bounded by the static
Sabatier top at the effective overpotential `u_eff = u + β A_x`,
`A_x = (xmax - xmin) / 2`. -/
theorem dauenhauer_two_step_lsr_envelope_bound (A0 α β u xmin xmax : ℝ)
    (hA0 : 0 < A0) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hu : 0 < u)
    (hx : xmin ≤ xmax) :
    unicyclicNetFlux (twoStepKp A0 α β u xmin xmax) (twoStepKm A0 α β u xmin xmax) ≤
      A0 / 2 * sabatierG α (u + β * ((xmax - xmin) / 2)) := by
  rw [dauenhauer_two_step_lsr_closed_form A0 α β u xmin xmax hA0 hα0 hα1 hx]
  set s := β * (xmax - xmin) with hs
  set xc := (xmin + xmax) / 2 with hxc
  set p := Real.exp (α * u) with hp_def
  set q := Real.exp (-(1 - α) * u) with hq_def
  set P := p * Real.exp (α * s / 2) with hP
  set Q := q * Real.exp (-(1 - α) * s / 2) with hQ
  have hPpos : 0 < P := by rw [hP]; positivity
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hcoshA : 1 ≤ Real.cosh (β * α * xc) := Real.one_le_cosh _
  have hcoshB : 1 ≤ Real.cosh (β * (1 - α) * xc) := Real.one_le_cosh _
  have hP_eq : P = Real.exp (α * (u + β * ((xmax - xmin) / 2))) := by
    rw [hP, hp_def, ← Real.exp_add]
    congr 1
    dsimp [s]; ring
  have hQ_eq : Q = Real.exp (-(1 - α) * (u + β * ((xmax - xmin) / 2))) := by
    rw [hQ, hq_def, ← Real.exp_add]
    congr 1
    dsimp [s]; ring
  have hPgtQ : Q < P := by
    rw [hP_eq, hQ_eq]
    apply Real.exp_lt_exp.mpr
    have hAx : 0 ≤ β * ((xmax - xmin) / 2) := by
      apply mul_nonneg hβ.le
      apply div_nonneg (sub_nonneg.mpr hx)
      norm_num
    have hu' : 0 < u + β * ((xmax - xmin) / 2) := by linarith
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    nlinarith
  have hnum : p ^ 2 * Real.exp (α * s) - q ^ 2 * Real.exp (-(1 - α) * s) = P ^ 2 - Q ^ 2 := by
    have hP2 : P ^ 2 = p ^ 2 * Real.exp (α * s) := by
      rw [hP, mul_pow]
      have hsqexp : Real.exp (α * s / 2) ^ 2 = Real.exp (α * s) := by
        rw [sq, ← Real.exp_add, show α * s / 2 + α * s / 2 = α * s by ring]
      rw [hsqexp]
    have hQ2 : Q ^ 2 = q ^ 2 * Real.exp (-(1 - α) * s) := by
      rw [hQ, mul_pow]
      have hsqexp : Real.exp (-(1 - α) * s / 2) ^ 2 = Real.exp (-(1 - α) * s) := by
        rw [sq, ← Real.exp_add, show -(1 - α) * s / 2 + -(1 - α) * s / 2 = -(1 - α) * s by ring]
      rw [hsqexp]
    rw [← hP2, ← hQ2]
  have hRHS : A0 / 2 * sabatierG α (u + β * ((xmax - xmin) / 2)) =
      A0 * (P ^ 2 - Q ^ 2) / (2 * (P + Q)) := by
    unfold sabatierG
    rw [hP_eq, hQ_eq]
    have hPQ : 0 < P + Q := by linarith
    field_simp [hPQ.ne']
    ring
  rw [hnum, hRHS]
  have hdenpos : 0 < 2 * (P + Q) := by linarith
  have hden_le : 2 * (P + Q) ≤
      2 * (P * Real.cosh (β * α * xc) + Q * Real.cosh (β * (1 - α) * xc)) := by
    have h1 := mul_le_mul_of_nonneg_left hcoshA hPpos.le
    have h2 := mul_le_mul_of_nonneg_left hcoshB hQpos.le
    linarith
  apply div_le_div_of_nonneg_left _ hdenpos hden_le
  have hPQpos : 0 < P + Q := by linarith
  have hPQ : 0 < P - Q := by linarith
  have hsq : 0 < P ^ 2 - Q ^ 2 := by nlinarith
  exact mul_nonneg hA0.le hsq.le

/-- **Maximum amplification bound** for two-step LSR binding-energy modulation:
relative to the static volcano top `(A0/2) g(u)` at the same overpotential `u`, the
envelope flux is amplified by at most `g(u + β A_x) / g(u)`. -/
theorem dauenhauer_two_step_lsr_amplification (A0 α β u xmin xmax : ℝ)
    (hA0 : 0 < A0) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hu : 0 < u)
    (hx : xmin ≤ xmax) :
    unicyclicNetFlux (twoStepKp A0 α β u xmin xmax) (twoStepKm A0 α β u xmin xmax) /
        (A0 / 2 * sabatierG α u) ≤
      sabatierG α (u + β * ((xmax - xmin) / 2)) / sabatierG α u := by
  have hg := sabatierG_pos hα0 hα1 hu
  have hbound := dauenhauer_two_step_lsr_envelope_bound A0 α β u xmin xmax hA0 hα0 hα1 hβ hu hx
  have hpos : 0 < A0 / 2 * sabatierG α u := mul_pos (by positivity) hg
  calc unicyclicNetFlux (twoStepKp A0 α β u xmin xmax) (twoStepKm A0 α β u xmin xmax) /
        (A0 / 2 * sabatierG α u)
      ≤ (A0 / 2 * sabatierG α (u + β * ((xmax - xmin) / 2))) / (A0 / 2 * sabatierG α u) :=
        div_le_div_of_nonneg_right hbound hpos.le
    _ = sabatierG α (u + β * ((xmax - xmin) / 2)) / sabatierG α u := by
        field_simp [hpos.ne', hA0.ne']

/-! ## §7. Static-realizability No-Go and LSR mixed signs -/

/-- Sum of one-dimensional LSR slopes is zero: `∑ i, (γ (i+1) - γ i) = 0`. -/
theorem lsr_sum_delta_eq_zero {m : ℕ} [NeZero m] (γ : Fin m → ℝ) :
    ∑ i, (γ (i + 1) - γ i) = 0 := by
  simp only [Finset.sum_sub_distrib, add_comm _ (1 : Fin m)]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addLeft (1 : Fin m)) γ)

/-- If every one-dimensional LSR slope is nonnegative, all slopes vanish. -/
theorem lsr_delta_eq_zero_of_nonneg {m : ℕ} [NeZero m] (γ : Fin m → ℝ)
    (h : ∀ i, 0 ≤ γ (i + 1) - γ i) : ∀ i, γ (i + 1) - γ i = 0 := by
  have hsum := lsr_sum_delta_eq_zero γ
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hsum
  exact fun i => hz i (Finset.mem_univ i)

/-- If every one-dimensional LSR slope is nonpositive, all slopes vanish. -/
theorem lsr_delta_eq_zero_of_nonpos {m : ℕ} [NeZero m] (γ : Fin m → ℝ)
    (h : ∀ i, γ (i + 1) - γ i ≤ 0) : ∀ i, γ (i + 1) - γ i = 0 := by
  have h' : ∀ i, 0 ≤ -(γ (i + 1) - γ i) := fun i => neg_nonneg.mpr (h i)
  have hsum : ∑ i, -(γ (i + 1) - γ i) = 0 := by
    rw [Finset.sum_neg_distrib, lsr_sum_delta_eq_zero γ, neg_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h' i)).mp hsum
  exact fun i => by have := hz i (Finset.mem_univ i); linarith

/-- Any nonconstant one-dimensional LSR modulation `γ` has mixed-sign slopes:
some slope is negative and some slope is positive. -/
theorem lsr_mixed_sign_of_ne_zero {m : ℕ} [NeZero m] (γ : Fin m → ℝ)
    (h : ∃ i, γ (i + 1) - γ i ≠ 0) :
    ∃ i j, γ (i + 1) - γ i < 0 ∧ 0 < γ (j + 1) - γ j := by
  have hsum := lsr_sum_delta_eq_zero γ
  have hnotnonneg : ¬ ∀ i, 0 ≤ γ (i + 1) - γ i := by
    intro hn
    obtain ⟨i, hi⟩ := h
    exact hi (lsr_delta_eq_zero_of_nonneg γ hn i)
  have hnotnonpos : ¬ ∀ i, γ (i + 1) - γ i ≤ 0 := by
    intro hn
    obtain ⟨i, hi⟩ := h
    exact hi (lsr_delta_eq_zero_of_nonpos γ hn i)
  push Not at hnotnonneg hnotnonpos
  obtain ⟨i, hi⟩ := hnotnonneg
  obtain ⟨j, hj⟩ := hnotnonpos
  exact ⟨i, j, hi, hj⟩

/-- **Static-realizability No-Go.** If a single allowed configuration `Gstar`
realizes all edge minima `ΔG_i^{min} = Gstar (i+1) - Gstar i`, then the envelope
bound of Corollary 2 collapses to the static flux at `Gstar`: any periodic
binding-energy modulation is bounded by the static system at `Gstar`. -/
theorem static_realizable_nogo {m : ℕ} [NeZero m]
    (α ν Ea n : Fin m → ℝ) (β u : ℝ) (hβ : 0 < β) (hν : ∀ i, 0 < ν i)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (hn : ∀ i, 0 ≤ n i)
    (dGmin Gstar : Fin m → ℝ) (hreal : ∀ i, dGmin i = Gstar (i + 1) - Gstar i)
    {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤
      bepFwd (ν i) (Ea i) (α i) β (dGmin i) u (n i) * μ i -
      bepRev (ν i) (Ea i) (α i) β (dGmin i) u (n i) * μ (i + 1)) :
    J ≤ unicyclicNetFlux
      (fun i => bepFwd (ν i) (Ea i) (α i) β (Gstar (i + 1) - Gstar i) u (n i))
      (fun i => bepRev (ν i) (Ea i) (α i) β (Gstar (i + 1) - Gstar i) u (n i)) := by
  have h := bindingEnergy_envelope_bound α ν Ea n β u hβ hν hα hn dGmin hμ0 hsum hJ
  simpa only [hreal] using h

/-! ## §6b. Bridge to the native two-step catalytic-cycle turnover frequency -/

/-- A two-state unicyclic flux is the native upstream
`Chemlib.SurfaceAndCatalysis.CatalyticCycle.tof`. -/
theorem unicyclicNetFlux_fin_two_eq_tof (a b c d : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    unicyclicNetFlux (fun i : Fin 2 => if i = 0 then a else c)
      (fun i : Fin 2 => if i = 0 then b else d) =
      Chemlib.SurfaceAndCatalysis.CatalyticCycle.tof a b c d := by
  let kp : Fin 2 → ℝ := fun i => if i = 0 then a else c
  let km : Fin 2 → ℝ := fun i => if i = 0 then b else d
  have hkp0 : kp 0 = a := by simp [kp]
  have hkp1 : kp 1 = c := by simp [kp, show (1 : Fin 2) ≠ 0 by decide]
  have hkm0 : km 0 = b := by simp [km]
  have hkm1 : km 1 = d := by simp [km, show (1 : Fin 2) ≠ 0 by decide]
  have hterm00 : christiansenTerm kp km 0 0 = a⁻¹ := by
    unfold christiansenTerm
    rw [show cyclicDist (0 : Fin 2) 0 = 0 by decide]
    simp [hkp0]
  have hterm10 : christiansenTerm kp km 1 0 = c⁻¹ * (b / a) := by
    unfold christiansenTerm
    rw [show cyclicDist (0 : Fin 2) 1 = 1 by decide, Fin.prod_univ_one]
    simp [hkp0, hkp1, hkm0]
  have hterm01 : christiansenTerm kp km 0 1 = a⁻¹ * (d / c) := by
    unfold christiansenTerm
    rw [show cyclicDist (1 : Fin 2) 0 = 1 by decide, Fin.prod_univ_one]
    simp [hkp0, hkp1, hkm1]
  have hterm11 : christiansenTerm kp km 1 1 = c⁻¹ := by
    unfold christiansenTerm
    rw [show cyclicDist (1 : Fin 2) 1 = 0 by decide]
    simp [hkp1]
  have hden : christiansenDenom kp km = (a + c + b + d) / (a * c) := by
    unfold christiansenDenom christiansenWeight
    simp only [Fin.sum_univ_two, hterm00, hterm10, hterm01, hterm11]
    field_simp [ha.ne', hc.ne']
    ring
  have hprod : (∏ r : Fin 2, km r / kp r) = (b / a) * (d / c) := by
    rw [Fin.prod_univ_two]
    simp [hkp0, hkp1, hkm0, hkm1]
  have hsum : a + c + b + d ≠ 0 := by
    have : 0 < a + c := add_pos ha hc
    linarith
  unfold unicyclicNetFlux Chemlib.SurfaceAndCatalysis.CatalyticCycle.tof
    Chemlib.SurfaceAndCatalysis.CatalyticCycle.rateSum
  rw [hden, hprod]
  field_simp [ha.ne', hc.ne', hsum]
  ring

/-- The two-step Sabatier volcano of
`FormalChem.SurfaceAndCatalysis.SabatierOptimum` is the two-state unicyclic flux
with irreversible steps. -/
theorem sabatierOptimum_tof_eq_unicyclicNetFlux
    (M : FormalChem.SurfaceAndCatalysis.SabatierOptimum.ModelAssumptions) (x : ℝ) :
    FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof M x =
      unicyclicNetFlux
        (fun i : Fin 2 => if i = 0 then
            FormalChem.SurfaceAndCatalysis.SabatierOptimum.rateOne M x
          else FormalChem.SurfaceAndCatalysis.SabatierOptimum.rateTwo M x)
        (fun _ : Fin 2 => 0) := by
  have h1 : 0 < FormalChem.SurfaceAndCatalysis.SabatierOptimum.rateOne M x :=
    Chemlib.Kinetics.ArrheniusLaw.arrhenius_pos M.A₁_pos
  have h2 : 0 < FormalChem.SurfaceAndCatalysis.SabatierOptimum.rateTwo M x :=
    Chemlib.Kinetics.ArrheniusLaw.arrhenius_pos M.A₂_pos
  have h := unicyclicNetFlux_fin_two_eq_tof
    (FormalChem.SurfaceAndCatalysis.SabatierOptimum.rateOne M x) 0
    (FormalChem.SurfaceAndCatalysis.SabatierOptimum.rateTwo M x) 0 h1 h2 (le_refl 0) (le_refl 0)
  unfold FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof
  rw [← h]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [hi]

end
end FormalChemResearch.ElectrocatalysisLimits
