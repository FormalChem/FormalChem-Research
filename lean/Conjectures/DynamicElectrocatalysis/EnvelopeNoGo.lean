/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Dynamic / pulsed electrocatalysis: Universal Dynamic Envelope Bound (Theorem U),
sign-propagation Lemma L, pure-potential pulsing No-Go (Corollary 1),
Dauenhauer binding-energy-modulation envelope bounds (Corollary 2), the two-step
LSR closed form, and the static-realizability No-Go.

All statements are conditional theorems on an occupation measure / finite-phase
periodic orbit satisfying the pointwise rate envelope; no ODE existence theory
is assumed. The locked `ElectrocatalysisGlobalLimits` modules are imported read-only.
-/
import Conjectures.DynamicElectrocatalysis.Defs
import Conjectures.ElectrocatalysisGlobalLimits.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

namespace Conjectures.DynamicElectrocatalysis

open scoped BigOperators Fin.NatCast
open Chemlib.Electrochemistry
open Conjectures.ElectrocatalysisGlobalLimits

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
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ Kp i * μ i - Km i * μ (i + 1)) :
    J ≤ unicyclicNetFlux Kp Km := by
  obtain ⟨-, hθsum, hθflux, -⟩ := unicyclic_steady_exists_unique hp hm
  set θ := unicyclicSteady Kp Km
  set Jstar := unicyclicNetFlux Kp Km
  by_contra hlt
  push_neg at hlt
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

private theorem christiansenTerm_smul {m : ℕ} [NeZero m] (kp km : Fin m → ℝ) (c : ℝ)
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
    {ηmax : ℝ} (hn : ∀ i, p.n i = 1) (hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1)
    (hη : 0 < ηmax) {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax := by
  have h := universal_dynamic_envelope_bound (p.kFwd_pos ηmax) (p.kRev_pos ηmax) hμ0 hsum hJ
  simpa only [UnicyclicECatParams.flux] using h

/-- Orbit form of Corollary 1: a finite-phase periodic orbit dominated by the
endpoint envelope at `η_max` cannot exceed the static flux at `η_max`. -/
theorem pure_potential_pulse_finiteOrbit_nogo {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {ηmax : ℝ} (hη : 0 < ηmax)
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
  exact Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling p hn hαeq hη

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
  exact Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling p hm hn hα hη

/-! ## §5. Corollary 2: binding-energy modulation envelope bounds -/

theorem bepFwd_pos {ν Ea α β dG u n : ℝ} (hν : 0 < ν) :
    0 < bepFwd ν Ea α β dG u n :=
  mul_pos (mul_pos hν (Real.exp_pos _)) (Real.exp_pos _)

theorem bepRev_pos {ν Ea α β dG u n : ℝ} (hν : 0 < ν) :
    0 < bepRev ν Ea α β dG u n :=
  mul_pos (mul_pos hν (Real.exp_pos _)) (Real.exp_pos _)

/-- Forward BEP rate is nonincreasing in `ΔG` when `α ≥ 0`. -/
theorem bepFwd_le_of_dG_ge (ν Ea α β dG dGmin u n : ℝ) (hν : 0 ≤ ν) (hβ : 0 < β)
    (hα : 0 ≤ α) (h : dGmin ≤ dG) :
    bepFwd ν Ea α β dG u n ≤ bepFwd ν Ea α β dGmin u n := by
  unfold bepFwd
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
  unfold bepRev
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
    (α ν Ea n : Fin m → ℝ) (β u : ℝ) (hβ : 0 < β) (hν : ∀ i, 0 < ν i)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (hn : ∀ i, 0 ≤ n i)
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
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (hn : ∀ i, 0 ≤ n i)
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
    (hA0 : 0 < A0) (hα0 : 0 < α) (hα1 : α < 1) (hx : xmin ≤ xmax) :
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
theorem sabatierG_pos {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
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
  push_neg at hnotnonneg hnotnonpos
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

/-! ## §8. Continuous-time `C¹` periodic orbits -/

namespace ContinuousPeriodicOrbit

variable {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}

/-- Conservation of the circulation law integrated over one period: the cycle-averaged
edge fluxes on adjacent edges coincide, `avgFlux (i - 1) = avgFlux i`. -/
theorem avgFlux_sub_adjacent (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    O.avgFlux (i - 1) = O.avgFlux i := by
  let f' : ℝ → ℝ := fun t => edgeFlux (O.kp t) (O.km t) (O.θ t) (i - 1) -
    edgeFlux (O.kp t) (O.km t) (O.θ t) i
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) O.T,
      HasDerivAt (fun s => O.θ s i) (f' t) t := by
    intro t ht
    rw [Set.uIcc_of_le O.T_pos.le] at ht
    exact O.deriv t ht i
  have hdiff : ∀ x ∈ Set.uIcc (0 : ℝ) O.T,
      DifferentiableAt ℝ (fun s => O.θ s i) x :=
    fun x hx => (hderiv x hx).differentiableAt
  have hsub : Set.uIoc (0 : ℝ) O.T ⊆ Set.uIcc (0 : ℝ) O.T := by
    rw [Set.uIoc_of_le O.T_pos.le, Set.uIcc_of_le O.T_pos.le]
    exact Set.Ioc_subset_Icc_self
  have hint_deriv : IntervalIntegrable (_root_.deriv (fun s => O.θ s i)) MeasureTheory.volume 0 O.T :=
    ((O.flux_integrable (i - 1)).sub (O.flux_integrable i)).congr (fun x hx =>
      (hderiv x (hsub hx)).deriv.symm)
  have hFTC := intervalIntegral.integral_deriv_eq_sub hdiff hint_deriv
  have hcongr_deriv :
      (∫ y in (0 : ℝ)..O.T, _root_.deriv (fun s => O.θ s i) y) =
        ∫ y in (0 : ℝ)..O.T, f' y := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact (hderiv x hx).deriv
  rw [hcongr_deriv, O.periodic i, sub_self] at hFTC
  have hsplit :
      (∫ t in (0 : ℝ)..O.T, f' t) =
        (∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) (i - 1)) -
          ∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) i :=
    intervalIntegral.integral_sub (O.flux_integrable (i - 1)) (O.flux_integrable i)
  have hzero :
      (∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) (i - 1)) -
          ∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) i = 0 := by
    rw [← hsplit, hFTC]
  have heq :
      (∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) (i - 1)) =
        ∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) i :=
    sub_eq_zero.mp hzero
  unfold avgFlux
  rw [heq]

/-- All cycle-averaged edge fluxes equal the edge-0 average. -/
theorem avgFlux_eq_zero (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    O.avgFlux i = O.avgFlux 0 := by
  have hsucc : ∀ j : Fin m, O.avgFlux j = O.avgFlux (j + 1) := fun j => by
    have h := O.avgFlux_sub_adjacent (j + 1)
    simpa using h
  have hval : ∀ n : ℕ, ∀ hn : n < m, O.avgFlux ⟨n, hn⟩ = O.avgFlux 0 := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
      intro hn
      have hn' : n < m := Nat.lt_of_succ_lt hn
      have h := hsucc ⟨n, hn'⟩
      have hcast : (⟨n, hn'⟩ : Fin m) + 1 = ⟨n + 1, hn⟩ := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt hn]
      rw [hcast] at h
      rw [← h, ih hn']
  exact hval i.val i.isLt

/-- The cycle-averaged occupation measure is nonnegative. -/
theorem meanOcc_nonneg (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    0 ≤ O.meanOcc i := by
  unfold meanOcc
  refine mul_nonneg (inv_nonneg.mpr O.T_pos.le) ?_
  exact intervalIntegral.integral_nonneg O.T_pos.le (fun t ht => O.nonneg t ht i)

/-- The cycle-averaged occupation measure sums to one. -/
theorem meanOcc_sum (O : ContinuousPeriodicOrbit Kp Km) : ∑ i, O.meanOcc i = 1 := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun t => O.θ t i) MeasureTheory.volume 0 O.T :=
    fun i _ => O.θ_integrable i
  have hsumint :
      (∫ t in (0 : ℝ)..O.T, (∑ i, O.θ t i)) =
        ∑ i, ∫ t in (0 : ℝ)..O.T, O.θ t i := by
    simpa using intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun i t => O.θ t i)
      hint
  have hcongr : (∫ t in (0 : ℝ)..O.T, (∑ i, O.θ t i)) =
      ∫ t in (0 : ℝ)..O.T, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le O.T_pos.le] at ht
    exact O.sum_eq_one t ht
  rw [hcongr, intervalIntegral.integral_const] at hsumint
  simp only [smul_eq_mul, sub_zero, mul_one] at hsumint
  unfold meanOcc
  rw [← Finset.mul_sum, ← hsumint, inv_mul_cancel₀ O.T_pos.ne']

/-- The cycle-averaged flux is dominated by the envelope flux of the cycle-averaged
occupation measure. -/
theorem avgFlux_le_envelope (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    O.avgFlux 0 ≤ Kp i * O.meanOcc i - Km i * O.meanOcc (i + 1) := by
  have henv_int : IntervalIntegrable
      (fun t => Kp i * O.θ t i - Km i * O.θ t (i + 1)) MeasureTheory.volume 0 O.T :=
    ((O.θ_integrable i).const_mul (Kp i)).sub ((O.θ_integrable (i + 1)).const_mul (Km i))
  have hRHS : Kp i * O.meanOcc i - Km i * O.meanOcc (i + 1) =
      O.T⁻¹ * ∫ t in (0 : ℝ)..O.T, (Kp i * O.θ t i - Km i * O.θ t (i + 1)) := by
    unfold meanOcc
    rw [intervalIntegral.integral_sub ((O.θ_integrable i).const_mul (Kp i))
      ((O.θ_integrable (i + 1)).const_mul (Km i)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hRHS, ← O.avgFlux_eq_zero i]
  unfold avgFlux
  have hmono :
      (∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) i) ≤
        ∫ t in (0 : ℝ)..O.T, (Kp i * O.θ t i - Km i * O.θ t (i + 1)) := by
    apply intervalIntegral.integral_mono_on O.T_pos.le (O.flux_integrable i) henv_int
    intro t ht
    unfold edgeFlux
    have h1 : O.kp t i * O.θ t i ≤ Kp i * O.θ t i :=
      mul_le_mul_of_nonneg_right (O.kp_le t ht i) (O.nonneg t ht i)
    have h2 : Km i * O.θ t (i + 1) ≤ O.km t i * O.θ t (i + 1) :=
      mul_le_mul_of_nonneg_right (O.km_ge t ht i) (O.nonneg t ht (i + 1))
    linarith
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr O.T_pos.le)

/-- A continuous periodic orbit induces a `PeriodicOccupation` with mean occupation
`O.meanOcc` and cycle-averaged flux `O.avgFlux 0`. -/
theorem toPeriodicOccupation (O : ContinuousPeriodicOrbit Kp Km) :
    PeriodicOccupation Kp Km O.meanOcc (O.avgFlux 0) where
  nonneg i := O.meanOcc_nonneg i
  sum_eq_one := O.meanOcc_sum
  flux_le i := O.avgFlux_le_envelope i

end ContinuousPeriodicOrbit

/-- **Continuous-time Universal Dynamic Envelope Bound.** The cycle-averaged flux of
any continuous-time `C¹` periodic solution of the chemical master equation, with
pointwise rates dominated by the envelope `(Kp, Km)`, cannot exceed the static
envelope flux `unicyclicNetFlux Kp Km`. -/
theorem continuousPeriodicOrbit_envelope_bound {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}
    (hp : ∀ i, 0 < Kp i) (hm : ∀ i, 0 < Km i)
    (O : ContinuousPeriodicOrbit Kp Km) :
    O.avgFlux 0 ≤ unicyclicNetFlux Kp Km :=
  envelope_bound_of_periodicOccupation hp hm O.toPeriodicOccupation

/-- Every edge of a continuous periodic orbit has the same cycle-averaged flux, so the
bound holds edgewise. -/
theorem continuousPeriodicOrbit_envelope_bound_apply {m : ℕ} [NeZero m]
    {Kp Km : Fin m → ℝ} (hp : ∀ i, 0 < Kp i) (hm : ∀ i, 0 < Km i)
    (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    O.avgFlux i ≤ unicyclicNetFlux Kp Km := by
  rw [O.avgFlux_eq_zero i]
  exact continuousPeriodicOrbit_envelope_bound hp hm O


/-! ## §9. General nonnegative step electron counts -/


/-! ## General electron counts -/

private theorem cycleLength_pos {m : ℕ} [NeZero m] : 0 < (m : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))

theorem kFwd_mono_eta_of_nonneg {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i)
    {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) (i : Fin m) :
    p.kFwd η₁ i ≤ p.kFwd η₂ i := by
  unfold UnicyclicECatParams.kFwd bvForward
  apply mul_le_mul_of_nonneg_left _ (p.k0Fwd_pos i).le
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ p.α i * (p.n i * p.f) :=
    mul_nonneg (hα i) (mul_nonneg (hn i) p.f_pos.le)
  exact mul_le_mul_of_nonneg_left h hcoef

theorem kRev_anti_eta_of_nonneg {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, p.α i ≤ 1)
    {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) (i : Fin m) :
    p.kRev η₂ i ≤ p.kRev η₁ i := by
  unfold UnicyclicECatParams.kRev bvReverse
  apply mul_le_mul_of_nonneg_left _ (p.k0Rev_pos i).le
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ (1 - p.α i) * (p.n i * p.f) :=
    mul_nonneg (sub_nonneg.mpr (hα i)) (mul_nonneg (hn i) p.f_pos.le)
  have h' : (1 - p.α i) * (p.n i * p.f) * η₁ ≤ (1 - p.α i) * (p.n i * p.f) * η₂ :=
    mul_le_mul_of_nonneg_left h hcoef
  nlinarith

/-- General nonnegative-step pure-potential pulsing No-Go (no `n_i = 1` restriction). -/
theorem pure_potential_pulsing_nogo_general_n {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {ηmax : ℝ}
    (hn : ∀ i, 0 ≤ p.n i) (hntot : 0 < ∑ i, p.n i)
    (hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1) (hη : 0 < ηmax)
    {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax := by
  have h := universal_dynamic_envelope_bound (p.kFwd_pos ηmax) (p.kRev_pos ηmax) hμ0 hsum hJ
  simpa only [UnicyclicECatParams.flux] using h

/-- Continuous-time pure-potential pulsing No-Go for arbitrary nonnegative step
electron counts and an arbitrary overpotential waveform `η : ℝ → ℝ` bounded on
`[0, T]` by `[ηmin, ηmax]` (no regularity or periodicity of `η` is needed beyond
integrability of the resulting edge fluxes). -/
theorem continuous_pure_potential_pulsing_nogo {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {ηmin ηmax : ℝ} (hη : 0 < ηmax)
    (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1)
    {T : ℝ} (hT : 0 < T) {η : ℝ → ℝ} {θ : ℝ → Fin m → ℝ}
    (hη_range : ∀ t ∈ Set.Icc (0 : ℝ) T, ηmin ≤ η t ∧ η t ≤ ηmax)
    (hper : ∀ i, θ T i = θ 0 i)
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, 0 ≤ θ t i)
    (hsum : ∀ t ∈ Set.Icc (0 : ℝ) T, ∑ i, θ t i = 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i,
      HasDerivAt (fun s => θ s i)
        (edgeFlux (p.kFwd (η t)) (p.kRev (η t)) (θ t) (i - 1) -
         edgeFlux (p.kFwd (η t)) (p.kRev (η t)) (θ t) i) t)
    (hθint : ∀ i, IntervalIntegrable (fun t => θ t i) MeasureTheory.volume 0 T)
    (hfluxint : ∀ i, IntervalIntegrable
      (fun t => edgeFlux (p.kFwd (η t)) (p.kRev (η t)) (θ t) i) MeasureTheory.volume 0 T) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, edgeFlux (p.kFwd (η t)) (p.kRev (η t)) (θ t) 0 ≤
      p.flux ηmax := by
  let O : ContinuousPeriodicOrbit (p.kFwd ηmax) (p.kRev ηmax) :=
    { T := T
      T_pos := hT
      θ := θ
      kp := fun t => p.kFwd (η t)
      km := fun t => p.kRev (η t)
      periodic := hper
      nonneg := hnonneg
      sum_eq_one := hsum
      kp_le := fun t ht i =>
        kFwd_mono_eta_of_nonneg p hn (fun j => (hα j).1) (hη_range t ht).2 i
      km_ge := fun t ht i =>
        kRev_anti_eta_of_nonneg p hn (fun j => (hα j).2) (hη_range t ht).2 i
      deriv := hderiv
      θ_integrable := hθint
      flux_integrable := hfluxint }
  have h := continuousPeriodicOrbit_envelope_bound (p.kFwd_pos ηmax) (p.kRev_pos ηmax) O
  simpa only [ContinuousPeriodicOrbit.avgFlux, UnicyclicECatParams.flux] using h

/-! ### General-n Sabatier ceiling -/

def sabatierMeanExpGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ) : ℝ :=
  -(∑ i, Real.log (p.ν i)) / (m : ℝ) + p.β * p.meanEa -
    α * (p.nTotal / (m : ℝ)) * p.f * η

def sabatierDenomGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ) : ℝ :=
  (∑ d : Fin m, Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η) ^ d.val) *
    ((m : ℝ) * Real.exp (sabatierMeanExpGen p α η))

def sabatierCeilingGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ) : ℝ :=
  sabatierPrefactor p * Real.exp (α * (p.nTotal / (m : ℝ)) * p.f * η) *
    (1 - Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η))

theorem sabatierCeilingGen_of_n_eq_one {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, p.n i = 1) (α η : ℝ) :
    sabatierCeilingGen p α η = p.sabatierCeiling α η := by
  have htot : p.nTotal = (m : ℝ) := by simp [UnicyclicECatParams.nTotal, hn]
  have hm : (m : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [sabatierCeilingGen, htot, div_self hm, sabatierCeiling_eq_prefactor_mul]
  simp only [mul_one, neg_mul, one_mul, neg_one_mul]

def diagonalExponentGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ)
    (d i : Fin m) : ℝ :=
  -Real.log (p.ν i) + p.β * (p.Ea i + p.G0 i - p.G0 (i - d) + α * p.dG0 i) -
    (p.cumElec (i - d) i + α * p.n i) * p.f * η

theorem sum_cumElec_sub {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (d : Fin m) :
    (∑ i : Fin m, p.cumElec (i - d) i) = (d.val : ℝ) * p.nTotal := by
  unfold UnicyclicECatParams.cumElec UnicyclicECatParams.nTotal
  have hinner : ∀ i : Fin m,
      (∑ r : Fin (cyclicDist (i - d) i), p.n (i - d + (r.val : Fin m))) =
      ∑ r : Fin d.val, p.n (i - d + (r.val : Fin m)) := by
    intro i
    refine Fintype.sum_equiv (finCongr (cyclicDist_sub i d)) _ _ ?_
    intro r
    simp [finCongr]
  simp only [hinner]
  rw [show (∑ i : Fin m, ∑ r : Fin d.val, p.n (i - d + (r.val : Fin m))) =
        ∑ r : Fin d.val, ∑ i : Fin m, p.n (i - d + (r.val : Fin m)) from Finset.sum_comm]
  have hshift : ∀ r : Fin d.val,
      (∑ i : Fin m, p.n (i - d + (r.val : Fin m))) = ∑ i, p.n i := by
    intro r
    let c : Fin m := (r.val : Fin m) - d
    have hfun : (fun i : Fin m => p.n (i - d + (r.val : Fin m))) = fun i => p.n (i + c) := by
      funext i; congr 1; simp [c]; abel
    rw [hfun]
    exact Equiv.sum_comp (Equiv.addRight c) p.n
  simp only [hshift]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem diagonalExponentGen_mean {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (α η : ℝ) (d : Fin m) :
    (∑ i, diagonalExponentGen p α η d i) / (m : ℝ) =
      sabatierMeanExpGen p α η -
        ((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η := by
  have hshift : (∑ i : Fin m, p.G0 (i - d)) = ∑ i, p.G0 i :=
    (Equiv.sum_comp (Equiv.subRight d) p.G0)
  have hcum := sum_cumElec_sub p d
  have hm : (m : ℝ) ≠ 0 := by exact Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hsum : (∑ i, diagonalExponentGen p α η d i) =
      -(∑ i, Real.log (p.ν i)) + p.β * (∑ i, p.Ea i)
        - ((d.val : ℝ) * p.nTotal + α * p.nTotal) * p.f * η := by
    have hstep : ∀ i : Fin m, diagonalExponentGen p α η d i =
        -Real.log (p.ν i) + p.β * p.Ea i + p.β * (p.G0 i - p.G0 (i - d))
          + p.β * α * p.dG0 i - p.cumElec (i - d) i * p.f * η - α * p.n i * p.f * η := by
      intro i; simp only [diagonalExponentGen]; ring
    calc (∑ i, diagonalExponentGen p α η d i)
        = (∑ i, -Real.log (p.ν i)) + (∑ i, p.β * p.Ea i)
            + (∑ i, p.β * (p.G0 i - p.G0 (i - d))) + (∑ i, p.β * α * p.dG0 i)
            - (∑ i, p.cumElec (i - d) i * p.f * η)
            - (∑ i, α * p.n i * p.f * η) := by
          simp only [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = _ := by
          rw [Finset.sum_neg_distrib]
          rw [show (∑ i, p.β * p.Ea i) = p.β * (∑ i, p.Ea i) by rw [Finset.mul_sum]]
          rw [show (∑ i, p.β * (p.G0 i - p.G0 (i - d))) = 0 by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hshift, sub_self, mul_zero]]
          rw [show (∑ i, p.β * α * p.dG0 i) = 0 by
            rw [← Finset.mul_sum, UnicyclicECatParams.sum_dG0_eq_zero, mul_zero]]
          rw [show (∑ i, p.cumElec (i - d) i * p.f * η) = ((d.val : ℝ) * p.nTotal) * p.f * η by
            rw [← Finset.sum_mul, ← Finset.sum_mul, hcum]]
          rw [show (∑ i, α * p.n i * p.f * η) = α * p.nTotal * p.f * η by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
            rfl]
          ring
  rw [hsum]
  unfold sabatierMeanExpGen UnicyclicECatParams.meanEa UnicyclicECatParams.nTotal
  field_simp [hm]
  ring

theorem denom_eq_diagonals_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ} (hα : ∀ i, p.α i = α) :
    p.denom η = ∑ d : Fin m, ∑ i : Fin m, Real.exp (diagonalExponentGen p α η d i) := by
  rw [p.denom_eq_sum_exp, sum_diagonal]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [UnicyclicECatParams.slopeX, UnicyclicECatParams.logTerm0, hα, diagonalExponentGen,
    UnicyclicECatParams.dG0]
  ring

theorem sabatierDenomGen_pos {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ) :
    0 < sabatierDenomGen p α η := by
  unfold sabatierDenomGen
  exact mul_pos
    (Finset.sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _) Finset.univ_nonempty)
    (mul_pos cycleLength_pos (Real.exp_pos _))

private theorem geom_sum_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) {η : ℝ}
    (hη : 0 < η) :
    (∑ d : Fin m, Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η) ^ d.val) =
      (1 - Real.exp (-p.nTotal * p.f * η)) /
        (1 - Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η)) := by
  set nbar := p.nTotal / (m : ℝ) with hnbar
  have hmpos : 0 < (m : ℝ) := cycleLength_pos
  have hnbar_pos : 0 < nbar := div_pos p.n_total_pos hmpos
  have hq : 0 < 1 - Real.exp (-nbar * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -(p.nTotal / (m : ℝ)) * p.f * η < 0 := by
      rw [show -(p.nTotal / (m : ℝ)) * p.f * η =
        -(p.nTotal / (m : ℝ) * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos hnbar_pos p.f_pos) hη)
    exact hneg
  rw [← Finset.sum_range, eq_div_iff hq.ne', geom_sum_mul_neg, ← Real.exp_nat_mul]
  congr 1
  have hnm : (m : ℝ) * nbar = p.nTotal := by rw [hnbar]; field_simp [hmpos.ne']
  rw [← hnm]
  ring

theorem sabatierDenomGen_le_denom {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ} (hα : ∀ i, p.α i = α) :
    sabatierDenomGen p α η ≤ p.denom η := by
  rw [sabatierDenomGen, denom_eq_diagonals_gen p hα, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  have hj := exp_equal_weight_jensen (diagonalExponentGen p α η d)
  rw [diagonalExponentGen_mean p α η d] at hj
  have hqeq : Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η) ^ d.val =
      Real.exp (-((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hqeq]
  calc Real.exp (-((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η) *
        ((m : ℝ) * Real.exp (sabatierMeanExpGen p α η))
      = (m : ℝ) * (Real.exp (-((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η) *
          Real.exp (sabatierMeanExpGen p α η)) := by ring
    _ = (m : ℝ) * Real.exp (sabatierMeanExpGen p α η -
          ((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η) := by
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := hj

theorem sabatierCeilingGen_eq_ratio {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (α η : ℝ) (hη : 0 < η) :
    sabatierCeilingGen p α η =
      (1 - Real.exp (-p.nTotal * p.f * η)) / sabatierDenomGen p α η := by
  have hmpos : 0 < (m : ℝ) := cycleLength_pos
  have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
  have hnbar_pos : 0 < p.nTotal / (m : ℝ) := div_pos p.n_total_pos hmpos
  have hq : 0 < 1 - Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -(p.nTotal / (m : ℝ)) * p.f * η < 0 := by
      rw [show -(p.nTotal / (m : ℝ)) * p.f * η =
        -(p.nTotal / (m : ℝ) * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos hnbar_pos p.f_pos) hη)
    exact hneg
  have hdrive : 0 < 1 - Real.exp (-p.nTotal * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -p.nTotal * p.f * η < 0 := by
      rw [show -p.nTotal * p.f * η = -(p.nTotal * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos p.n_total_pos p.f_pos) hη)
    exact hneg
  have he : Real.exp (sabatierMeanExpGen p α η) =
      p.geomMeanNu⁻¹ * (Real.exp (-p.β * p.meanEa))⁻¹ *
        (Real.exp (α * (p.nTotal / (m : ℝ)) * p.f * η))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, UnicyclicECatParams.geomMeanNu, ← Real.exp_neg,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold sabatierMeanExpGen
    ring
  rw [sabatierCeilingGen, sabatierDenomGen, geom_sum_gen p hη, he]
  have hnu : 0 < p.geomMeanNu := Real.exp_pos _
  simp only [neg_mul] at hdrive hq ⊢
  unfold sabatierPrefactor
  field_simp [hmne, hdrive.ne', hq.ne', hnu.ne', (Real.exp_pos (-p.β * p.meanEa)).ne',
    (Real.exp_pos (α * (p.nTotal / (m : ℝ)) * p.f * η)).ne']

theorem sabatier_global_ceiling_general_n {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ} (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η ≤ sabatierCeilingGen p α η := by
  have hdrive : 0 < 1 - Real.exp (-p.nTotal * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -p.nTotal * p.f * η < 0 := by
      rw [show -p.nTotal * p.f * η = -(p.nTotal * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos p.n_total_pos p.f_pos) hη)
    exact hneg
  rw [p.flux_eq_exp_ratio, sabatierCeilingGen_eq_ratio p α η hη]
  exact div_le_div_of_nonneg_left hdrive.le (sabatierDenomGen_pos p α η)
    (sabatierDenomGen_le_denom p hα)

theorem pure_potential_pulsing_nogo_general_n_equal_alpha {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {α ηmax : ℝ}
    (hn : ∀ i, 0 ≤ p.n i) (hntot : 0 < ∑ i, p.n i)
    (hαeq : ∀ i, p.α i = α) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : 0 < ηmax)
    {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax ∧ J ≤ sabatierCeilingGen p α ηmax := by
  have hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1 := fun i => by
    rw [hαeq i]; exact ⟨hα0, hα1⟩
  have h1 := pure_potential_pulsing_nogo_general_n p hn hntot hα hη hμ0 hsum hJ
  refine ⟨h1, h1.trans ?_⟩
  exact sabatier_global_ceiling_general_n p hαeq hη

/-- Cumulative electron count along the reverse path from `i + 1` back to `i`:
`cumElec (i + 1) i = nTotal - n i`. -/
theorem cumElec_succ_eq {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (i : Fin m) :
    p.cumElec (i + 1) i = p.nTotal - p.n i := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hm1 : m = 1
  · subst hm1
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [UnicyclicECatParams.cumElec, UnicyclicECatParams.nTotal]
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn0 : n ≠ 0 := by intro h; apply hm1; subst h; rfl
    unfold UnicyclicECatParams.cumElec UnicyclicECatParams.nTotal
    have hdist : cyclicDist (i + 1) i = n := by
      rw [cyclicDist]
      have hsub : i - (i + 1) = (-1 : Fin (n + 1)) := by abel
      rw [hsub, Fin.coe_neg_one]
    rw [hdist]
    let f : ℕ → ℝ := fun k => p.n ((i + 1) + (k : Fin (n + 1)))
    have hrange : (∑ r : Fin n, p.n ((i + 1) + (r.val : Fin (n + 1)))) =
        ∑ k ∈ Finset.range n, f k := Fin.sum_univ_eq_sum_range f n
    rw [hrange]
    have htotal : (∑ k ∈ Finset.range (n + 1), f k) = ∑ x, p.n x := by
      rw [Finset.sum_range]
      have hfun : (fun x : Fin (n + 1) => f (x : ℕ)) =
          fun x : Fin (n + 1) => p.n ((i + 1) + x) := by
        funext x
        simp [f]
      rw [hfun]
      exact Equiv.sum_comp (Equiv.addLeft (i + 1)) p.n
    rw [Finset.sum_range_succ] at htotal
    have hlast : f n = p.n i := by
      dsimp [f]
      congr 1
      have h : (n : Fin (n + 1)) = (-1 : Fin (n + 1)) := by
        ext
        rw [Fin.coe_neg_one]
        simp
      rw [h]
      abel
    rw [hlast] at htotal
    linarith

/-! ### General-n heterogeneous-α harmonic ceiling -/

def maxElectronNumber {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p.n

def minElectronNumber {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty p.n

theorem le_maxElectronNumber {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (i : Fin m) :
    p.n i ≤ maxElectronNumber p :=
  Finset.le_sup' (fun i => p.n i) (Finset.mem_univ i)

theorem minElectronNumber_le {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (i : Fin m) :
    minElectronNumber p ≤ p.n i :=
  Finset.inf'_le (fun i => p.n i) (Finset.mem_univ i)

private def harmonicMeanDyn {m : ℕ} [NeZero m] (a : Fin m → ℝ) : ℝ :=
  ((∑ i, (a i)⁻¹) / (m : ℝ))⁻¹

private def harmonicWeightDyn {m : ℕ} [NeZero m] (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  harmonicMeanDyn a / ((m : ℝ) * a i)

private def hetPrefactorDyn {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (w : Fin m → ℝ) : ℝ :=
  Real.exp (∑ i, w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i))

private theorem harmonicWeightDyn_mul {m : ℕ} [NeZero m] (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (i : Fin m) :
    harmonicWeightDyn a i * a i = harmonicMeanDyn a / (m : ℝ) := by
  unfold harmonicWeightDyn
  rw [← div_div, div_mul_cancel₀ _ (ha i).ne']

private theorem harmonic_diagonal_le_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i) (hb : ∑ i, b i = 0) (s k η : ℝ) :
    hetPrefactorDyn p (harmonicWeightDyn a) *
        Real.exp (-(s + k * harmonicMeanDyn a) * p.f * η) ≤
      ∑ i, Real.exp (-Real.log (p.ν i) + p.β * p.Ea i + a i * b i - (s + k * a i) * p.f * η) := by
  let w := harmonicWeightDyn a
  have hm : 0 < (m : ℝ) := cycleLength_pos
  have hinv : 0 < ∑ i, (a i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty
  have hw (i : Fin m) : 0 < w i :=
    div_pos (inv_pos.mpr (div_pos hinv hm)) (mul_pos hm (ha i))
  have hmul (i : Fin m) : w i * a i = harmonicMeanDyn a / (m : ℝ) :=
    harmonicWeightDyn_mul a ha i
  have hsum : ∑ i, w i = 1 := by
    have hd (i : Fin m) : w i = (∑ j, (a j)⁻¹)⁻¹ * (a i)⁻¹ := by
      dsimp [w, harmonicWeightDyn, harmonicMeanDyn]
      field_simp [hm.ne', (ha i).ne', hinv.ne']
    simp_rw [hd]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hinv.ne']
  have henergy : ∑ i, w i * (a i * b i) = 0 := by
    simp_rw [← mul_assoc, hmul, ← Finset.mul_sum, hb, mul_zero]
  have hslope : (∑ i, w i * (s + k * a i)) = s + k * harmonicMeanDyn a := by
    have h (i : Fin m) : w i * (s + k * a i) = w i * s + k * (harmonicMeanDyn a / (m : ℝ)) := by
      rw [mul_add, mul_left_comm, hmul]
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm.ne']
  let exponent (i : Fin m) := -Real.log (w i * p.ν i) + p.β * p.Ea i + a i * b i -
    (s + k * a i) * p.f * η
  have hj := exp_weighted_jensen w exponent hw hsum
  have hleft : (∑ i, w i * exponent i) =
      (∑ i, w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i)) -
        (s + k * harmonicMeanDyn a) * p.f * η := by
    calc
      (∑ i, w i * exponent i) = ∑ i,
          (w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i) + w i * (a i * b i) -
            (w i * (s + k * a i)) * p.f * η) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [exponent]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, henergy, add_zero,
          ← Finset.sum_mul, ← Finset.sum_mul, hslope]
  rw [hleft, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul, ← neg_mul] at hj
  refine hj.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show exponent i = (-Real.log (p.ν i) + p.β * p.Ea i + a i * b i -
      (s + k * a i) * p.f * η) - Real.log (w i) by
        dsimp [exponent]
        rw [Real.log_mul (hw i).ne' (p.ν_pos i).ne']
        ring,
    Real.exp_sub, Real.exp_log (hw i), mul_div_cancel₀ _ (hw i).ne']

private theorem het_fwd_le_diagonal_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hη : 0 < η) (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 < p.α i) :
    p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) ≤
      ∑ i, Real.exp (p.logTerm0 i i - p.slopeX i i * p.f * η) := by
  have hb : ∑ i, p.β * p.dG0 i = 0 := by rw [← Finset.mul_sum, p.sum_dG0_eq_zero, mul_zero]
  have h := harmonic_diagonal_le_gen p p.α (fun i => p.β * p.dG0 i) hα hb 0
    (maxElectronNumber p) η
  have hpref : hetPrefactorDyn p (harmonicWeightDyn p.α) = p.hetPrefactorFwd := rfl
  have hharm : harmonicMeanDyn p.α = p.harmonicAlpha := rfl
  rw [hpref, hharm] at h
  have hL : p.hetPrefactorFwd * Real.exp (-(0 + maxElectronNumber p * p.harmonicAlpha) * p.f * η) =
      p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) := by
    congr 2; ring
  rw [hL] at h
  refine h.trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  apply Real.exp_le_exp.mpr
  have hactual : p.logTerm0 i i - p.slopeX i i * p.f * η =
      -Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        p.α i * p.n i * p.f * η := by
    simp only [UnicyclicECatParams.logTerm0, UnicyclicECatParams.slopeX,
      UnicyclicECatParams.cumElec_self, UnicyclicECatParams.dG0, zero_add]
    ring
  have hle : -Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        (0 + maxElectronNumber p * p.α i) * p.f * η ≤
      -Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        p.α i * p.n i * p.f * η := by
    have hnonneg : 0 ≤ (maxElectronNumber p - p.n i) * p.α i * p.f * η :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_maxElectronNumber p i))
        (hα i).le) p.f_pos.le) hη.le
    have hdiff : (-Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        p.α i * p.n i * p.f * η) -
        (-Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        (0 + maxElectronNumber p * p.α i) * p.f * η) =
        (maxElectronNumber p - p.n i) * p.α i * p.f * η := by ring
    linarith
  rw [hactual]
  exact hle

private theorem het_rev_le_diagonal_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hη : 0 < η) (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, p.α i < 1) :
    p.hetPrefactorRev *
        Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η) ≤
      ∑ i, Real.exp (p.logTerm0 i (i + 1) - p.slopeX i (i + 1) * p.f * η) := by
  have ha : ∀ i, 0 < 1 - p.α i := fun i => sub_pos.mpr (hα i)
  have hb : ∑ i, -p.β * p.dG0 i = 0 := by rw [← Finset.mul_sum, p.sum_dG0_eq_zero, mul_zero]
  have h := harmonic_diagonal_le_gen p (fun i => 1 - p.α i) (fun i => -p.β * p.dG0 i)
    ha hb p.nTotal (-minElectronNumber p) η
  have hpref : hetPrefactorDyn p (harmonicWeightDyn (fun i => 1 - p.α i)) =
      p.hetPrefactorRev := rfl
  have hharm : harmonicMeanDyn (fun i => 1 - p.α i) = p.harmonicCompAlpha := rfl
  rw [hpref, hharm] at h
  have hconv : p.hetPrefactorRev *
      Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η) =
      p.hetPrefactorRev *
        Real.exp (-(p.nTotal + (-minElectronNumber p) * p.harmonicCompAlpha) * p.f * η) := by
    congr 2; ring
  rw [hconv]
  refine h.trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  apply Real.exp_le_exp.mpr
  have hcum := cumElec_succ_eq p i
  have hactual : p.logTerm0 i (i + 1) - p.slopeX i (i + 1) * p.f * η =
      -Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal - (1 - p.α i) * p.n i) * p.f * η := by
    simp only [UnicyclicECatParams.logTerm0, UnicyclicECatParams.slopeX, hcum,
      UnicyclicECatParams.dG0]
    ring
  have hle : -Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal + (-minElectronNumber p) * (1 - p.α i)) * p.f * η ≤
      -Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal - (1 - p.α i) * p.n i) * p.f * η := by
    have hnonneg : 0 ≤ (p.n i - minElectronNumber p) * (1 - p.α i) * p.f * η :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (minElectronNumber_le p i))
        (ha i).le) p.f_pos.le) hη.le
    have hdiff : (-Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal - (1 - p.α i) * p.n i) * p.f * η) -
        (-Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal + (-minElectronNumber p) * (1 - p.α i)) * p.f * η) =
        (p.n i - minElectronNumber p) * (1 - p.α i) * p.f * η := by ring
    linarith
  rw [hactual]
  exact hle

def hetCeilingGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (η : ℝ) : ℝ :=
  (1 - Real.exp (-p.nTotal * p.f * η)) /
    (p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) +
      p.hetPrefactorRev *
        Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η))

theorem sabatier_het_denom_lower_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hη : 0 < η) (hm : 2 ≤ m) (hn : ∀ i, 0 ≤ p.n i)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) :
    p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) +
      p.hetPrefactorRev *
        Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η) ≤
      p.denom η := by
  classical
  have hne : (0 : Fin m) ≠ -1 := by
    intro h
    have h' := congrArg Neg.neg h
    have hv := congrArg Fin.val (by simpa using h' : (0 : Fin m) = 1)
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
    omega
  let diagonal (d : Fin m) :=
    ∑ i, Real.exp (p.logTerm0 i (i - d) - p.slopeX i (i - d) * p.f * η)
  have hsum : diagonal 0 + diagonal (-1) ≤ ∑ d, diagonal d := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := diagonal)
      (Finset.subset_univ ({0, -1} : Finset (Fin m)))
      (fun d _ _ => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
    simpa [Finset.sum_insert, hne] using h
  rw [p.denom_eq_sum_exp, sum_diagonal]
  refine (add_le_add ?_ ?_).trans hsum
  · simpa only [diagonal, sub_zero] using
      het_fwd_le_diagonal_gen p hη hn (fun i => (hα i).1)
  · simpa only [diagonal, sub_neg_eq_add] using
      het_rev_le_diagonal_gen p hη hn (fun i => (hα i).2)

theorem sabatier_het_global_ceiling_general_n {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {η : ℝ} (hm : 2 ≤ m)
    (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < η) :
    p.flux η ≤ hetCeilingGen p η := by
  have hdrive : 0 < 1 - Real.exp (-p.nTotal * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -p.nTotal * p.f * η < 0 := by
      rw [show -p.nTotal * p.f * η = -(p.nTotal * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos p.n_total_pos p.f_pos) hη)
    exact hneg
  have hdenpos :
      0 < p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) +
        p.hetPrefactorRev *
          Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η) :=
    add_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  rw [p.flux_eq_exp_ratio, hetCeilingGen]
  exact div_le_div_of_nonneg_left hdrive.le hdenpos
    (sabatier_het_denom_lower_gen p hη hm hn hα)

theorem pure_potential_pulsing_nogo_general_n_het {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {ηmax : ℝ} (hm : 2 ≤ m)
    (hn : ∀ i, 0 ≤ p.n i) (hntot : 0 < ∑ i, p.n i)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < ηmax)
    {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax ∧ J ≤ hetCeilingGen p ηmax := by
  have hα0 : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1 := fun i => ⟨(hα i).1.le, (hα i).2.le⟩
  have h1 := pure_potential_pulsing_nogo_general_n p hn hntot hα0 hη hμ0 hsum hJ
  refine ⟨h1, h1.trans ?_⟩
  exact sabatier_het_global_ceiling_general_n p hm hn hα hη

theorem hetCeilingGen_of_n_eq_one {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1) (η : ℝ) :
    hetCeilingGen p η =
      (1 - Real.exp (-(m : ℝ) * p.f * η)) /
        (p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) +
         p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η)) := by
  have htot : p.nTotal = (m : ℝ) := by simp [UnicyclicECatParams.nTotal, hn]
  have hmax : maxElectronNumber p = 1 := by
    unfold maxElectronNumber
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      simp [hn i]
    · -- 1 ≤ max: univ nonempty pick some i
      obtain ⟨i⟩ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega : 0 < m)
      have h := le_maxElectronNumber p i
      simp [hn i] at h
      exact h
  have hmin : minElectronNumber p = 1 := by
    unfold minElectronNumber
    apply le_antisymm
    · obtain ⟨i⟩ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega : 0 < m)
      have h := minElectronNumber_le p i
      simp [hn i] at h
      exact h
    · apply Finset.le_inf'
      intro i _
      simp [hn i]
  rw [hetCeilingGen, htot, hmax, hmin]
  simp only [mul_one, one_mul]

end

end Conjectures.DynamicElectrocatalysis
