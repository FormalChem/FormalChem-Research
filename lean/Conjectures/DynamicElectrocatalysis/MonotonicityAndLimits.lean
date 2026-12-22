/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Dynamic / pulsed electrocatalysis: averaging limits A1–A3.

* Monotonicity of `unicyclicNetFlux` in every forward rate (strictly increasing) and
  every reverse rate (strictly decreasing), including the `m = 1` degenerate check.
* A1: slow-pulse weighted average No-Go.
* A2: fast-limit Sabatier ceiling, exact equality conditions (aligned with
  `thm1a_sabatier_ceiling_eq_iff`), convexity threshold of the equal-α profile
  `g(u) = exp(α u) - exp(-(1-α) u)`, and finite-phase Jensen gain/loss criteria.
-/
import Conjectures.DynamicElectrocatalysis.EnvelopeNoGo
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace Conjectures.DynamicElectrocatalysis

open scoped BigOperators Fin.NatCast
open Chemlib.Electrochemistry
open Conjectures.ElectrocatalysisGlobalLimits

noncomputable section

/-! ## §1. Monotonicity of `unicyclicNetFlux` in the rates -/

/-- Pointwise monotonicity of `unicyclicNetFlux`: increasing forward rates and
decreasing reverse rates cannot decrease the net flux. -/
theorem unicyclicNetFlux_mono_of_pointwise_le {m : ℕ} [NeZero m]
    {kp₁ kp₂ km₁ km₂ : Fin m → ℝ}
    (hp₁ : ∀ i, 0 < kp₁ i) (hp₂ : ∀ i, 0 < kp₂ i)
    (hm₁ : ∀ i, 0 < km₁ i) (hm₂ : ∀ i, 0 < km₂ i)
    (hkp : ∀ i, kp₁ i ≤ kp₂ i) (hkm : ∀ i, km₂ i ≤ km₁ i) :
    unicyclicNetFlux kp₁ km₁ ≤ unicyclicNetFlux kp₂ km₂ := by
  obtain ⟨hθ₁pos, hθ₁sum, hθ₁flux, -⟩ := unicyclic_steady_exists_unique hp₁ hm₁
  obtain ⟨hθ₂pos, hθ₂sum, hθ₂flux, -⟩ := unicyclic_steady_exists_unique hp₂ hm₂
  set θ₁ := unicyclicSteady kp₁ km₁
  set θ₂ := unicyclicSteady kp₂ km₂
  set J₁ := unicyclicNetFlux kp₁ km₁
  set J₂ := unicyclicNetFlux kp₂ km₂
  by_contra hlt
  push_neg at hlt
  set δ : Fin m → ℝ := fun i => θ₂ i - θ₁ i
  have hδsum : ∑ i, δ i = 0 := by
    simp only [δ, Finset.sum_sub_distrib, hθ₂sum, hθ₁sum, sub_self]
  have hstep_all (i : Fin m) : kp₂ i * δ i - km₂ i * δ (i + 1) =
      J₂ - (kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1)) := by
    simp only [δ]
    calc kp₂ i * (θ₂ i - θ₁ i) - km₂ i * (θ₂ (i + 1) - θ₁ (i + 1))
        = (kp₂ i * θ₂ i - km₂ i * θ₂ (i + 1)) -
          (kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1)) := by ring
      _ = J₂ - (kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1)) := by rw [hθ₂flux i]
  have hge (i : Fin m) : J₁ ≤ kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1) := by
    have h1 := hθ₁flux i
    have hA : 0 ≤ (kp₂ i - kp₁ i) * θ₁ i :=
      mul_nonneg (sub_nonneg.mpr (hkp i)) (hθ₁pos i).le
    have hB : 0 ≤ (km₁ i - km₂ i) * θ₁ (i + 1) :=
      mul_nonneg (sub_nonneg.mpr (hkm i)) (hθ₁pos (i + 1)).le
    have hexp : kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1) =
        (kp₁ i * θ₁ i - km₁ i * θ₁ (i + 1)) + (kp₂ i - kp₁ i) * θ₁ i +
          (km₁ i - km₂ i) * θ₁ (i + 1) := by ring
    rw [hexp, h1]
    linarith
  have hneg (i : Fin m) : kp₂ i * δ i - km₂ i * δ (i + 1) < 0 := by
    rw [hstep_all i]
    linarith [hge i]
  have hzero : (fun i => -δ i) = 0 := by
    apply sign_propagation_lemma hp₂ hm₂
    · simp [Finset.sum_neg_distrib, hδsum]
    · intro i
      have := hneg i
      linarith
  have hδzero : δ = 0 := by
    funext i
    have h : -δ i = 0 := by simpa using congrFun hzero i
    exact neg_eq_zero.mp h
  have h0 := hneg 0
  rw [hδzero] at h0
  simp at h0

/-- Strict pointwise monotonicity of `unicyclicNetFlux`. -/
theorem unicyclicNetFlux_strictMono_of_pointwise_le {m : ℕ} [NeZero m]
    {kp₁ kp₂ km₁ km₂ : Fin m → ℝ}
    (hp₁ : ∀ i, 0 < kp₁ i) (hp₂ : ∀ i, 0 < kp₂ i)
    (hm₁ : ∀ i, 0 < km₁ i) (hm₂ : ∀ i, 0 < km₂ i)
    (hkp : ∀ i, kp₁ i ≤ kp₂ i) (hkm : ∀ i, km₂ i ≤ km₁ i)
    (hstrict : ∃ i, kp₁ i < kp₂ i ∨ km₂ i < km₁ i) :
    unicyclicNetFlux kp₁ km₁ < unicyclicNetFlux kp₂ km₂ := by
  obtain ⟨hθ₁pos, hθ₁sum, hθ₁flux, -⟩ := unicyclic_steady_exists_unique hp₁ hm₁
  obtain ⟨hθ₂pos, hθ₂sum, hθ₂flux, -⟩ := unicyclic_steady_exists_unique hp₂ hm₂
  set θ₁ := unicyclicSteady kp₁ km₁
  set θ₂ := unicyclicSteady kp₂ km₂
  set J₁ := unicyclicNetFlux kp₁ km₁
  set J₂ := unicyclicNetFlux kp₂ km₂
  by_contra hle
  push_neg at hle
  set δ : Fin m → ℝ := fun i => θ₂ i - θ₁ i
  have hδsum : ∑ i, δ i = 0 := by
    simp only [δ, Finset.sum_sub_distrib, hθ₂sum, hθ₁sum, sub_self]
  have hstep_all (i : Fin m) : kp₂ i * δ i - km₂ i * δ (i + 1) =
      J₂ - (kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1)) := by
    simp only [δ]
    calc kp₂ i * (θ₂ i - θ₁ i) - km₂ i * (θ₂ (i + 1) - θ₁ (i + 1))
        = (kp₂ i * θ₂ i - km₂ i * θ₂ (i + 1)) -
          (kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1)) := by ring
      _ = J₂ - (kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1)) := by rw [hθ₂flux i]
  have hge (i : Fin m) : J₁ ≤ kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1) := by
    have h1 := hθ₁flux i
    have hA : 0 ≤ (kp₂ i - kp₁ i) * θ₁ i :=
      mul_nonneg (sub_nonneg.mpr (hkp i)) (hθ₁pos i).le
    have hB : 0 ≤ (km₁ i - km₂ i) * θ₁ (i + 1) :=
      mul_nonneg (sub_nonneg.mpr (hkm i)) (hθ₁pos (i + 1)).le
    have hexp : kp₂ i * θ₁ i - km₂ i * θ₁ (i + 1) =
        (kp₁ i * θ₁ i - km₁ i * θ₁ (i + 1)) + (kp₂ i - kp₁ i) * θ₁ i +
          (km₁ i - km₂ i) * θ₁ (i + 1) := by ring
    rw [hexp, h1]
    linarith
  have hle_step (i : Fin m) : kp₂ i * δ i - km₂ i * δ (i + 1) ≤ 0 := by
    rw [hstep_all i]
    linarith [hge i]
  have hneg : (fun i => -δ i) = 0 := by
    apply sign_propagation_lemma hp₂ hm₂
    · simp [Finset.sum_neg_distrib, hδsum]
    · intro i
      have := hle_step i
      linarith
  have hδzero : δ = 0 := by
    funext i
    have h : -δ i = 0 := by simpa using congrFun hneg i
    exact neg_eq_zero.mp h
  obtain ⟨i0, hi0⟩ := hstrict
  have hge_strict : J₁ < kp₂ i0 * θ₁ i0 - km₂ i0 * θ₁ (i0 + 1) := by
    have h1 := hθ₁flux i0
    have hexp : kp₂ i0 * θ₁ i0 - km₂ i0 * θ₁ (i0 + 1) =
        (kp₁ i0 * θ₁ i0 - km₁ i0 * θ₁ (i0 + 1)) + (kp₂ i0 - kp₁ i0) * θ₁ i0 +
          (km₁ i0 - km₂ i0) * θ₁ (i0 + 1) := by ring
    rw [hexp, h1]
    rcases hi0 with h | h
    · have : 0 < (kp₂ i0 - kp₁ i0) * θ₁ i0 :=
        mul_pos (sub_pos.mpr h) (hθ₁pos i0)
      have hB : 0 ≤ (km₁ i0 - km₂ i0) * θ₁ (i0 + 1) :=
        mul_nonneg (sub_nonneg.mpr (hkm i0)) (hθ₁pos (i0 + 1)).le
      linarith
    · have : 0 < (km₁ i0 - km₂ i0) * θ₁ (i0 + 1) :=
        mul_pos (sub_pos.mpr h) (hθ₁pos (i0 + 1))
      have hA : 0 ≤ (kp₂ i0 - kp₁ i0) * θ₁ i0 :=
        mul_nonneg (sub_nonneg.mpr (hkp i0)) (hθ₁pos i0).le
      linarith
  have hneg_step : kp₂ i0 * δ i0 - km₂ i0 * δ (i0 + 1) < 0 := by
    rw [hstep_all i0]
    linarith [hge_strict]
  rw [hδzero] at hneg_step
  simp at hneg_step

/-- **Theorem A3 (forward-rate strict monotonicity).** `unicyclicNetFlux` is strictly
increasing in every forward rate `kp s`. -/
theorem unicyclicNetFlux_strictMono_kFwd {m : ℕ} [NeZero m] {kp₁ kp₂ km : Fin m → ℝ}
    (hp₁ : ∀ i, 0 < kp₁ i) (hp₂ : ∀ i, 0 < kp₂ i) (hm : ∀ i, 0 < km i)
    (s : Fin m) (hagree : ∀ i, i ≠ s → kp₁ i = kp₂ i) (hlt : kp₁ s < kp₂ s) :
    unicyclicNetFlux kp₁ km < unicyclicNetFlux kp₂ km := by
  refine unicyclicNetFlux_strictMono_of_pointwise_le hp₁ hp₂ hm hm ?_ (fun i => le_rfl) ?_
  · intro i
    by_cases h : i = s
    · subst h; exact hlt.le
    · rw [hagree i h]
  · exact ⟨s, Or.inl hlt⟩

/-- **Theorem A3 (reverse-rate strict anti-monotonicity).** `unicyclicNetFlux` is
strictly decreasing in every reverse rate `km s`. -/
theorem unicyclicNetFlux_strictAnti_kRev {m : ℕ} [NeZero m] {kp km₁ km₂ : Fin m → ℝ}
    (hp : ∀ i, 0 < kp i) (hm₁ : ∀ i, 0 < km₁ i) (hm₂ : ∀ i, 0 < km₂ i)
    (s : Fin m) (hagree : ∀ i, i ≠ s → km₁ i = km₂ i) (hlt : km₁ s < km₂ s) :
    unicyclicNetFlux kp km₂ < unicyclicNetFlux kp km₁ := by
  refine unicyclicNetFlux_strictMono_of_pointwise_le hp hp hm₂ hm₁ (fun i => le_rfl) ?_ ?_
  · intro i
    by_cases h : i = s
    · subst h; exact hlt.le
    · rw [hagree i h]
  · exact ⟨s, Or.inr hlt⟩

/-- `m = 1` degenerate check: on a one-state cycle `unicyclicNetFlux kp km = kp 0 - km 0`. -/
theorem unicyclicNetFlux_fin_one (kp km : Fin 1 → ℝ) (hp : 0 < kp 0) :
    unicyclicNetFlux kp km = kp 0 - km 0 := by
  have hterm : christiansenTerm kp km 0 0 = (kp 0)⁻¹ := by
    unfold christiansenTerm
    simp
  have hden : christiansenDenom kp km = (kp 0)⁻¹ := by
    unfold christiansenDenom christiansenWeight
    simp only [Fin.sum_univ_one, hterm]
  unfold unicyclicNetFlux
  rw [hden, Fin.prod_univ_one]
  field_simp [hp.ne']

/-- Flux monotonicity in overpotential for `n_i = 1` and `0 ≤ α_i ≤ 1`. -/
theorem UnicyclicECatParams.flux_mono {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1)
    {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) : p.flux η₁ ≤ p.flux η₂ := by
  refine unicyclicNetFlux_mono_of_pointwise_le (p.kFwd_pos η₁) (p.kFwd_pos η₂)
    (p.kRev_pos η₁) (p.kRev_pos η₂) ?_ ?_
  · intro i
    exact Conjectures.DynamicElectrocatalysis.UnicyclicECatParams.kFwd_mono_eta p hn (fun j => (hα j).1) h i
  · intro i
    exact Conjectures.DynamicElectrocatalysis.UnicyclicECatParams.kRev_anti_eta p hn (fun j => (hα j).2) h i

/-- Strict flux monotonicity in overpotential for `n_i = 1` and `0 < α_i < 1`. -/
theorem UnicyclicECatParams.flux_strictMono {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, p.n i = 1) (hα0 : ∀ i, 0 < p.α i) (hα1 : ∀ i, p.α i < 1)
    {η₁ η₂ : ℝ} (h : η₁ < η₂) : p.flux η₁ < p.flux η₂ := by
  refine unicyclicNetFlux_strictMono_of_pointwise_le (p.kFwd_pos η₁) (p.kFwd_pos η₂)
    (p.kRev_pos η₁) (p.kRev_pos η₂) ?_ ?_ ?_
  · intro i
    exact (Conjectures.DynamicElectrocatalysis.UnicyclicECatParams.kFwd_strictMono_eta p hn hα0 h i).le
  · intro i
    exact (Conjectures.DynamicElectrocatalysis.UnicyclicECatParams.kRev_strictAnti_eta p hn hα1 h i).le
  · exact ⟨0, Or.inl (Conjectures.DynamicElectrocatalysis.UnicyclicECatParams.kFwd_strictMono_eta p hn hα0 h 0)⟩

/-! ## §2. A1: slow-pulse weighted average No-Go -/

/-- A convex combination of numbers is at most their maximum. -/
theorem weighted_average_le_sup {ι : Type*} [Fintype ι] [Nonempty ι] (w f : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) :
    ∑ k, w k * f k ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  calc ∑ k, w k * f k
      ≤ ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty f :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ k)) (hw0 k)
    _ = (∑ k, w k) * Finset.univ.sup' Finset.univ_nonempty f := by rw [← Finset.sum_mul]
    _ = Finset.univ.sup' Finset.univ_nonempty f := by rw [hw, one_mul]

/-- **Theorem A1 (slow-pulse No-Go).** The slow-pulse limit flux is the duty-weighted
average of the static fluxes `J_ss(η_k)`, hence is at most `max_k J_ss(η_k)`. -/
theorem slow_pulse_sabatier_nogo {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : UnicyclicECatParams m) (η : ι → ℝ) (w : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) :
    ∑ k, w k * p.flux (η k) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k => p.flux (η k)) :=
  weighted_average_le_sup w (fun k => p.flux (η k)) hw0 hw

/-- Slow-pulse average flux bounded by the static flux at the window maximum `η_max`. -/
theorem slow_pulse_sabatier_nogo_le_etaMax {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    [Nonempty ι] (p : UnicyclicECatParams m) (η : ι → ℝ) (w : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1)
    {ηmax : ℝ} (hle : ∀ k, η k ≤ ηmax) :
    ∑ k, w k * p.flux (η k) ≤ p.flux ηmax := by
  calc ∑ k, w k * p.flux (η k)
      ≤ ∑ k, w k * p.flux ηmax :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Conjectures.DynamicElectrocatalysis.UnicyclicECatParams.flux_mono p hn hα (hle k)) (hw0 k)
    _ = p.flux ηmax := by rw [← Finset.sum_mul, hw, one_mul]

/-- Slow-pulse average flux bounded by the equal-`α` Sabatier ceiling at `η_max`. -/
theorem slow_pulse_sabatier_nogo_ceiling {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    [Nonempty ι] (p : UnicyclicECatParams m) (η : ι → ℝ) (w : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1)
    (hn : ∀ i, p.n i = 1) {α : ℝ} (hαeq : ∀ i, p.α i = α) (hα0 : 0 < α) (hα1 : α < 1)
    {ηmax : ℝ} (hηmax : 0 < ηmax) (hle : ∀ k, η k ≤ ηmax) :
    ∑ k, w k * p.flux (η k) ≤ p.sabatierCeiling α ηmax := by
  have hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1 := fun i => by
    rw [hαeq i]; exact ⟨hα0.le, hα1.le⟩
  exact (slow_pulse_sabatier_nogo_le_etaMax p η w hw0 hw hn hα hle).trans
    (Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling
      p hn hαeq hηmax)

/-! ## §3. A2: equal-α fast-limit exact formula -/

/-- Finite-phase average `A₊ = ∑_k w_k exp(α f η_k)`. -/
def fastAplus {ι : Type*} [Fintype ι] (w η : ι → ℝ) (α f : ℝ) : ℝ :=
  ∑ k, w k * Real.exp (α * f * η k)

/-- Finite-phase average `A₋ = ∑_k w_k exp(-(1 - α) f η_k)`. -/
def fastAminus {ι : Type*} [Fintype ι] (w η : ι → ℝ) (α f : ℝ) : ℝ :=
  ∑ k, w k * Real.exp (-(1 - α) * f * η k)

/-- Fast-limit flux obtained by averaging the phase rates over the period. -/
def fastLimitFlux {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (p : UnicyclicECatParams m) (w η : ι → ℝ) (α : ℝ) : ℝ :=
  unicyclicNetFlux (fun i => p.k0Fwd i * fastAplus w η α p.f)
    (fun i => p.k0Rev i * fastAminus w η α p.f)

/-- Effective overpotential `u_eff = log(A₊ / A₋)`. -/
def fastUEff {ι : Type*} [Fintype ι] (w η : ι → ℝ) (α f : ℝ) : ℝ :=
  Real.log (fastAplus w η α f / fastAminus w η α f)

/-- Homogeneity factor `Φ = A₊^{1-α} A₋^α`. -/
def fastPhi {ι : Type*} [Fintype ι] (w η : ι → ℝ) (α f : ℝ) : ℝ :=
  (fastAplus w η α f) ^ (1 - α) * (fastAminus w η α f) ^ α

theorem exists_pos_weight {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) : ∃ k, 0 < w k := by
  by_contra h
  push_neg at h
  have : ∑ k, w k ≤ 0 := Finset.sum_nonpos (fun k _ => h k)
  linarith

theorem fastAplus_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) (η : ι → ℝ) (α f : ℝ) :
    0 < fastAplus w η α f := by
  obtain ⟨k, hk⟩ := exists_pos_weight hw0 hw
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw0 j) (Real.exp_pos _).le)
    ⟨k, Finset.mem_univ k, mul_pos hk (Real.exp_pos _)⟩

theorem fastAminus_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) (η : ι → ℝ) (α f : ℝ) :
    0 < fastAminus w η α f := by
  obtain ⟨k, hk⟩ := exists_pos_weight hw0 hw
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw0 j) (Real.exp_pos _).le)
    ⟨k, Finset.mem_univ k, mul_pos hk (Real.exp_pos _)⟩

/-- For positive `η_k`, `A₊ > A₋`. -/
theorem fastAplus_sub_fastAminus_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) {η : ι → ℝ} (hη : ∀ k, 0 < η k)
    {α f : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hf : 0 < f) :
    0 < fastAplus w η α f - fastAminus w η α f := by
  have hdiff : fastAplus w η α f - fastAminus w η α f =
      ∑ k, w k * sabatierG α (f * η k) := by
    unfold fastAplus fastAminus sabatierG
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : α * f * η k = α * (f * η k) := by ring
    have h2 : -(1 - α) * f * η k = -(1 - α) * (f * η k) := by ring
    rw [h1, h2]
    ring
  rw [hdiff]
  obtain ⟨k, hk⟩ := exists_pos_weight hw0 hw
  have hterm : 0 < w k * sabatierG α (f * η k) :=
    mul_pos hk (sabatierG_pos hα0 hα1 (mul_pos hf (hη k)))
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ w j * sabatierG α (f * η j) := fun j _ =>
    mul_nonneg (hw0 j) (sabatierG_pos hα0 hα1 (mul_pos hf (hη j))).le
  exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg (Finset.mem_univ k))

/-- The effective overpotential is positive for positive phase overpotentials. -/
theorem fastUEff_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) {η : ι → ℝ} (hη : ∀ k, 0 < η k)
    {α f : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hf : 0 < f) :
    0 < fastUEff w η α f := by
  have hpos := fastAplus_sub_fastAminus_pos hw0 hw hη hα0 hα1 hf
  have hAp := fastAplus_pos hw0 hw η α f
  have hAm := fastAminus_pos hw0 hw η α f
  have hratio : 1 < fastAplus w η α f / fastAminus w η α f := by
    rw [lt_div_iff₀ hAm]
    linarith
  exact Real.log_pos hratio

theorem fastPhi_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) (η : ι → ℝ) (α f : ℝ) :
    0 < fastPhi w η α f := by
  unfold fastPhi
  exact mul_pos (Real.rpow_pos_of_pos (fastAplus_pos hw0 hw η α f) _)
    (Real.rpow_pos_of_pos (fastAminus_pos hw0 hw η α f) _)

theorem fastPhi_mul_exp_alpha {ι : Type*} [Fintype ι] (w η : ι → ℝ) {α f : ℝ}
    (hAp : 0 < fastAplus w η α f) (hAm : 0 < fastAminus w η α f) :
    fastPhi w η α f * Real.exp (α * fastUEff w η α f) = fastAplus w η α f := by
  set Ap := fastAplus w η α f
  set Am := fastAminus w η α f
  have hΦ : fastPhi w η α f = Real.exp ((1 - α) * Real.log Ap + α * Real.log Am) := by
    unfold fastPhi
    rw [Real.rpow_def_of_pos hAp, Real.rpow_def_of_pos hAm, ← Real.exp_add]
    congr 1
    ring
  have hu : fastUEff w η α f = Real.log Ap - Real.log Am := by
    unfold fastUEff
    rw [Real.log_div hAp.ne' hAm.ne']
  rw [hΦ, hu, ← Real.exp_add]
  rw [show (1 - α) * Real.log Ap + α * Real.log Am + α * (Real.log Ap - Real.log Am) =
      Real.log Ap by ring]
  exact Real.exp_log hAp

theorem fastPhi_mul_exp_neg {ι : Type*} [Fintype ι] (w η : ι → ℝ) {α f : ℝ}
    (hAp : 0 < fastAplus w η α f) (hAm : 0 < fastAminus w η α f) :
    fastPhi w η α f * Real.exp (-(1 - α) * fastUEff w η α f) = fastAminus w η α f := by
  set Ap := fastAplus w η α f
  set Am := fastAminus w η α f
  have hΦ : fastPhi w η α f = Real.exp ((1 - α) * Real.log Ap + α * Real.log Am) := by
    unfold fastPhi
    rw [Real.rpow_def_of_pos hAp, Real.rpow_def_of_pos hAm, ← Real.exp_add]
    congr 1
    ring
  have hu : fastUEff w η α f = Real.log Ap - Real.log Am := by
    unfold fastUEff
    rw [Real.log_div hAp.ne' hAm.ne']
  rw [hΦ, hu, ← Real.exp_add]
  rw [show (1 - α) * Real.log Ap + α * Real.log Am + -(1 - α) * (Real.log Ap - Real.log Am) =
      Real.log Am by ring]
  exact Real.exp_log hAm

/-- Fast-limit flux is `Φ` times the static flux at the effective overpotential. -/
theorem fastLimitFlux_eq_phi_mul_flux {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (p : UnicyclicECatParams m) (w η : ι → ℝ) {α : ℝ}
    (hAp : 0 < fastAplus w η α p.f) (hAm : 0 < fastAminus w η α p.f)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) :
    fastLimitFlux p w η α = fastPhi w η α p.f * p.flux (fastUEff w η α p.f / p.f) := by
  have hkFwd : ∀ i, p.k0Fwd i * fastAplus w η α p.f =
      fastPhi w η α p.f * p.kFwd (fastUEff w η α p.f / p.f) i := by
    intro i
    unfold UnicyclicECatParams.kFwd bvForward
    rw [hα i, hn i]
    have harg : α * (1 * p.f) * (fastUEff w η α p.f / p.f) = α * fastUEff w η α p.f := by
      field_simp [p.f_pos.ne']
    rw [harg, ← fastPhi_mul_exp_alpha w η hAp hAm]
    ring
  have hkRev : ∀ i, p.k0Rev i * fastAminus w η α p.f =
      fastPhi w η α p.f * p.kRev (fastUEff w η α p.f / p.f) i := by
    intro i
    unfold UnicyclicECatParams.kRev bvReverse
    rw [hα i, hn i]
    have harg : -(1 - α) * (1 * p.f) * (fastUEff w η α p.f / p.f) =
        -(1 - α) * fastUEff w η α p.f := by
      field_simp [p.f_pos.ne']
    rw [harg, ← fastPhi_mul_exp_neg w η hAp hAm]
    ring
  unfold fastLimitFlux
  simp only [hkFwd, hkRev]
  exact unicyclicNetFlux_smul (p.kFwd_pos _) (p.kRev_pos _) _
    (mul_pos (Real.rpow_pos_of_pos hAp _) (Real.rpow_pos_of_pos hAm _))

/-- The fast-limit ceiling equals `Φ` times the static Sabatier ceiling at `η_eff`. -/
theorem fast_ceiling_eq_phi_mul_sabatier {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (p : UnicyclicECatParams m) (w η : ι → ℝ) {α : ℝ}
    (hAp : 0 < fastAplus w η α p.f) (hAm : 0 < fastAminus w η α p.f)
    (hα0 : 0 < α) (hα1 : α < 1) :
    sabatierPrefactor p * (fastAplus w η α p.f - fastAminus w η α p.f) =
      fastPhi w η α p.f * p.sabatierCeiling α (fastUEff w η α p.f / p.f) := by
  set Ap := fastAplus w η α p.f
  set Am := fastAminus w η α p.f
  set u := fastUEff w η α p.f
  have hη : p.f * (u / p.f) = u := by field_simp [p.f_pos.ne']
  have hsab : p.sabatierCeiling α (u / p.f) =
      sabatierPrefactor p * Real.exp (α * u) * (1 - Real.exp (-u)) := by
    rw [sabatierCeiling_eq_prefactor_mul]
    rw [show α * p.f * (u / p.f) = α * u by rw [mul_assoc, hη],
      show -p.f * (u / p.f) = -u by rw [neg_mul, hη]]
  have hexp : Real.exp (-u) = Am / Ap := by
    have hu : u = Real.log (Ap / Am) := rfl
    rw [hu, Real.exp_neg, Real.exp_log (div_pos hAp hAm), inv_div]
  rw [hsab, hexp]
  have hAexp : fastPhi w η α p.f * Real.exp (α * u) = Ap :=
    fastPhi_mul_exp_alpha w η hAp hAm
  rw [show fastPhi w η α p.f * (sabatierPrefactor p * Real.exp (α * u) * (1 - Am / Ap)) =
      sabatierPrefactor p * (fastPhi w η α p.f * Real.exp (α * u)) * (1 - Am / Ap) by ring]
  rw [hAexp]
  field_simp [hAp.ne']

/-- **Theorem A2 (fast-limit Sabatier ceiling).** For `n_i = 1`, `0 < α_i = α < 1`
and positive phase overpotentials, the fast-limit flux satisfies
`J̄_fast ≤ C (A₊ - A₋)`, where `C = (∏ν_i)^{1/m}/m · exp(-β Ē_a)`. -/
theorem fast_limit_sabatier_ceiling {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    [Nonempty ι] (p : UnicyclicECatParams m) (w η : ι → ℝ) {α : ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1)
    (hη : ∀ k, 0 < η k)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hα0 : 0 < α) (hα1 : α < 1) :
    fastLimitFlux p w η α ≤
      sabatierPrefactor p * (fastAplus w η α p.f - fastAminus w η α p.f) := by
  have hAp := fastAplus_pos hw0 hw η α p.f
  have hAm := fastAminus_pos hw0 hw η α p.f
  have hηeff : 0 < fastUEff w η α p.f / p.f :=
    div_pos (fastUEff_pos hw0 hw hη hα0 hα1 p.f_pos) p.f_pos
  rw [fastLimitFlux_eq_phi_mul_flux p w η hAp hAm hn hα,
    fast_ceiling_eq_phi_mul_sabatier p w η hAp hAm hα0 hα1]
  exact mul_le_mul_of_nonneg_left
    (Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling
      p hn hα hηeff)
    (fastPhi_pos hw0 hw η α p.f).le

/-- **Theorem A2 (equality condition).** For `m ≥ 2`, equality
`J̄_fast = C (A₊ - A₋)` holds iff all `G⁰_i` are equal and all
`ν_i exp(-β E_{a,i})` are equal (matching `thm1a_sabatier_ceiling_eq_iff`). -/
theorem fast_limit_eq_iff {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : UnicyclicECatParams m) (w η : ι → ℝ) {α : ℝ} (hm : 2 ≤ m)
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1)
    (hη : ∀ k, 0 < η k)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hα0 : 0 < α) (hα1 : α < 1) :
    fastLimitFlux p w η α =
        sabatierPrefactor p * (fastAplus w η α p.f - fastAminus w η α p.f) ↔
      (∀ i j : Fin m, p.G0 i = p.G0 j) ∧
      (∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j)) := by
  have hAp := fastAplus_pos hw0 hw η α p.f
  have hAm := fastAminus_pos hw0 hw η α p.f
  have hηeff : 0 < fastUEff w η α p.f / p.f :=
    div_pos (fastUEff_pos hw0 hw hη hα0 hα1 p.f_pos) p.f_pos
  have hΦ := fastPhi_pos hw0 hw η α p.f
  rw [fastLimitFlux_eq_phi_mul_flux p w η hAp hAm hn hα,
    fast_ceiling_eq_phi_mul_sabatier p w η hAp hAm hα0 hα1]
  constructor
  · intro heq
    have h := mul_left_cancel₀ hΦ.ne' heq
    exact (Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff
      p hm hn hα hηeff).mp h
  · intro h
    rw [(Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff
      p hm hn hα hηeff).mpr h]

/-! ## §4. A2: convexity threshold of the equal-α Sabatier profile -/

theorem hasDerivAt_sabatierG (α u : ℝ) :
    HasDerivAt (fun x => sabatierG α x)
      (α * Real.exp (α * u) + (1 - α) * Real.exp (-(1 - α) * u)) u := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (α * x))
      (Real.exp (α * u) * α) u := by
    have h := (hasDerivAt_id u).const_mul α
    simpa only [id, mul_one] using h.exp
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(1 - α) * x))
      (Real.exp (-(1 - α) * u) * (-(1 - α))) u := by
    have h := (hasDerivAt_id u).const_mul (-(1 - α))
    simpa only [id, mul_one] using h.exp
  have h := h1.sub h2
  unfold sabatierG
  convert h using 1
  ring

theorem hasDerivAt_sabatierG_deriv (α u : ℝ) :
    HasDerivAt (fun x => α * Real.exp (α * x) + (1 - α) * Real.exp (-(1 - α) * x))
      (α ^ 2 * Real.exp (α * u) - (1 - α) ^ 2 * Real.exp (-(1 - α) * u)) u := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (α * x))
      (Real.exp (α * u) * α) u := by
    have h := (hasDerivAt_id u).const_mul α
    simpa only [id, mul_one] using h.exp
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(1 - α) * x))
      (Real.exp (-(1 - α) * u) * (-(1 - α))) u := by
    have h := (hasDerivAt_id u).const_mul (-(1 - α))
    simpa only [id, mul_one] using h.exp
  have h := (h1.const_mul α).add (h2.const_mul (1 - α))
  convert h using 1
  ring

theorem sabatierG_deriv_eq (α x : ℝ) :
    deriv (fun t => sabatierG α t) x =
      α * Real.exp (α * x) + (1 - α) * Real.exp (-(1 - α) * x) :=
  (hasDerivAt_sabatierG α x).deriv

theorem sabatierG_second_deriv (α u : ℝ) :
    deriv (fun t => deriv (fun s => sabatierG α s) t) u =
      α ^ 2 * Real.exp (α * u) - (1 - α) ^ 2 * Real.exp (-(1 - α) * u) := by
  have hfun : (fun t => deriv (fun s => sabatierG α s) t) =
      fun t => α * Real.exp (α * t) + (1 - α) * Real.exp (-(1 - α) * t) := by
    funext t
    exact sabatierG_deriv_eq α t
  rw [hfun]
  exact (hasDerivAt_sabatierG_deriv α u).deriv

theorem sabatierG_deriv2_eq (α x : ℝ) :
    deriv^[2] (sabatierG α) x =
      α ^ 2 * Real.exp (α * x) - (1 - α) ^ 2 * Real.exp (-(1 - α) * x) := by
  rw [show deriv^[2] (sabatierG α) x =
      deriv (fun t => deriv (fun s => sabatierG α s) t) x by
    simp [Function.iterate_succ]]
  exact sabatierG_second_deriv α x

theorem sabatierG_deriv2_at_zero (α : ℝ) :
    deriv^[2] (sabatierG α) 0 = 2 * α - 1 := by
  rw [sabatierG_deriv2_eq]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

theorem sabatierG_deriv2_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMono (fun u => deriv^[2] (sabatierG α) u) := by
  intro u v huv
  simp only [sabatierG_deriv2_eq]
  have h1 : α ^ 2 * Real.exp (α * u) < α ^ 2 * Real.exp (α * v) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left huv hα0))
      (pow_pos hα0 2)
  have h2 : (1 - α) ^ 2 * Real.exp (-(1 - α) * v) <
      (1 - α) ^ 2 * Real.exp (-(1 - α) * u) := by
    apply mul_lt_mul_of_pos_left _ (pow_pos (sub_pos.mpr hα1) 2)
    apply Real.exp_lt_exp.mpr
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    nlinarith
  linarith

theorem sabatierG_deriv2_at_uc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    deriv^[2] (sabatierG α) (2 * Real.log ((1 - α) / α)) = 0 := by
  rw [sabatierG_deriv2_eq]
  set u := 2 * Real.log ((1 - α) / α)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlog : Real.log ((1 - α) / α) = Real.log (1 - α) - Real.log α :=
    Real.log_div h1α.ne' hα0.ne'
  have hE1 : Real.exp (α * u) = Real.exp (2 * α * (Real.log (1 - α) - Real.log α)) := by
    congr 1
    simp [u, hlog]
    ring
  have hE2 : Real.exp (-(1 - α) * u) =
      Real.exp (-2 * (1 - α) * (Real.log (1 - α) - Real.log α)) := by
    congr 1
    simp [u, hlog]
    ring
  rw [hE1, hE2]
  have hαsq : α ^ 2 = Real.exp (2 * Real.log α) := by
    calc α ^ 2 = (Real.exp (Real.log α)) ^ 2 := by rw [Real.exp_log hα0]
      _ = Real.exp (Real.log α) * Real.exp (Real.log α) := by rw [sq]
      _ = Real.exp (Real.log α + Real.log α) := by rw [← Real.exp_add]
      _ = Real.exp (2 * Real.log α) := by congr 1; ring
  have h1αsq : (1 - α) ^ 2 = Real.exp (2 * Real.log (1 - α)) := by
    calc (1 - α) ^ 2 = (Real.exp (Real.log (1 - α))) ^ 2 := by rw [Real.exp_log h1α]
      _ = Real.exp (Real.log (1 - α)) * Real.exp (Real.log (1 - α)) := by rw [sq]
      _ = Real.exp (Real.log (1 - α) + Real.log (1 - α)) := by rw [← Real.exp_add]
      _ = Real.exp (2 * Real.log (1 - α)) := by congr 1; ring
  rw [hαsq, h1αsq, ← Real.exp_add, ← Real.exp_add]
  rw [show 2 * Real.log α + 2 * α * (Real.log (1 - α) - Real.log α) =
      2 * Real.log (1 - α) + -2 * (1 - α) * (Real.log (1 - α) - Real.log α) by ring]
  ring

theorem sabatierG_deriv2_pos_of_gt_uc {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 2 * Real.log ((1 - α) / α) < u) :
    0 < deriv^[2] (sabatierG α) u := by
  have h := sabatierG_deriv2_strictMono hα0 hα1 hu
  dsimp only at h
  rwa [sabatierG_deriv2_at_uc hα0 hα1] at h

theorem sabatierG_deriv2_neg_of_lt_uc {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : u < 2 * Real.log ((1 - α) / α)) :
    deriv^[2] (sabatierG α) u < 0 := by
  have h := sabatierG_deriv2_strictMono hα0 hα1 hu
  dsimp only at h
  rwa [sabatierG_deriv2_at_uc hα0 hα1] at h

theorem sabatierG_continuous {α : ℝ} : Continuous (sabatierG α) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_sabatierG α x).continuousAt

/-- For `α ≥ 1/2`, `g` is strictly convex on `(0, ∞)`. -/
theorem sabatierG_strictConvexOn_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα : 1 / 2 ≤ α) :
    StrictConvexOn ℝ (Set.Ioi 0) (sabatierG α) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
  · exact (sabatierG_continuous).continuousOn
  · intro x hx
    have hxpos : 0 < x := hx
    have huc : 2 * Real.log ((1 - α) / α) ≤ 0 := by
      have hratio : (1 - α) / α ≤ 1 := by
        rw [div_le_one hα0]
        linarith
      have hlog : Real.log ((1 - α) / α) ≤ 0 :=
        Real.log_nonpos (div_nonneg (sub_pos.mpr hα1).le hα0.le) hratio
      linarith
    exact sabatierG_deriv2_pos_of_gt_uc hα0 hα1 (lt_of_le_of_lt huc hxpos)

/-- For `0 < α < 1/2`, `g` is strictly concave on `(0, u_c)`. -/
theorem sabatierG_strictConcaveOn_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    StrictConcaveOn ℝ (Set.Ioo 0 (2 * Real.log ((1 - α) / α))) (sabatierG α) := by
  have hα1' : α < 1 := by linarith
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo 0 (2 * Real.log ((1 - α) / α)))
  · exact (sabatierG_continuous).continuousOn
  · intro x hx
    exact sabatierG_deriv2_neg_of_lt_uc hα0 hα1' hx.2

/-- For `0 < α < 1`, `g` is strictly convex on `(u_c, ∞)`. -/
theorem sabatierG_strictConvexOn_Ioi_uc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictConvexOn ℝ (Set.Ioi (2 * Real.log ((1 - α) / α))) (sabatierG α) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi _)
  · exact (sabatierG_continuous).continuousOn
  · intro x hx
    exact sabatierG_deriv2_pos_of_gt_uc hα0 hα1 hx

/-- **Convexity threshold of the equal-α Sabatier profile.**
`g''(0) = 2α - 1`, the unique inflection point is `u_c = 2 log((1-α)/α)`,
`g''` is strictly increasing, and:
* `α ≥ 1/2` ⇒ `g` strictly convex on `(0, ∞)`;
* `α < 1/2` ⇒ `g` strictly concave on `(0, u_c)` and strictly convex on `(u_c, ∞)`. -/
theorem fast_limit_convexity_threshold {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    deriv^[2] (sabatierG α) 0 = 2 * α - 1 ∧
    deriv^[2] (sabatierG α) (2 * Real.log ((1 - α) / α)) = 0 ∧
    StrictMono (fun u => deriv^[2] (sabatierG α) u) ∧
    (1 / 2 ≤ α → StrictConvexOn ℝ (Set.Ioi 0) (sabatierG α)) ∧
    (α < 1 / 2 → StrictConcaveOn ℝ (Set.Ioo 0 (2 * Real.log ((1 - α) / α)))
        (sabatierG α) ∧
      StrictConvexOn ℝ (Set.Ioi (2 * Real.log ((1 - α) / α))) (sabatierG α)) :=
  ⟨sabatierG_deriv2_at_zero α, sabatierG_deriv2_at_uc hα0 hα1,
    sabatierG_deriv2_strictMono hα0 hα1,
    fun hα => sabatierG_strictConvexOn_Ioi hα0 hα1 hα,
    fun hα1' => ⟨sabatierG_strictConcaveOn_Ioo hα0 hα1',
      sabatierG_strictConvexOn_Ioi_uc hα0 hα1⟩⟩

/-! ## §5. Finite-phase Jensen gain/loss for square waves -/

theorem weighted_average_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w u : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) (hu : ∀ k, 0 < u k) :
    0 < ∑ k, w k * u k := by
  obtain ⟨k, hk⟩ := exists_pos_weight hw0 hw
  exact lt_of_lt_of_le (mul_pos hk (hu k))
    (Finset.single_le_sum (fun j _ => mul_nonneg (hw0 j) (hu j).le) (Finset.mem_univ k))

theorem weighted_average_lt {ι : Type*} [Fintype ι] [Nonempty ι] {w u : ι → ℝ} {c : ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) (hu : ∀ k, u k < c) :
    ∑ k, w k * u k < c := by
  obtain ⟨k, hk⟩ := exists_pos_weight hw0 hw
  have hle : ∀ j ∈ Finset.univ, w j * u j ≤ w j * c := fun j _ =>
    mul_le_mul_of_nonneg_left (hu j).le (hw0 j)
  have hstrict : w k * u k < w k * c := mul_lt_mul_of_pos_left (hu k) hk
  have hsum : ∑ j, w j * u j < ∑ j, w j * c :=
    Finset.sum_lt_sum hle ⟨k, Finset.mem_univ k, hstrict⟩
  simpa [← Finset.sum_mul, hw] using hsum

/-- Finite-phase Jensen **gain**: for `α ≥ 1/2` and positive `u_k`, the square-wave
average `∑ w_k g(u_k)` dominates `g(∑ w_k u_k)`. -/
theorem sabatierG_jensen_gain {ι : Type*} [Fintype ι] [Nonempty ι]
    (w u : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα : 1 / 2 ≤ α)
    (hu : ∀ k, 0 < u k) :
    sabatierG α (∑ k, w k * u k) ≤ ∑ k, w k * sabatierG α (u k) := by
  have hconv := (sabatierG_strictConvexOn_Ioi hα0 hα1 hα).convexOn
  have h := hconv.map_sum_le (t := Finset.univ) (w := w) (p := u)
    (fun k _ => hw0 k) hw (fun k _ => Set.mem_Ioi.mpr (hu k))
  simpa only [smul_eq_mul] using h

/-- Strict Jensen gain when all weights are positive and the phases are not constant. -/
theorem sabatierG_jensen_gain_strict {ι : Type*} [Fintype ι] [Nonempty ι]
    (w u : ι → ℝ) (hw0 : ∀ k, 0 < w k) (hw : ∑ k, w k = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα : 1 / 2 ≤ α)
    (hu : ∀ k, 0 < u k) (hne : ∃ j k, u j ≠ u k) :
    sabatierG α (∑ k, w k * u k) < ∑ k, w k * sabatierG α (u k) := by
  have hconv := sabatierG_strictConvexOn_Ioi hα0 hα1 hα
  obtain ⟨j, k, hjk⟩ := hne
  have h := hconv.map_sum_lt (t := Finset.univ) (w := w) (p := u)
    (fun k _ => hw0 k) hw (fun k _ => Set.mem_Ioi.mpr (hu k))
    ⟨j, Finset.mem_univ j, k, Finset.mem_univ k, hjk⟩
  simpa only [smul_eq_mul] using h

/-- Finite-phase Jensen **loss**: for `0 < α < 1/2` and `u_k ∈ (0, u_c)`, the
square-wave average `∑ w_k g(u_k)` is at most `g(∑ w_k u_k)`. -/
theorem sabatierG_jensen_loss {ι : Type*} [Fintype ι] [Nonempty ι]
    (w u : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hu0 : ∀ k, 0 < u k)
    (hu : ∀ k, u k < 2 * Real.log ((1 - α) / α)) :
    ∑ k, w k * sabatierG α (u k) ≤ sabatierG α (∑ k, w k * u k) := by
  have hα1' : α < 1 := by linarith
  have hconc := (sabatierG_strictConcaveOn_Ioo hα0 hα1).concaveOn
  have h := hconc.le_map_sum (t := Finset.univ) (w := w) (p := u)
    (fun k _ => hw0 k) hw (fun k _ => Set.mem_Ioo.mpr ⟨hu0 k, hu k⟩)
  simpa only [smul_eq_mul] using h

end

end Conjectures.DynamicElectrocatalysis
