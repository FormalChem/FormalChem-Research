/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: Frumkin quasi-equilibrium and two-step positive-curvature thresholds.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Part3Defs
public import Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel
public import Chemlib.SurfaceAndCatalysis.FowlerGuggenheim
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Filter
open scoped BigOperators Topology
open Chemlib.Electrochemistry.TafelIdentifiability.Foundations
open Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel

noncomputable section

/-- The endpoint-weighted coverage function
`u(θ, γ) = (1 - γ)(1 - θ)^2 + γ θ^2`. -/
def frumkinU (θ γ : ℝ) : ℝ := (1 - γ) * (1 - θ) ^ 2 + γ * θ ^ 2

/-- Equivalent centered form `u = (θ - (1 - γ))^2 + γ(1 - γ)`. -/
theorem frumkinU_alt (θ γ : ℝ) :
    frumkinU θ γ = (θ - (1 - γ)) ^ 2 + γ * (1 - γ) := by
  unfold frumkinU
  ring

/-- QE single-cycle curvature `dR_g/dη` expressed as a function of `θ`. -/
def frumkinQEcurvature (p : FrumkinParams) (θ : ℝ) : ℝ :=
  p.f * θ * (1 - θ) * (-(p.g * frumkinU θ p.γ + 1))
    / (1 + p.g * θ * (1 - θ)) ^ 3

theorem frumkinU_lin (θ γ : ℝ) :
    frumkinU θ γ = (1 - θ) * (1 - γ) + θ * γ - θ * (1 - θ) := by
  unfold frumkinU
  ring

theorem frumkinU_pos {θ γ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : 0 < frumkinU θ γ := by
  unfold frumkinU
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2
  by_cases hγ : γ = 0
  · subst γ
    have hne : 1 - θ ≠ 0 := by linarith
    have : 0 < (1 - θ) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith
  · have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ)
    have h1 : 0 ≤ (1 - γ) * (1 - θ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 < γ * θ ^ 2 := mul_pos hγpos (sq_pos_of_pos hθ0)
    linarith

theorem frumkinU_le_max (θ γ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    frumkinU θ γ ≤ max γ (1 - γ) := by
  rw [frumkinU_lin]
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2
  have hconv : (1 - θ) * (1 - γ) + θ * γ ≤ max γ (1 - γ) := by
    have h1 : 0 ≤ 1 - θ := by linarith
    have hθle : θ ≤ 1 := hθ1.le
    nlinarith [le_max_left γ (1 - γ), le_max_right γ (1 - γ)]
  have hsub : 0 < θ * (1 - θ) := mul_pos hθ0 (by linarith)
  linarith

theorem frumkinDenom_pos (p : FrumkinParams) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 + p.g * θ * (1 - θ) := by
  have h := frumkinPhi_deriv_ge p.g hθ
  have heq := frumkinPhi_deriv_eq p.g hθ
  have hgpos : 0 < 4 + p.g := by linarith [p.g_gt]
  have hgt : 0 < 1 / (θ * (1 - θ)) + p.g := by linarith
  rw [heq] at hgt
  have hprod : 0 < θ * (1 - θ) := mul_pos hθ.1 (sub_pos.mpr hθ.2)
  exact (div_pos_iff_of_pos_right hprod).mp hgt

theorem frumkinTheta_mem (p : FrumkinParams) (c η : ℝ) :
    frumkinTheta p c η ∈ Set.Ioo (0 : ℝ) 1 :=
  (frumkinTheta_spec p c η).1

theorem hasDerivAt_frumkinResponse (p : FrumkinParams) {t : ℝ}
    (hD : 0 < 1 + p.g * t * (1 - t)) :
    HasDerivAt (frumkinResponse p)
      (-(p.g * frumkinU t p.γ + 1) / (1 + p.g * t * (1 - t)) ^ 2) t := by
  unfold frumkinResponse
  have hDne : 1 + p.g * t * (1 - t) ≠ 0 := hD.ne'
  have h1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    have h := (hasDerivAt_const (x := t) (1 : ℝ)).sub (hasDerivAt_id t)
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = fun x : ℝ => 1 - x := by
      funext x; rfl
    rw [hfun] at h
    simpa using h
  have hq : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * t) t := by
    have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h := hid.mul h1x
    have hfun : ((fun x : ℝ => x) * fun x : ℝ => 1 - x)
        = fun x : ℝ => x * (1 - x) := by funext x; rfl
    rw [hfun] at h
    have hval : (1 : ℝ) * (1 - t) + t * (-1) = 1 - 2 * t := by ring
    rw [hval] at h
    exact h
  have hN : HasDerivAt (fun x : ℝ => (1 - x) + p.γ * p.g * x * (1 - x))
      (-1 + (p.γ * p.g) * (1 - 2 * t)) t := by
    have h := h1x.add (hq.const_mul (p.γ * p.g))
    have hfun : ((fun x : ℝ => 1 - x) + (fun x : ℝ => p.γ * p.g * (x * (1 - x))))
        = fun x : ℝ => (1 - x) + p.γ * p.g * x * (1 - x) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [hfun] at h
    simpa [mul_assoc] using h
  have hDen : HasDerivAt (fun x : ℝ => 1 + p.g * x * (1 - x))
      (p.g * (1 - 2 * t)) t := by
    have h0 : HasDerivAt (fun x : ℝ => 1 + p.g * (x * (1 - x))) (p.g * (1 - 2 * t)) t :=
      (hq.const_mul p.g).const_add 1
    have hfun : (fun x : ℝ => 1 + p.g * (x * (1 - x)))
        = fun x : ℝ => 1 + p.g * x * (1 - x) := by
      funext x; ring
    rw [hfun] at h0
    exact h0
  have h := hN.div hDen hDne
  apply h.congr_deriv
  unfold frumkinU
  field_simp [hDne]
  ring

/-- Derivative of the QE response composed with the equilibrium coverage map. -/
theorem deriv_frumkinResponse_comp (p : FrumkinParams) {c : ℝ} (_hc : 0 < c) (η : ℝ) :
    deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η
      = frumkinQEcurvature p (frumkinTheta p c η) := by
  have hθ : frumkinTheta p c η ∈ Set.Ioo (0 : ℝ) 1 := frumkinTheta_mem p c η
  have hD := frumkinDenom_pos p hθ
  have houter := hasDerivAt_frumkinResponse p hD
  have hinner := hasDerivAt_frumkinTheta_eta p c η
  have hcomp := houter.comp η hinner
  change deriv (frumkinResponse p ∘ frumkinTheta p c) η
    = frumkinQEcurvature p (frumkinTheta p c η)
  rw [hcomp.deriv]
  unfold frumkinQEcurvature
  have hDne : 1 + p.g * frumkinTheta p c η * (1 - frumkinTheta p c η) ≠ 0 := hD.ne'
  -- derivative of inner is `p.f * θ * (1-θ) / (1+g θ(1-θ))`
  have hinner_val :
      p.f * frumkinTheta p c η * (1 - frumkinTheta p c η)
        / (1 + p.g * frumkinTheta p c η * (1 - frumkinTheta p c η))
      = p.f * frumkinTheta p c η * (1 - frumkinTheta p c η) / (1 + p.g * frumkinTheta p c η * (1 - frumkinTheta p c η)) := rfl
  field_simp [hDne]

theorem frumkin_repulsive_curvature_neg (p : FrumkinParams) {c : ℝ} (hc : 0 < c)
    (hg : 0 < p.g) (η : ℝ) :
    deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η < 0 := by
  rw [deriv_frumkinResponse_comp p hc η]
  unfold frumkinQEcurvature
  set θ := frumkinTheta p c η
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := frumkinTheta_mem p c η
  have hD := frumkinDenom_pos p hθ
  have hu := frumkinU_pos hθ p.γ_mem.1 p.γ_mem.2
  have hnum : p.f * θ * (1 - θ) * (-(p.g * frumkinU θ p.γ + 1)) < 0 := by
    have hf : 0 < p.f := p.f_pos
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : 0 < 1 - θ := by linarith [hθ.2]
    have hfac : 0 < p.f * θ * (1 - θ) := by positivity
    have hneg : -(p.g * frumkinU θ p.γ + 1) < 0 := by nlinarith [mul_pos hg hu]
    nlinarith [mul_pos hfac (neg_pos.mpr hneg)]
  exact div_neg_of_neg_of_pos hnum (pow_pos hD 3)

theorem frumkin_curvature_repulsive_neg (p : FrumkinParams) {c : ℝ} (hc : 0 < c)
    (hg : 0 < p.g) (η : ℝ) :
    deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η < 0 :=
  frumkin_repulsive_curvature_neg p hc hg η

theorem apparentAlpha_frumkinEC_curvature_neg (p : FrumkinParams) (kc c : ℝ)
    (hk : 0 < kc) (hc : 0 < c) (hg : 0 < p.g) (η : ℝ) :
    deriv (fun t => apparentAlpha p.f (frumkinECCurrent p kc c) t) η < 0 := by
  have hfun : (fun t => apparentAlpha p.f (frumkinECCurrent p kc c) t)
      = fun t => frumkinResponse p (frumkinTheta p c t) := by
    funext t
    exact apparentAlpha_frumkinECCurrent p c t hk
  rw [hfun]
  exact frumkin_repulsive_curvature_neg p hc hg η

theorem frumkin_curvature_positive_iff (p : FrumkinParams) {c : ℝ} (hc : 0 < c)
    (_hg : p.g < 0) (η : ℝ) :
    let θ := frumkinTheta p c η
    0 < deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η
      ↔ 1 < (-p.g) * frumkinU θ p.γ := by
  intro θ
  rw [deriv_frumkinResponse_comp p hc η]
  unfold frumkinQEcurvature
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := frumkinTheta_mem p c η
  have hD := frumkinDenom_pos p hθ
  have hfac : 0 < p.f * θ * (1 - θ) := by
    have := p.f_pos
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : 0 < 1 - θ := by linarith [hθ.2]
    positivity
  have hC : 0 < (1 + p.g * θ * (1 - θ)) ^ 3 := pow_pos hD 3
  have hrewrite : p.f * θ * (1 - θ) * (-(p.g * frumkinU θ p.γ + 1))
      = (p.f * θ * (1 - θ)) * ((-p.g) * frumkinU θ p.γ - 1) := by ring
  rw [hrewrite]
  constructor
  · intro h
    have hp := (div_pos_iff_of_pos_right hC).mp h
    have hq : 0 < (-p.g) * frumkinU θ p.γ - 1 := by
      by_cases hlt : 0 < (-p.g) * frumkinU θ p.γ - 1
      · exact hlt
      · have hle : (-p.g) * frumkinU θ p.γ - 1 ≤ 0 := le_of_not_gt hlt
        have : (p.f * θ * (1 - θ)) * ((-p.g) * frumkinU θ p.γ - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hfac.le hle
        linarith
    linarith
  · intro h1
    have hpos : 0 < (-p.g) * frumkinU θ p.γ - 1 := by linarith
    exact div_pos (mul_pos hfac hpos) hC

/-- Existence of a coverage `θ ∈ (0,1)` with `Γ u(θ, γ) > 1` whenever
`Γ > 1 / max(γ, 1 - γ)`.  The endpoint direction follows the sign of `γ - 1/2`:
for `γ > 1/2` the maximum is `γ` approached as `θ → 1⁻`; for `γ ≤ 1/2` the
maximum is `1 - γ` approached as `θ → 0⁺`. -/
theorem exists_frumkinU_gt_of_threshold
    {γ Γ : ℝ} (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
    (hΓ1 : 1 < Γ) (hthr : 1 / max γ (1 - γ) < Γ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, 1 / Γ < frumkinU θ γ := by
  have hΓpos : 0 < Γ := by linarith
  have hmaxpos : 0 < max γ (1 - γ) := by
    have hle : (1 / 2 : ℝ) ≤ max γ (1 - γ) := by
      nlinarith [le_max_left γ (1 - γ), le_max_right γ (1 - γ)]
    linarith
  have hinv : 1 / Γ < max γ (1 - γ) := by
    have h1 : 1 < Γ * max γ (1 - γ) := (div_lt_iff₀ hmaxpos).mp hthr
    have h2 : 1 < max γ (1 - γ) * Γ := by linarith [mul_comm (max γ (1 - γ)) Γ]
    exact (div_lt_iff₀ hΓpos).mpr h2
  have hcont : Continuous fun θ : ℝ => frumkinU θ γ := by
    unfold frumkinU
    fun_prop
  have hcontid : Continuous fun θ : ℝ => θ := continuous_id
  by_cases hγhalf : (1 / 2 : ℝ) < γ
  · have hmaxeq : max γ (1 - γ) = γ := max_eq_left (by linarith)
    have htarget : 1 / Γ < γ := by simpa [hmaxeq] using hinv
    have htend : Tendsto (fun θ : ℝ => frumkinU θ γ) (𝓝[<] (1 : ℝ)) (𝓝 γ) := by
      have h := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa [frumkinU] using h
    have hev : ∀ᶠ θ in 𝓝[<] (1 : ℝ), 1 / Γ < frumkinU θ γ :=
      htend.eventually (eventually_gt_nhds htarget)
    have hev0 : ∀ᶠ θ in 𝓝[<] (1 : ℝ), 0 < θ := by
      have htendid : Tendsto (fun θ : ℝ => θ) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
        (hcontid.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      exact htendid.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
    have hev1 : ∀ᶠ θ in 𝓝[<] (1 : ℝ), θ < 1 := self_mem_nhdsWithin
    obtain ⟨θ, h1, h0, hlt⟩ := (hev.and (hev0.and hev1)).exists
    exact ⟨θ, ⟨h0, hlt⟩, h1⟩
  · have hγle : γ ≤ 1 / 2 := le_of_not_gt hγhalf
    have hmaxeq : max γ (1 - γ) = 1 - γ := max_eq_right (by linarith)
    have htarget : 1 / Γ < 1 - γ := by simpa [hmaxeq] using hinv
    have htend : Tendsto (fun θ : ℝ => frumkinU θ γ) (𝓝[>] (0 : ℝ)) (𝓝 (1 - γ)) := by
      have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [frumkinU] using h
    have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 / Γ < frumkinU θ γ :=
      htend.eventually (eventually_gt_nhds htarget)
    have hev0 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
    have hev1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < 1 := by
      have htendid : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (hcontid.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      exact htendid.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨θ, h1, h0, hlt⟩ := (hev.and (hev0.and hev1)).exists
    exact ⟨θ, ⟨h0, hlt⟩, h1⟩

/-- Exact positive-curvature threshold for attractive Frumkin interactions in the
quasi-equilibrium single-cycle model. -/
theorem frumkin_qe_threshold_iff
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (Γ : ℝ) (hΓ1 : 1 < Γ) (hΓ4 : Γ < 4) :
    (∃ (p : FrumkinParams) (c η : ℝ), 0 < c ∧ p.g = -Γ ∧ p.γ = γ ∧
      0 < deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η)
      ↔ 1 / max γ (1 - γ) < Γ := by
  constructor
  · rintro ⟨p, c, η, hc, hg, hγp, hpos⟩
    have hgneg : p.g < 0 := by rw [hg]; linarith
    have hiff := frumkin_curvature_positive_iff p hc hgneg η
    have hΓu : 1 < (-p.g) * frumkinU (frumkinTheta p c η) p.γ := hiff.mp hpos
    rw [hg, hγp] at hΓu
    have hΓpos : 0 < Γ := by linarith
    have hθ : frumkinTheta p c η ∈ Set.Ioo (0 : ℝ) 1 := frumkinTheta_mem p c η
    have hle := frumkinU_le_max (frumkinTheta p c η) γ hθ
    have hlt : 1 / Γ < frumkinU (frumkinTheta p c η) γ := by
      have h2 : 1 < frumkinU (frumkinTheta p c η) γ * Γ := by
        linarith [mul_comm Γ (frumkinU (frumkinTheta p c η) γ)]
      exact (div_lt_iff₀ hΓpos).mpr (by linarith [mul_comm Γ (frumkinU (frumkinTheta p c η) γ)] : 1 < frumkinU (frumkinTheta p c η) γ * Γ)
    have hmaxpos : 0 < max γ (1 - γ) := by
      have hle' : (1 / 2 : ℝ) ≤ max γ (1 - γ) := by
        nlinarith [le_max_left γ (1 - γ), le_max_right γ (1 - γ)]
      linarith
    have hltmax : 1 / Γ < max γ (1 - γ) := lt_of_lt_of_le hlt hle
    have h1 : 1 < max γ (1 - γ) * Γ := (div_lt_iff₀ hΓpos).mp hltmax
    have h2 : 1 < Γ * max γ (1 - γ) := by linarith [mul_comm (max γ (1 - γ)) Γ]
    exact (div_lt_iff₀ hmaxpos).mpr h2
  · intro hthr
    obtain ⟨θ, hθ, hΓu⟩ := exists_frumkinU_gt_of_threshold hγ0 hγ1 hΓ1 hthr
    let p : FrumkinParams := {
      K0 := 1
      g := -Γ
      γ := γ
      f := 1
      K0_pos := by norm_num
      g_gt := by linarith
      γ_mem := ⟨hγ0, hγ1⟩
      f_pos := by norm_num }
    let η : ℝ := Real.log (θ / (1 - θ)) + (-Γ) * θ
    have hQEA : FrumkinQEA p 1 η θ := by
      constructor
      · exact hθ
      · unfold frumkinPhi
        dsimp [p, η]
        have h1 : (1 : ℝ) * 1 = 1 := by norm_num
        rw [h1, Real.log_one, zero_add, one_mul]
    have hθ_eq : frumkinTheta p 1 η = θ := by
      have hspec := frumkinTheta_spec p 1 η
      exact ((frumkinTheta_existsUnique p 1 η).unique hQEA hspec).symm
    have hgneg : p.g < 0 := by dsimp [p]; linarith
    refine ⟨p, 1, η, by norm_num, rfl, rfl, ?_⟩
    have hiff := frumkin_curvature_positive_iff p (c := 1) (by norm_num) hgneg η
    dsimp only at hiff
    apply hiff.mpr
    rw [hθ_eq]
    dsimp [p]
    have hbit : 1 < Γ * frumkinU θ γ := by
      have h := (div_lt_iff₀ (by linarith : 0 < Γ)).mp hΓu
      linarith [mul_comm (frumkinU θ γ) Γ]
    simpa [mul_comm] using hbit

theorem frumkin_threshold_iff
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (Γ : ℝ) (hΓ1 : 1 < Γ) (hΓ4 : Γ < 4) :
    (∃ (p : FrumkinParams) (c η : ℝ), 0 < c ∧ p.g = -Γ ∧ p.γ = γ ∧
      0 < deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η)
      ↔ 1 / max γ (1 - γ) < Γ :=
  frumkin_qe_threshold_iff γ hγ0 hγ1 Γ hΓ1 hΓ4

/-! ## B(ii′): two-step irreversible full-kinetic single cycle -/

/-- Two-step irreversible Frumkin model parameters (`g = -Γ`). -/
structure TwoStepFrumkinParams where
  k1 : ℝ
  k2 : ℝ
  α1 : ℝ
  α2 : ℝ
  γ1 : ℝ
  γ2 : ℝ
  Γ : ℝ
  hk1 : 0 < k1
  hk2 : 0 < k2
  hγ1 : 0 ≤ γ1
  hγ2 : 0 ≤ γ2
  hΓ : 0 < Γ

/-- Forward rate of step 1 at coverage `θ` and overpotential `η`. -/
def twoStepRate1 (p : TwoStepFrumkinParams) (θ η : ℝ) : ℝ :=
  p.k1 * (1 - θ) * Real.exp (p.α1 * η + p.γ1 * p.Γ * θ)

/-- Forward rate of step 2 at coverage `θ` and overpotential `η`. -/
def twoStepRate2 (p : TwoStepFrumkinParams) (θ η : ℝ) : ℝ :=
  p.k2 * θ * Real.exp (p.α2 * η - p.γ2 * p.Γ * θ)

/-- Coverage-dependent factor `γ₁(1-θ)² + γ₂θ²` in the two-step model. -/
def twoStepU (θ γ1 γ2 : ℝ) : ℝ := γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2

/-- Scalar two-step full-kinetic curvature formula. -/
def twoStepCurvatureScalar (θ γ1 γ2 Γ α1 α2 : ℝ) : ℝ :=
  θ * (1 - θ) * (α1 - α2) ^ 2
    * (Γ * (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) - 1)
    / (1 - Γ * (γ1 + γ2) * θ * (1 - θ)) ^ 3

/-- Structure form of the two-step curvature formula. -/
def twoStepCurvature (p : TwoStepFrumkinParams) (θ : ℝ) : ℝ :=
  twoStepCurvatureScalar θ p.γ1 p.γ2 p.Γ p.α1 p.α2

theorem twoStepCurvature_degenerate (θ γ1 γ2 Γ : ℝ) {α1 α2 : ℝ} (hα : α1 = α2) :
    twoStepCurvatureScalar θ γ1 γ2 Γ α1 α2 = 0 := by
  subst α1
  unfold twoStepCurvatureScalar
  ring

theorem twoStepCurvature_degenerate_struct (p : TwoStepFrumkinParams) (θ : ℝ)
    (hα : p.α1 = p.α2) : twoStepCurvature p θ = 0 :=
  twoStepCurvature_degenerate θ p.γ1 p.γ2 p.Γ hα

theorem twoStepU_le_max (θ γ1 γ2 : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ1 : 0 ≤ γ1) (_hγ2 : 0 ≤ γ2) :
    twoStepU θ γ1 γ2 ≤ max γ1 γ2 := by
  unfold twoStepU
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2
  set M := max γ1 γ2
  have hM1 : γ1 ≤ M := le_max_left γ1 γ2
  have hM2 : γ2 ≤ M := le_max_right γ1 γ2
  have hM0 : 0 ≤ M := le_trans hγ1 hM1
  have hsumle : (1 - θ) ^ 2 + θ ^ 2 ≤ 1 := by
    have : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0.le (by linarith)
    nlinarith
  have h1 : γ1 * (1 - θ) ^ 2 ≤ M * (1 - θ) ^ 2 :=
    mul_le_mul_of_nonneg_right hM1 (sq_nonneg _)
  have h2 : γ2 * θ ^ 2 ≤ M * θ ^ 2 :=
    mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
  have h3 : M * ((1 - θ) ^ 2 + θ ^ 2) ≤ M := by
    have := mul_le_mul_of_nonneg_left hsumle hM0
    simpa using this
  have h4 : M * (1 - θ) ^ 2 + M * θ ^ 2 = M * ((1 - θ) ^ 2 + θ ^ 2) := by ring
  linarith

theorem exists_twoStepU_gt_of_threshold
    {γ1 γ2 Γ : ℝ} (_hγ1 : 0 ≤ γ1) (_hγ2 : 0 ≤ γ2)
    (hmaxpos : 0 < max γ1 γ2) (hΓ : 0 < Γ)
    (hthr : 1 / max γ1 γ2 < Γ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      1 / Γ < twoStepU θ γ1 γ2
        ∧ 0 < 1 - Γ * (γ1 + γ2) * θ * (1 - θ) := by
  have hinv : 1 / Γ < max γ1 γ2 := by
    have h1 : 1 < Γ * max γ1 γ2 := (div_lt_iff₀ hmaxpos).mp hthr
    have h2 : 1 < max γ1 γ2 * Γ := by linarith [mul_comm (max γ1 γ2) Γ]
    exact (div_lt_iff₀ hΓ).mpr h2
  have hcontU : Continuous fun θ : ℝ => twoStepU θ γ1 γ2 := by
    unfold twoStepU
    fun_prop
  have hcontD : Continuous fun θ : ℝ => 1 - Γ * (γ1 + γ2) * θ * (1 - θ) := by
    fun_prop
  have hcontid : Continuous fun θ : ℝ => θ := continuous_id
  by_cases hγcmp : γ1 < γ2
  · have hmaxeq : max γ1 γ2 = γ2 := max_eq_right (by linarith)
    have htarget : 1 / Γ < γ2 := by simpa [hmaxeq] using hinv
    have htendU : Tendsto (fun θ : ℝ => twoStepU θ γ1 γ2) (𝓝[<] (1 : ℝ)) (𝓝 γ2) := by
      have h := (hcontU.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa [twoStepU] using h
    have hevU : ∀ᶠ θ in 𝓝[<] (1 : ℝ), 1 / Γ < twoStepU θ γ1 γ2 :=
      htendU.eventually (eventually_gt_nhds htarget)
    have htendD : Tendsto (fun θ : ℝ => 1 - Γ * (γ1 + γ2) * θ * (1 - θ))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h := (hcontD.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      have hv : (fun θ : ℝ => 1 - Γ * (γ1 + γ2) * θ * (1 - θ)) 1 = 1 := by ring
      simpa [hv] using h
    have hevD : ∀ᶠ θ in 𝓝[<] (1 : ℝ), 0 < 1 - Γ * (γ1 + γ2) * θ * (1 - θ) :=
      htendD.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
    have hev0 : ∀ᶠ θ in 𝓝[<] (1 : ℝ), 0 < θ := by
      have htendid : Tendsto (fun θ : ℝ => θ) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
        (hcontid.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      exact htendid.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
    have hev1 : ∀ᶠ θ in 𝓝[<] (1 : ℝ), θ < 1 := self_mem_nhdsWithin
    obtain ⟨θ, hU, hD, h0, hlt⟩ := (hevU.and (hevD.and (hev0.and hev1))).exists
    exact ⟨θ, ⟨h0, hlt⟩, hU, hD⟩
  · have hγle : γ2 ≤ γ1 := le_of_not_gt hγcmp
    have hmaxeq : max γ1 γ2 = γ1 := max_eq_left hγle
    have htarget : 1 / Γ < γ1 := by simpa [hmaxeq] using hinv
    have htendU : Tendsto (fun θ : ℝ => twoStepU θ γ1 γ2) (𝓝[>] (0 : ℝ)) (𝓝 γ1) := by
      have h := (hcontU.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [twoStepU] using h
    have hevU : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 / Γ < twoStepU θ γ1 γ2 :=
      htendU.eventually (eventually_gt_nhds htarget)
    have htendD : Tendsto (fun θ : ℝ => 1 - Γ * (γ1 + γ2) * θ * (1 - θ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h := (hcontD.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hv : (fun θ : ℝ => 1 - Γ * (γ1 + γ2) * θ * (1 - θ)) 0 = 1 := by ring
      simpa [hv] using h
    have hevD : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < 1 - Γ * (γ1 + γ2) * θ * (1 - θ) :=
      htendD.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
    have hev0 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
    have hev1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < 1 := by
      have htendid : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (hcontid.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      exact htendid.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨θ, hU, hD, h0, hlt⟩ := (hevU.and (hevD.and (hev0.and hev1))).exists
    exact ⟨θ, ⟨h0, hlt⟩, hU, hD⟩

/-- Exact threshold for the two-step irreversible full-kinetic single cycle,
with independent interaction factors `γ₁, γ₂` and `α₁ ≠ α₂`. -/
theorem frumkin_twostep_threshold_iff
    (γ1 γ2 Γ α1 α2 : ℝ) (hγ1 : 0 ≤ γ1) (hγ2 : 0 ≤ γ2)
    (hmaxpos : 0 < max γ1 γ2) (hΓ : 0 < Γ) (hα : α1 ≠ α2) :
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        0 < 1 - Γ * (γ1 + γ2) * θ * (1 - θ)
          ∧ 0 < twoStepCurvatureScalar θ γ1 γ2 Γ α1 α2)
      ↔ 1 / max γ1 γ2 < Γ := by
  have hαsq : 0 < (α1 - α2) ^ 2 := by
    have hne : α1 - α2 ≠ 0 := sub_ne_zero.mpr hα
    exact sq_pos_of_ne_zero hne
  constructor
  · rintro ⟨θ, hθ, hD, hcurv⟩
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : 0 < 1 - θ := by linarith [hθ.2]
    have hC : 0 < (1 - Γ * (γ1 + γ2) * θ * (1 - θ)) ^ 3 := pow_pos hD 3
    have hA : 0 < θ * (1 - θ) * (α1 - α2) ^ 2 := by positivity
    unfold twoStepCurvatureScalar at hcurv
    have hprod : 0 < θ * (1 - θ) * (α1 - α2) ^ 2
        * (Γ * (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) - 1) := by
      have h := (div_pos_iff_of_pos_right hC).mp hcurv
      exact h
    have hB : 0 < Γ * (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) - 1 := by
      by_cases hpos : 0 < Γ * (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) - 1
      · exact hpos
      · have hle : Γ * (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) - 1 ≤ 0 := le_of_not_gt hpos
        have : θ * (1 - θ) * (α1 - α2) ^ 2
            * (Γ * (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hA.le hle
        linarith
    have hU : 1 / Γ < twoStepU θ γ1 γ2 := by
      unfold twoStepU
      have h2 : 1 < (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) * Γ := by
        have : 1 < Γ * (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) := by linarith
        linarith [mul_comm (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) Γ]
      exact (div_lt_iff₀ hΓ).mpr h2
    have hle := twoStepU_le_max θ γ1 γ2 hθ hγ1 hγ2
    have hltmax : 1 / Γ < max γ1 γ2 := lt_of_lt_of_le hU hle
    have h1 : 1 < max γ1 γ2 * Γ := (div_lt_iff₀ hΓ).mp hltmax
    have h2 : 1 < Γ * max γ1 γ2 := by linarith [mul_comm (max γ1 γ2) Γ]
    exact (div_lt_iff₀ hmaxpos).mpr h2
  · intro hthr
    obtain ⟨θ, hθ, hU, hD⟩ :=
      exists_twoStepU_gt_of_threshold hγ1 hγ2 hmaxpos hΓ hthr
    refine ⟨θ, hθ, hD, ?_⟩
    unfold twoStepCurvatureScalar
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : 0 < 1 - θ := by linarith [hθ.2]
    have hC : 0 < (1 - Γ * (γ1 + γ2) * θ * (1 - θ)) ^ 3 := pow_pos hD 3
    have hA : 0 < θ * (1 - θ) * (α1 - α2) ^ 2 := by positivity
    have hB : 0 < Γ * (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) - 1 := by
      have h2 : 1 < (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) * Γ :=
        (div_lt_iff₀ hΓ).mp hU
      have hU2 : twoStepU θ γ1 γ2 = γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2 := rfl
      have : 1 < Γ * (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) := by
        linarith [mul_comm (γ1 * (1 - θ) ^ 2 + γ2 * θ ^ 2) Γ]
      linarith
    exact div_pos (mul_pos hA hB) hC

/-- Degenerate two-step case `α₁ = α₂`: the full-kinetic curvature vanishes
identically (no positive curvature can be produced). -/
theorem frumkin_twostep_degenerate_curvature
    (θ γ1 γ2 Γ : ℝ) {α1 α2 : ℝ} (hα : α1 = α2) :
    twoStepCurvatureScalar θ γ1 γ2 Γ α1 α2 = 0 :=
  twoStepCurvature_degenerate θ γ1 γ2 Γ hα

theorem frumkin_twostep_no_positive_curvature_of_eq
    (θ γ1 γ2 Γ : ℝ) {α1 α2 : ℝ} (hα : α1 = α2) :
    ¬ (0 < twoStepCurvatureScalar θ γ1 γ2 Γ α1 α2) := by
  rw [twoStepCurvature_degenerate θ γ1 γ2 Γ hα]
  exact lt_irrefl 0


/-! ## Bridge to native lattice-gas free energy and Langmuir coverage -/

/-- The Frumkin isotherm potential `frumkinPhi` is the coverage derivative of the
native `Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.freeEnergy` divided by temperature,
with interaction parameter `W / t`. -/
theorem frumkinPhi_eq_freeEnergy_deriv (t W : ℝ) (ht : t ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi (W / t) θ =
      deriv (Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.freeEnergy t W) θ / t := by
  rw [(Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.freeEnergy_hasDerivAt t W hθ).deriv]
  unfold Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi
  field_simp [ht]

/-- At zero lateral interaction, the Frumkin potential of a native Langmuir
coverage is the logarithm of the activity `K p`. -/
theorem frumkinPhi_zero_langmuir_coverage (K p : ℝ) (hK : 0 < K) (hp : 0 < p) :
    Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi 0
        (Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p) =
      Real.log (K * p) := by
  unfold Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi
    Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage
  have hkp : 0 < K * p := mul_pos hK hp
  have hden : 0 < 1 + K * p := by linarith
  have hratio : K * p / (1 + K * p) / (1 - K * p / (1 + K * p)) = K * p := by
    field_simp [hden.ne']
    ring
  rw [hratio]
  simp


end
end FormalChemResearch.ElectrocatalysisLimits
