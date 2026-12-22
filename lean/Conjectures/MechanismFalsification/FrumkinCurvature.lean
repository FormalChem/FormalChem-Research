import Conjectures.MechanismFalsification.Defs
import Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-!
# Frumkin interaction curvature thresholds (Theorem B)

This module formalizes the exact curvature criterion for attractive Frumkin
interactions in the quasi-equilibrium single-cycle model of
`Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel`, together with
the two-step irreversible full-kinetics threshold and the inverse lower bound
on `|g|` from an observed positive curvature peak.
-/

namespace Conjectures.MechanismFalsification.FrumkinCurvature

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
theorem deriv_frumkinResponse_comp (p : FrumkinParams) {c : ℝ} (hc : 0 < c) (η : ℝ) :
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
    (hg : p.g < 0) (η : ℝ) :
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
    {γ Γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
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
    (hγ1 : 0 ≤ γ1) (hγ2 : 0 ≤ γ2) :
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
    {γ1 γ2 Γ : ℝ} (hγ1 : 0 ≤ γ1) (hγ2 : 0 ≤ γ2)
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

/-! ## B(ii″): end-to-end `deriv` formalization of the two-step full-kinetic model -/

/-- Log-odds plus linear interaction term governing the two-step steady state. -/
def twoStepPhi (p : TwoStepFrumkinParams) (θ : ℝ) : ℝ :=
  Real.log (θ / (1 - θ)) - p.Γ * (p.γ1 + p.γ2) * θ

theorem twoStepPhi_eq_frumkinPhi (p : TwoStepFrumkinParams) (θ : ℝ) :
    twoStepPhi p θ = frumkinPhi (-(p.Γ * (p.γ1 + p.γ2))) θ := by
  unfold twoStepPhi frumkinPhi
  ring

/-- Log-odds drive of the two-step steady-state equation. -/
def twoStepDrive (p : TwoStepFrumkinParams) (η : ℝ) : ℝ :=
  Real.log (p.k1 / p.k2) + (p.α1 - p.α2) * η

theorem twoStepStable_of_lt_four {p : TwoStepFrumkinParams}
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) :
    -4 < -(p.Γ * (p.γ1 + p.γ2)) := by
  linarith

/-- Unique stable steady-state coverage of the two-step irreversible Frumkin model. -/
def twoStepTheta (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) : ℝ :=
  let _ := twoStepStable_of_lt_four hstable
  frumkinPhiInv (-(p.Γ * (p.γ1 + p.γ2))) (twoStepDrive p η)

theorem twoStepTheta_mem (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    twoStepTheta p hstable η ∈ Set.Ioo (0 : ℝ) 1 :=
  (frumkinPhiInv_spec (twoStepStable_of_lt_four hstable) (twoStepDrive p η)).1

theorem twoStepPhi_twoStepTheta (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    twoStepPhi p (twoStepTheta p hstable η) = twoStepDrive p η :=
  (twoStepPhi_eq_frumkinPhi p (twoStepTheta p hstable η)).trans
    (frumkinPhiInv_spec (twoStepStable_of_lt_four hstable) (twoStepDrive p η)).2

theorem twoStepRate1_eq_twoStepRate2 (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    twoStepRate1 p (twoStepTheta p hstable η) η
      = twoStepRate2 p (twoStepTheta p hstable η) η := by
  let θ := twoStepTheta p hstable η
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := twoStepTheta_mem p hstable η
  have hθ0 : 0 < θ := hθ.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hrate1 : 0 < twoStepRate1 p θ η :=
    mul_pos (mul_pos p.hk1 h1θ) (Real.exp_pos _)
  have hrate2 : 0 < twoStepRate2 p θ η :=
    mul_pos (mul_pos p.hk2 hθ0) (Real.exp_pos _)
  have hlog : Real.log (θ / (1 - θ)) = twoStepDrive p η + p.Γ * (p.γ1 + p.γ2) * θ := by
    have h := twoStepPhi_twoStepTheta p hstable η
    unfold twoStepPhi at h
    linarith
  have hlog1 : Real.log (twoStepRate1 p θ η)
      = Real.log p.k1 + Real.log (1 - θ) + (p.α1 * η + p.γ1 * p.Γ * θ) := by
    unfold twoStepRate1
    rw [Real.log_mul (mul_ne_zero p.hk1.ne' h1θ.ne') (Real.exp_pos _).ne',
      Real.log_mul p.hk1.ne' h1θ.ne', Real.log_exp]
  have hlog2 : Real.log (twoStepRate2 p θ η)
      = Real.log p.k2 + Real.log θ + (p.α2 * η - p.γ2 * p.Γ * θ) := by
    unfold twoStepRate2
    rw [Real.log_mul (mul_ne_zero p.hk2.ne' hθ0.ne') (Real.exp_pos _).ne',
      Real.log_mul p.hk2.ne' hθ0.ne', Real.log_exp]
  have hlog_eq : Real.log (twoStepRate1 p θ η) = Real.log (twoStepRate2 p θ η) := by
    rw [hlog1, hlog2]
    have hklog : Real.log (p.k1 / p.k2) = Real.log p.k1 - Real.log p.k2 :=
      Real.log_div p.hk1.ne' p.hk2.ne'
    have hθlog : Real.log (θ / (1 - θ)) = Real.log θ - Real.log (1 - θ) :=
      Real.log_div hθ0.ne' h1θ.ne'
    rw [hθlog] at hlog
    unfold twoStepDrive at hlog
    linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr hrate1) (Set.mem_Ioi.mpr hrate2) hlog_eq

/-- True steady-state flux `j(η) = r₁(θ(η), η) = r₂(θ(η), η)`. -/
def twoStepFlux (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) : ℝ :=
  twoStepRate1 p (twoStepTheta p hstable η) η

theorem twoStepFlux_pos (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    0 < twoStepFlux p hstable η := by
  unfold twoStepFlux twoStepRate1
  have hθ := twoStepTheta_mem p hstable η
  have h1θ : 0 < 1 - twoStepTheta p hstable η := sub_pos.mpr hθ.2
  exact mul_pos (mul_pos p.hk1 h1θ) (Real.exp_pos _)

theorem twoStepDenom_pos (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    0 < 1 - p.Γ * (p.γ1 + p.γ2) * twoStepTheta p hstable η
          * (1 - twoStepTheta p hstable η) := by
  let θ := twoStepTheta p hstable η
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := twoStepTheta_mem p hstable η
  have hge := frumkinPhi_deriv_ge (-(p.Γ * (p.γ1 + p.γ2))) hθ
  have hprod : 0 < θ * (1 - θ) := mul_pos hθ.1 (sub_pos.mpr hθ.2)
  have h1 : 4 - p.Γ * (p.γ1 + p.γ2) ≤ 1 / (θ * (1 - θ)) - p.Γ * (p.γ1 + p.γ2) := by
    linarith [hge]
  have h2 := mul_le_mul_of_nonneg_right h1 hprod.le
  have h3 : (1 / (θ * (1 - θ))) * (θ * (1 - θ)) = 1 := by
    rw [one_div]
    exact inv_mul_cancel₀ hprod.ne'
  have h4 : (4 - p.Γ * (p.γ1 + p.γ2)) * (θ * (1 - θ))
      = 4 * (θ * (1 - θ)) - p.Γ * (p.γ1 + p.γ2) * θ * (1 - θ) := by ring
  have h5 : (1 / (θ * (1 - θ)) - p.Γ * (p.γ1 + p.γ2)) * (θ * (1 - θ))
      = 1 - p.Γ * (p.γ1 + p.γ2) * θ * (1 - θ) := by
    rw [sub_mul, h3]
    ring
  rw [h4, h5] at h2
  have hleft : 0 < 4 * (θ * (1 - θ)) - p.Γ * (p.γ1 + p.γ2) * θ * (1 - θ) := by
    rw [← h4]
    exact mul_pos (by linarith) hprod
  change 0 < 1 - p.Γ * (p.γ1 + p.γ2) * θ * (1 - θ)
  linarith

theorem hasDerivAt_twoStepTheta (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    HasDerivAt (twoStepTheta p hstable)
      ((p.α1 - p.α2) * twoStepTheta p hstable η * (1 - twoStepTheta p hstable η)
        / (1 - p.Γ * (p.γ1 + p.γ2) * twoStepTheta p hstable η
             * (1 - twoStepTheta p hstable η))) η := by
  have hg : -4 < -(p.Γ * (p.γ1 + p.γ2)) := twoStepStable_of_lt_four hstable
  have hdrive : HasDerivAt (twoStepDrive p) (p.α1 - p.α2) η := by
    have h1 : HasDerivAt (fun z : ℝ => (p.α1 - p.α2) * z) (p.α1 - p.α2) η := by
      simpa using (hasDerivAt_id η).const_mul (p.α1 - p.α2)
    have h2 := h1.const_add (Real.log (p.k1 / p.k2))
    have hfun : (fun z : ℝ => Real.log (p.k1 / p.k2) + (p.α1 - p.α2) * z)
        = twoStepDrive p := by
      funext z
      rfl
    rw [hfun] at h2
    exact h2
  have hinner := (hasDerivAt_frumkinPhiInv hg (twoStepDrive p η)).comp η hdrive
  have hfun : frumkinPhiInv (-(p.Γ * (p.γ1 + p.γ2))) ∘ twoStepDrive p
      = twoStepTheta p hstable := by
    funext z
    rfl
  rw [hfun] at hinner
  have hinner' : HasDerivAt (twoStepTheta p hstable)
      ((twoStepTheta p hstable η) * (1 - twoStepTheta p hstable η)
        / (1 + (-(p.Γ * (p.γ1 + p.γ2))) * twoStepTheta p hstable η
             * (1 - twoStepTheta p hstable η)) * (p.α1 - p.α2)) η := hinner
  apply hinner'.congr_deriv
  have hD : 1 - p.Γ * (p.γ1 + p.γ2) * twoStepTheta p hstable η
      * (1 - twoStepTheta p hstable η) ≠ 0 :=
    (twoStepDenom_pos p hstable η).ne'
  have hD' : 1 + (-(p.Γ * (p.γ1 + p.γ2))) * twoStepTheta p hstable η
      * (1 - twoStepTheta p hstable η) ≠ 0 := by
    have : 1 + (-(p.Γ * (p.γ1 + p.γ2))) * twoStepTheta p hstable η
          * (1 - twoStepTheta p hstable η)
        = 1 - p.Γ * (p.γ1 + p.γ2) * twoStepTheta p hstable η
            * (1 - twoStepTheta p hstable η) := by ring
    rw [this]
    exact hD
  field_simp [hD']
  ring

theorem twoStepFlux_log_eq (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    Real.log (twoStepFlux p hstable η)
      = Real.log p.k1 + Real.log (1 - twoStepTheta p hstable η)
          + (p.α1 * η + p.γ1 * p.Γ * twoStepTheta p hstable η) := by
  unfold twoStepFlux twoStepRate1
  have hθ := twoStepTheta_mem p hstable η
  have h1θ : 0 < 1 - twoStepTheta p hstable η := sub_pos.mpr hθ.2
  rw [Real.log_mul (mul_ne_zero p.hk1.ne' h1θ.ne') (Real.exp_pos _).ne',
    Real.log_mul p.hk1.ne' h1θ.ne', Real.log_exp]

theorem hasDerivAt_log_twoStepFlux (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    HasDerivAt (fun s => Real.log (twoStepFlux p hstable s))
      (p.α1 + (p.γ1 * p.Γ - 1 / (1 - twoStepTheta p hstable η))
        * ((p.α1 - p.α2) * twoStepTheta p hstable η * (1 - twoStepTheta p hstable η)
          / (1 - p.Γ * (p.γ1 + p.γ2) * twoStepTheta p hstable η
               * (1 - twoStepTheta p hstable η)))) η := by
  let θ := twoStepTheta p hstable η
  have hθmem : θ ∈ Set.Ioo (0 : ℝ) 1 := twoStepTheta_mem p hstable η
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθmem.2).ne'
  let θ' : ℝ := (p.α1 - p.α2) * θ * (1 - θ)
    / (1 - p.Γ * (p.γ1 + p.γ2) * θ * (1 - θ))
  have hθ : HasDerivAt (twoStepTheta p hstable) θ' η :=
    hasDerivAt_twoStepTheta p hstable η
  have hlin : HasDerivAt (fun s : ℝ => 1 - twoStepTheta p hstable s) (-θ') η := by
    have h := (hasDerivAt_const (x := η) (1 : ℝ)).sub hθ
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - twoStepTheta p hstable)
        = fun s : ℝ => 1 - twoStepTheta p hstable s := by funext s; rfl
    rw [hfun] at h
    simpa using h
  have hlog1θ := hlin.log h1θ
  have hlin2 : HasDerivAt
      (fun s : ℝ => p.α1 * s + p.γ1 * p.Γ * twoStepTheta p hstable s)
      (p.α1 + p.γ1 * p.Γ * θ') η := by
    have h1 : HasDerivAt (fun s : ℝ => p.α1 * s) p.α1 η := by
      simpa using (hasDerivAt_id η).const_mul p.α1
    have h2 : HasDerivAt (fun s : ℝ => p.γ1 * p.Γ * twoStepTheta p hstable s)
        (p.γ1 * p.Γ * θ') η := by
      simpa [mul_assoc] using hθ.const_mul (p.γ1 * p.Γ)
    have h3 := h1.add h2
    have hfun : ((fun s : ℝ => p.α1 * s) +
        (fun s : ℝ => p.γ1 * p.Γ * twoStepTheta p hstable s))
        = fun s : ℝ => p.α1 * s + p.γ1 * p.Γ * twoStepTheta p hstable s := by
      funext s; rfl
    rw [hfun] at h3
    exact h3
  have hsum := hlog1θ.add hlin2
  have htotal := (hasDerivAt_const (x := η) (Real.log p.k1)).add hsum
  have hfun : ((fun _ : ℝ => Real.log p.k1) +
      ((fun s : ℝ => Real.log (1 - twoStepTheta p hstable s)) +
        (fun s : ℝ => p.α1 * s + p.γ1 * p.Γ * twoStepTheta p hstable s)))
      = fun s : ℝ => Real.log (twoStepFlux p hstable s) := by
    funext s
    simp only [Pi.add_apply]
    rw [twoStepFlux_log_eq p hstable s]
    ring
  rw [hfun] at htotal
  apply htotal.congr_deriv
  have hD : 1 - p.Γ * (p.γ1 + p.γ2) * twoStepTheta p hstable η
      * (1 - twoStepTheta p hstable η) ≠ 0 :=
    (twoStepDenom_pos p hstable η).ne'
  have h1θ' : 1 - twoStepTheta p hstable η ≠ 0 :=
    (sub_pos.mpr (twoStepTheta_mem p hstable η).2).ne'
  dsimp only [θ, θ']
  field_simp [h1θ', hD]
  ring

/-- Rational function of coverage giving the log-flux derivative. -/
def twoStepQ (p : TwoStepFrumkinParams) (θ : ℝ) : ℝ :=
  (p.α1 - p.α2)
    * ((p.γ1 * p.Γ * θ * (1 - θ) - θ)
        / (1 - p.Γ * (p.γ1 + p.γ2) * θ * (1 - θ)))

theorem hasDerivAt_twoStepQ (p : TwoStepFrumkinParams) {θ : ℝ}
    (hD : 1 - p.Γ * (p.γ1 + p.γ2) * θ * (1 - θ) ≠ 0) :
    HasDerivAt (twoStepQ p)
      ((p.α1 - p.α2)
        * (p.Γ * (p.γ1 * (1 - θ) ^ 2 + p.γ2 * θ ^ 2) - 1)
        / (1 - p.Γ * (p.γ1 + p.γ2) * θ * (1 - θ)) ^ 2) θ := by
  have hD' : 1 - p.Γ * (p.γ1 + p.γ2) * (θ * (1 - θ)) ≠ 0 := by
    simpa [mul_assoc] using hD
  have hq : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * θ) θ := by
    have h1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) θ := by
      have h := (hasDerivAt_const (x := θ) (1 : ℝ)).sub (hasDerivAt_id θ)
      have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = fun x : ℝ => 1 - x := by
        funext x; rfl
      rw [hfun] at h
      simpa using h
    have h := (hasDerivAt_id θ).mul h1x
    have hfun : id * (fun x : ℝ => 1 - x) = fun x : ℝ => x * (1 - x) := by
      funext x; rfl
    rw [hfun] at h
    simp only [id_eq] at h
    have hval : (1 : ℝ) * (1 - θ) + θ * (-1) = 1 - 2 * θ := by ring
    rw [hval] at h
    exact h
  have hN : HasDerivAt (fun x : ℝ => p.γ1 * p.Γ * (x * (1 - x)) - x)
      (p.γ1 * p.Γ * (1 - 2 * θ) - 1) θ := by
    have h := (hq.const_mul (p.γ1 * p.Γ)).sub (hasDerivAt_id θ)
    have hfun : (fun x : ℝ => p.γ1 * p.Γ * (x * (1 - x))) - id
        = fun x : ℝ => p.γ1 * p.Γ * (x * (1 - x)) - x := by
      funext x; rfl
    rw [hfun] at h
    exact h
  have hDen : HasDerivAt (fun x : ℝ => 1 - p.Γ * (p.γ1 + p.γ2) * (x * (1 - x)))
      (-(p.Γ * (p.γ1 + p.γ2)) * (1 - 2 * θ)) θ := by
    have h := (hasDerivAt_const (x := θ) (1 : ℝ)).sub
      (hq.const_mul (p.Γ * (p.γ1 + p.γ2)))
    have hfun : ((fun _ : ℝ => (1 : ℝ)) -
        (fun x : ℝ => p.Γ * (p.γ1 + p.γ2) * (x * (1 - x))))
        = fun x : ℝ => 1 - p.Γ * (p.γ1 + p.γ2) * (x * (1 - x)) := by
      funext x; rfl
    rw [hfun] at h
    simpa using h
  have hdiv := hN.div hDen hD'
  have hQ := hdiv.const_mul (p.α1 - p.α2)
  have hQfun : (fun y : ℝ => (p.α1 - p.α2) *
      (((fun x : ℝ => p.γ1 * p.Γ * (x * (1 - x)) - x) /
        fun x : ℝ => 1 - p.Γ * (p.γ1 + p.γ2) * (x * (1 - x))) y)) = twoStepQ p := by
    funext x
    simp only [Pi.div_apply]
    unfold twoStepQ
    ring
  rw [hQfun] at hQ
  refine hQ.congr_deriv ?_
  field_simp [hD, hD']
  ring

theorem deriv_log_twoStepFlux_eq (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    deriv (fun s => Real.log (twoStepFlux p hstable s)) η
      = p.α1 + twoStepQ p (twoStepTheta p hstable η) := by
  rw [(hasDerivAt_log_twoStepFlux p hstable η).deriv]
  have h1θ : 1 - twoStepTheta p hstable η ≠ 0 :=
    (sub_pos.mpr (twoStepTheta_mem p hstable η).2).ne'
  have hD : 1 - p.Γ * (p.γ1 + p.γ2) * twoStepTheta p hstable η
      * (1 - twoStepTheta p hstable η) ≠ 0 :=
    (twoStepDenom_pos p hstable η).ne'
  unfold twoStepQ
  field_simp [h1θ, hD]

/-- End-to-end second derivative of the log steady-state flux equals the
scalar two-step curvature formula. -/
theorem deriv2_log_twoStepFlux_eq_twoStepCurvature
    (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ) :
    deriv (fun t => deriv (fun s => Real.log (twoStepFlux p hstable s)) t) η
      = twoStepCurvature p (twoStepTheta p hstable η) := by
  have hfun : (fun t => deriv (fun s => Real.log (twoStepFlux p hstable s)) t)
      = fun t => p.α1 + twoStepQ p (twoStepTheta p hstable t) := by
    funext t
    exact deriv_log_twoStepFlux_eq p hstable t
  rw [hfun]
  have hθ := hasDerivAt_twoStepTheta p hstable η
  have hD := twoStepDenom_pos p hstable η
  have hQ := hasDerivAt_twoStepQ p hD.ne'
  have hcomp := hQ.comp η hθ
  have hsum := hcomp.const_add p.α1
  change deriv (fun t => p.α1 + (twoStepQ p ∘ twoStepTheta p hstable) t) η
    = twoStepCurvature p (twoStepTheta p hstable η)
  rw [hsum.deriv]
  unfold twoStepCurvature twoStepCurvatureScalar
  field_simp [hD.ne']

/-- Exact threshold for the two-step full-kinetic single cycle stated in terms
of the genuine second derivative of `log j(η)`. -/
theorem frumkin_twostep_threshold_iff_deriv
    (γ1 γ2 Γ α1 α2 : ℝ) (hγ1 : 0 ≤ γ1) (hγ2 : 0 ≤ γ2)
    (hmaxpos : 0 < max γ1 γ2)
    (hGpos : 0 < Γ * (γ1 + γ2)) (hGlt : Γ * (γ1 + γ2) < 4)
    (hα : α1 ≠ α2) :
    (∃ (p : TwoStepFrumkinParams) (hstable : p.Γ * (p.γ1 + p.γ2) < 4) (η : ℝ),
        p.γ1 = γ1 ∧ p.γ2 = γ2 ∧ p.Γ = Γ ∧ p.α1 = α1 ∧ p.α2 = α2 ∧
          0 < deriv (fun t => deriv (fun s => Real.log (twoStepFlux p hstable s)) t) η)
      ↔ 1 / max γ1 γ2 < Γ := by
  have hsumpos : 0 < γ1 + γ2 := by
    by_contra hnot
    have hsumle : γ1 + γ2 ≤ 0 := le_of_not_gt hnot
    have hγ1' : γ1 ≤ 0 := by linarith
    have hγ2' : γ2 ≤ 0 := by linarith
    have hmaxle : max γ1 γ2 ≤ 0 := max_le hγ1' hγ2'
    linarith
  have hΓpos : 0 < Γ := by
    by_contra hnot
    have hle : Γ ≤ 0 := le_of_not_gt hnot
    have : Γ * (γ1 + γ2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hsumpos.le
    linarith
  constructor
  · rintro ⟨p, hstable, η, hγ1p, hγ2p, hΓp, hα1p, hα2p, hpos⟩
    have hθ : twoStepTheta p hstable η ∈ Set.Ioo (0 : ℝ) 1 :=
      twoStepTheta_mem p hstable η
    have hD : 0 < 1 - p.Γ * (p.γ1 + p.γ2) * twoStepTheta p hstable η
        * (1 - twoStepTheta p hstable η) := twoStepDenom_pos p hstable η
    have hcurv : 0 < twoStepCurvatureScalar (twoStepTheta p hstable η) γ1 γ2 Γ α1 α2 := by
      rw [deriv2_log_twoStepFlux_eq_twoStepCurvature p hstable η] at hpos
      unfold twoStepCurvature at hpos
      rwa [hγ1p, hγ2p, hΓp, hα1p, hα2p] at hpos
    have hD' : 0 < 1 - Γ * (γ1 + γ2) * twoStepTheta p hstable η
        * (1 - twoStepTheta p hstable η) := by
      rwa [hγ1p, hγ2p, hΓp] at hD
    exact (frumkin_twostep_threshold_iff γ1 γ2 Γ α1 α2 hγ1 hγ2 hmaxpos hΓpos hα).mp
      ⟨twoStepTheta p hstable η, hθ, hD', hcurv⟩
  · intro hthr
    obtain ⟨θ, hθ, _hDθ, hcurvθ⟩ :=
      (frumkin_twostep_threshold_iff γ1 γ2 Γ α1 α2 hγ1 hγ2 hmaxpos hΓpos hα).mpr hthr
    let p : TwoStepFrumkinParams := {
      k1 := 1
      k2 := 1
      α1 := α1
      α2 := α2
      γ1 := γ1
      γ2 := γ2
      Γ := Γ
      hk1 := by norm_num
      hk2 := by norm_num
      hγ1 := hγ1
      hγ2 := hγ2
      hΓ := hΓpos }
    have hstable : p.Γ * (p.γ1 + p.γ2) < 4 := by
      dsimp [p]
      exact hGlt
    let η : ℝ := (twoStepPhi p θ - Real.log (p.k1 / p.k2)) / (p.α1 - p.α2)
    have hαne : p.α1 - p.α2 ≠ 0 := by
      dsimp [p]
      exact sub_ne_zero.mpr hα
    have hdrive_eq : twoStepDrive p η = twoStepPhi p θ := by
      unfold twoStepDrive
      dsimp only [η]
      field_simp [hαne]
      ring
    have hg : -4 < -(p.Γ * (p.γ1 + p.γ2)) := twoStepStable_of_lt_four hstable
    have hθeq : twoStepTheta p hstable η = θ := by
      apply (frumkinPhi_strictMonoOn hg).injOn (twoStepTheta_mem p hstable η) hθ
      calc frumkinPhi (-(p.Γ * (p.γ1 + p.γ2))) (twoStepTheta p hstable η)
          = twoStepPhi p (twoStepTheta p hstable η) :=
            (twoStepPhi_eq_frumkinPhi p _).symm
        _ = twoStepDrive p η := twoStepPhi_twoStepTheta p hstable η
        _ = twoStepPhi p θ := hdrive_eq
        _ = frumkinPhi (-(p.Γ * (p.γ1 + p.γ2))) θ := twoStepPhi_eq_frumkinPhi p θ
    have hpos : 0 < deriv (fun t => deriv (fun s => Real.log (twoStepFlux p hstable s)) t) η := by
      rw [deriv2_log_twoStepFlux_eq_twoStepCurvature p hstable η]
      simpa [twoStepCurvature, p, hθeq] using hcurvθ
    exact ⟨p, hstable, η, rfl, rfl, rfl, rfl, rfl, hpos⟩

/-- Degenerate two-step case `α₁ = α₂`: the genuine second derivative of the
log steady-state flux vanishes identically. -/
theorem frumkin_twostep_no_positive_curvature_of_eq_deriv
    (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4)
    (hα : p.α1 = p.α2) (η : ℝ) :
    deriv (fun t => deriv (fun s => Real.log (twoStepFlux p hstable s)) t) η = 0 := by
  rw [deriv2_log_twoStepFlux_eq_twoStepCurvature p hstable η]
  exact twoStepCurvature_degenerate_struct p (twoStepTheta p hstable η) hα

theorem frumkin_twostep_no_positive_curvature_of_eq_deriv_not_pos
    (p : TwoStepFrumkinParams)
    (hstable : p.Γ * (p.γ1 + p.γ2) < 4)
    (hα : p.α1 = p.α2) (η : ℝ) :
    ¬ (0 < deriv (fun t => deriv (fun s => Real.log (twoStepFlux p hstable s)) t) η) := by
  rw [frumkin_twostep_no_positive_curvature_of_eq_deriv p hstable hα η]
  exact lt_irrefl 0


/-! ## B(iii): curvature upper bound and cubic inversion -/

/-- Simplified cubic envelope `c(m, y) = 4 m y^3 + 4 y - 3`. -/
def frumkinCubic (m y : ℝ) : ℝ := 4 * m * y ^ 3 + 4 * y - 3

theorem frumkinCubic_strictMono {m : ℝ} (hm : 0 < m) :
    StrictMono (frumkinCubic m) := by
  intro a b hab
  have hdiff : frumkinCubic m b - frumkinCubic m a
      = (b - a) * (4 * m * (a ^ 2 + a * b + b ^ 2) + 4) := by
    unfold frumkinCubic
    ring
  have hpos1 : 0 < b - a := sub_pos.mpr hab
  have hsq : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have hpos2 : 0 < 4 * m * (a ^ 2 + a * b + b ^ 2) + 4 := by
    nlinarith [mul_nonneg hm.le hsq]
  have : 0 < frumkinCubic m b - frumkinCubic m a := by
    rw [hdiff]
    exact mul_pos hpos1 hpos2
  linarith

theorem frumkinCubic_root_exists {m : ℝ} (hm : 0 < m) :
    ∃ y ∈ Set.Ioo (0 : ℝ) (3 / 4), frumkinCubic m y = 0 := by
  have hcont : Continuous fun y : ℝ => frumkinCubic m y := by
    unfold frumkinCubic
    fun_prop
  have h0 : frumkinCubic m 0 < 0 := by
    unfold frumkinCubic
    norm_num
  have h34 : 0 < frumkinCubic m (3 / 4) := by
    unfold frumkinCubic
    norm_num
    nlinarith [hm]
  have hmem : (0 : ℝ) ∈ Set.Ioo (frumkinCubic m 0) (frumkinCubic m (3 / 4)) := ⟨h0, h34⟩
  have hsub := intermediate_value_Ioo (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    hcont.continuousOn
  obtain ⟨y, hy, hfy⟩ := hsub hmem
  exact ⟨y, hy, hfy⟩

/-- Unique root in `(0, 3/4)` of the cubic envelope. -/
noncomputable def frumkinCubicRoot (m : ℝ) : ℝ :=
  if hm : 0 < m then (frumkinCubic_root_exists hm).choose else 0

theorem frumkinCubicRoot_spec {m : ℝ} (hm : 0 < m) :
    frumkinCubicRoot m ∈ Set.Ioo (0 : ℝ) (3 / 4)
      ∧ frumkinCubic m (frumkinCubicRoot m) = 0 := by
  unfold frumkinCubicRoot
  rw [dif_pos hm]
  exact (frumkinCubic_root_exists hm).choose_spec

/-- The lower bound `Γ_lo(m) = 4(1 - y_*(m))` on `|g|`. -/
noncomputable def frumkinGammaLo (m : ℝ) : ℝ :=
  4 * (1 - frumkinCubicRoot m)

theorem frumkinGammaLo_bounds {m : ℝ} (hm : 0 < m) :
    1 < frumkinGammaLo m ∧ frumkinGammaLo m < 4 := by
  have h := (frumkinCubicRoot_spec hm).1
  unfold frumkinGammaLo
  constructor <;> linarith [h.1, h.2]

theorem frumkinGammaLo_strictMono {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hle : m₁ < m₂) :
    frumkinGammaLo m₁ < frumkinGammaLo m₂ := by
  have hm₂ : 0 < m₂ := lt_trans hm₁ hle
  set y₁ := frumkinCubicRoot m₁
  set y₂ := frumkinCubicRoot m₂
  have h1 : frumkinCubic m₁ y₁ = 0 := (frumkinCubicRoot_spec hm₁).2
  have h2 : frumkinCubic m₂ y₂ = 0 := (frumkinCubicRoot_spec hm₂).2
  have hy₁pos : 0 < y₁ := (frumkinCubicRoot_spec hm₁).1.1
  have hy₂lt : y₂ < y₁ := by
    by_contra hnot
    have hle_y : y₁ ≤ y₂ := le_of_not_gt hnot
    have hf2_mono : frumkinCubic m₂ y₁ ≤ frumkinCubic m₂ y₂ :=
      (frumkinCubic_strictMono hm₂).monotone hle_y
    have hpos : 0 < frumkinCubic m₂ y₁ := by
      have hmul : m₁ * y₁ ^ 3 < m₂ * y₁ ^ 3 := by
        have : 0 < y₁ ^ 3 := pow_pos hy₁pos 3
        exact mul_lt_mul_of_pos_right hle this
      unfold frumkinCubic at h1 ⊢
      nlinarith
    rw [h2] at hf2_mono
    linarith
  unfold frumkinGammaLo
  linarith

theorem deriv_frumkinResponse_comp_eq_qe (p : FrumkinParams) {c : ℝ} (hc : 0 < c)
    (η : ℝ) :
    deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η
      = p.f * (frumkinTheta p c η) * (1 - frumkinTheta p c η)
          * (-(p.g * frumkinU (frumkinTheta p c η) p.γ + 1))
        / (1 + p.g * (frumkinTheta p c η) * (1 - frumkinTheta p c η)) ^ 3 :=
  deriv_frumkinResponse_comp p hc η

theorem frumkin_curvature_nonpos_of_gamma_le_one (p : FrumkinParams) {c : ℝ} (hc : 0 < c)
    (hneg : p.g < 0) (hΓle : -p.g ≤ 1) (η : ℝ) :
    deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η ≤ 0 := by
  rw [deriv_frumkinResponse_comp p hc η]
  unfold frumkinQEcurvature
  set θ := frumkinTheta p c η
  have hθ := frumkinTheta_mem p c η
  have hD := frumkinDenom_pos p hθ
  have hΓpos : 0 < -p.g := by linarith
  have hu := frumkinU_le_max θ p.γ hθ
  have hmax1 : max p.γ (1 - p.γ) ≤ 1 := by
    have := p.γ_mem
    exact max_le (by linarith) (by linarith)
  have hu1 : frumkinU θ p.γ ≤ 1 := hu.trans hmax1
  have hfac : 0 ≤ p.f * θ * (1 - θ) := by
    have := p.f_pos
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : 0 < 1 - θ := by linarith [hθ.2]
    positivity
  have hnum : -(p.g * frumkinU θ p.γ + 1) ≤ 0 := by
    have h1 : p.g * frumkinU θ p.γ = -((-p.g) * frumkinU θ p.γ) := by ring
    have h2 : (-p.g) * frumkinU θ p.γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hu1 hΓpos.le
      have h3 : (-p.g) * 1 = -p.g := by ring
      linarith
    nlinarith
  have hnonpos : p.f * θ * (1 - θ) * (-(p.g * frumkinU θ p.γ + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hfac hnum
  exact div_nonpos_of_nonpos_of_nonneg hnonpos (pow_nonneg hD.le 3)

theorem frumkin_curvature_upper_bound (p : FrumkinParams) {c : ℝ} (hc : 0 < c)
    (hneg : p.g < 0) (hΓ1 : 1 < -p.g) (h4 : -p.g < 4) (η : ℝ) :
    deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η
      ≤ p.f * ((-p.g - 1) / (4 * (1 - (-p.g) / 4) ^ 3)) := by
  rw [deriv_frumkinResponse_comp p hc η]
  unfold frumkinQEcurvature
  set θ := frumkinTheta p c η
  set Γ := -p.g
  have hθ := frumkinTheta_mem p c η
  have hD := frumkinDenom_pos p hθ
  have hΓpos : 0 < Γ := by dsimp [Γ]; linarith
  have hΓ4 : Γ < 4 := by dsimp [Γ]; linarith
  have hbasepos : 0 < 1 - Γ / 4 := by linarith
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : 0 < 1 - θ := by linarith [hθ.2]
  have hθprod : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * θ - 1)]
  have hθprod_nonneg : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0.le (by linarith [hθ.2])
  have hDbase : 1 - Γ / 4 ≤ 1 + p.g * θ * (1 - θ) := by
    have hpg : p.g = -Γ := by dsimp [Γ]; ring
    rw [hpg]
    have : -Γ * (θ * (1 - θ)) ≥ -Γ * (1 / 4) := by
      have := mul_le_mul_of_nonneg_left hθprod hΓpos.le
      linarith
    nlinarith
  have hDcube : (1 - Γ / 4) ^ 3 ≤ (1 + p.g * θ * (1 - θ)) ^ 3 := by
    exact pow_le_pow_left₀ hbasepos.le hDbase 3
  have hmax1 : max p.γ (1 - p.γ) ≤ 1 := by
    have := p.γ_mem
    exact max_le (by linarith) (by linarith)
  have hu1 : frumkinU θ p.γ ≤ 1 := (frumkinU_le_max θ p.γ hθ).trans hmax1
  have hΓu_le : Γ * frumkinU θ p.γ ≤ Γ := by
    have := mul_le_mul_of_nonneg_left hu1 hΓpos.le
    simpa using this
  have hnum_bound : θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1) ≤ (Γ - 1) / 4 := by
    have h1 : Γ * frumkinU θ p.γ - 1 ≤ Γ - 1 := by linarith
    have h2 : θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1)
        ≤ θ * (1 - θ) * (Γ - 1) := mul_le_mul_of_nonneg_left h1 hθprod_nonneg
    have hΓ1nn : 0 ≤ Γ - 1 := by linarith
    have h3 : θ * (1 - θ) * (Γ - 1) ≤ (1 / 4) * (Γ - 1) :=
      mul_le_mul_of_nonneg_right hθprod hΓ1nn
    nlinarith
  have hrew : p.f * θ * (1 - θ) * (-(p.g * frumkinU θ p.γ + 1))
      = p.f * (θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1)) := by
    dsimp [Γ]; ring
  rw [hrew]
  rw [show p.f * ((-p.g - 1) / (4 * (1 - (-p.g) / 4) ^ 3))
      = (p.f * (Γ - 1) / 4) / (1 - Γ / 4) ^ 3 by
    dsimp [Γ]; field_simp [hbasepos.ne']]
  set A := p.f * (θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1))
  have hA_le : A ≤ p.f * (Γ - 1) / 4 := by
    have := mul_le_mul_of_nonneg_left hnum_bound p.f_pos.le
    calc A = p.f * (θ * (1 - θ) * (Γ * frumkinU θ p.γ - 1)) := rfl
      _ ≤ p.f * ((Γ - 1) / 4) := this
      _ = p.f * (Γ - 1) / 4 := by ring
  have hbaseD : 0 < (1 - Γ / 4) ^ 3 := pow_pos hbasepos 3
  have hDcube_pos : 0 < (1 + p.g * θ * (1 - θ)) ^ 3 := pow_pos hD 3
  by_cases hAnonneg : 0 ≤ A
  · have hbase_nonneg : 0 ≤ p.f * (Γ - 1) / 4 := by
      have hΓ1nn : 0 ≤ Γ - 1 := by linarith
      have hpf : 0 ≤ p.f := p.f_pos.le
      nlinarith [mul_nonneg hpf hΓ1nn]
    rw [div_le_div_iff₀ hDcube_pos hbaseD]
    have h1 : A * (1 - Γ / 4) ^ 3 ≤ (p.f * (Γ - 1) / 4) * (1 - Γ / 4) ^ 3 :=
      mul_le_mul_of_nonneg_right hA_le (le_of_lt hbaseD)
    have h2 : (p.f * (Γ - 1) / 4) * (1 - Γ / 4) ^ 3
        ≤ (p.f * (Γ - 1) / 4) * (1 + p.g * θ * (1 - θ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hDcube hbase_nonneg
    linarith
  · have hAneg : A < 0 := lt_of_not_ge hAnonneg
    have hleft : A / (1 + p.g * θ * (1 - θ)) ^ 3 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hAneg.le hDcube_pos.le
    have hrhs_nonneg : 0 ≤ (p.f * (Γ - 1) / 4) / (1 - Γ / 4) ^ 3 := by
      have hΓ1nn : 0 ≤ Γ - 1 := by linarith
      have hbase_nonneg : 0 ≤ p.f * (Γ - 1) / 4 := by
        have hpf : 0 ≤ p.f := p.f_pos.le
        nlinarith [mul_nonneg hpf hΓ1nn]
      exact div_nonneg hbase_nonneg hbaseD.le
    linarith

theorem frumkin_interaction_lower_bound_of_curvature
    {p : FrumkinParams} {c η M : ℝ} (hc : 0 < c) (hneg : p.g < 0)
    (hMpos : 0 < M) (h4 : -p.g < 4)
    (hM : M ≤ deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η) :
    4 * (M / p.f) * (1 - (-p.g) / 4) ^ 3 + 4 * (1 - (-p.g) / 4) - 3 ≤ 0 := by
  have hΓ1 : 1 < -p.g := by
    by_contra hnot
    have hΓle : -p.g ≤ 1 := le_of_not_gt hnot
    have hcurv := frumkin_curvature_nonpos_of_gamma_le_one p hc hneg hΓle η
    linarith
  have hub := frumkin_curvature_upper_bound p hc hneg hΓ1 h4 η
  have hMle : M ≤ p.f * ((-p.g - 1) / (4 * (1 - (-p.g) / 4) ^ 3)) := hM.trans hub
  have hfpos := p.f_pos
  have hbasepos : 0 < 1 - (-p.g) / 4 := by linarith
  have hbasecube : 0 < (1 - (-p.g) / 4) ^ 3 := pow_pos hbasepos 3
  have h1 : M ≤ p.f * ((-p.g - 1) / (4 * (1 - (-p.g) / 4) ^ 3)) := hMle
  have hmul := mul_le_mul_of_nonneg_right h1 hbasecube.le
  have hrew : M * (1 - (-p.g) / 4) ^ 3
      ≤ p.f * ((-p.g - 1) / (4 * (1 - (-p.g) / 4) ^ 3))
          * (1 - (-p.g) / 4) ^ 3 := hmul
  have hright : p.f * ((-p.g - 1) / (4 * (1 - (-p.g) / 4) ^ 3))
      * (1 - (-p.g) / 4) ^ 3 = p.f * (-p.g - 1) / 4 := by
    field_simp [hbasecube.ne']
  rw [hright] at hrew
  have hrew' : 4 * M * (1 - (-p.g) / 4) ^ 3 ≤ p.f * (-p.g - 1) := by
    nlinarith [hrew]
  field_simp [hfpos.ne']
  nlinarith [hrew']

/-- Monotone cubic inversion: an observed positive curvature peak `M` yields the
sharp lower bound `|g| ≥ Γ_lo(M/f)` on the attractive interaction strength. -/
theorem frumkin_gamma_lower_bound_of_peak
    {p : FrumkinParams} {c η M : ℝ} (hc : 0 < c) (hneg : p.g < 0)
    (hMpos : 0 < M) (h4 : -p.g < 4)
    (hM : M ≤ deriv (fun t => frumkinResponse p (frumkinTheta p c t)) η) :
    frumkinGammaLo (M / p.f) ≤ -p.g := by
  have hpoly := frumkin_interaction_lower_bound_of_curvature hc hneg hMpos h4 hM
  set m : ℝ := M / p.f
  have hm : 0 < m := div_pos hMpos p.f_pos
  set yroot : ℝ := frumkinCubicRoot m
  set yp : ℝ := 1 - (-p.g) / 4
  have hroot_spec := frumkinCubicRoot_spec hm
  have hp_cubic : frumkinCubic m yp ≤ 0 := by
    unfold frumkinCubic
    simpa [m, yp] using hpoly
  have hyp_le : yp ≤ yroot := by
    by_contra hnot
    have hlt : yroot < yp := lt_of_not_ge hnot
    have hstep := frumkinCubic_strictMono hm hlt
    rw [hroot_spec.2] at hstep
    linarith
  have hyp_expr : 1 - (-p.g) / 4 ≤ frumkinCubicRoot m := by simpa [yp] using hyp_le
  unfold frumkinGammaLo
  linarith

end

end Conjectures.MechanismFalsification.FrumkinCurvature
