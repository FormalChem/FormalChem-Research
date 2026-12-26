module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Open `ℝ³` global `v`-representability and Carleman barriers

Zhislin asymptotic binding dominance, proximal-dual monotonicity and subgradient bounds, the
LPS regularized kinetic identity, algebraic tail curvature, Gaussian Bohm unboundedness,
radial cusp sign and integrability, the sub-quadratic Carleman exponent, configuration-moment
transfer, the Froese–Herbst dilation floor, the Levy–Lieb strict gap, and open-`ℝ³` core
cutoff dominance.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace
open Filter

namespace FormalChemResearch.CoulombHKVRep.Analysis.OpenSpace

/-- Zhislin asymptotic binding dominance. -/
theorem zhislin_asymptotic_binding_dominance
    (α η c₀ lam : ℝ) (k : ℕ) (C₁ C₂ : ℝ)
    (_hα : 0 < α) (hα : α < 1) (hη : 0 < η) (hc : 0 < c₀)
    (_hlam : 0 ≤ lam) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      -(η * c₀) * R ^ (-α) + lam * (k : ℝ) * R⁻¹ + C₁ * R ^ (-2 : ℝ) +
        C₂ * R ^ (-(3 : ℝ) / 2) < 0 := by
  have hlarge := (tendsto_rpow_atTop (sub_pos.mpr hα)).eventually
    (eventually_gt_atTop ((lam * k + C₁ + C₂) / (η * c₀)))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hlarge
  refine ⟨max 1 R₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro R hR
  obtain ⟨h1, h0⟩ := max_le_iff.mp hR
  have hpos := zero_lt_one.trans_le h1
  have hmain : lam * k + C₁ + C₂ < R ^ (1 - α) * (η * c₀) :=
    (div_lt_iff₀ (mul_pos hη hc)).mp (hR₀ R h0)
  rw [show 1 - α = -α + 1 by ring, Real.rpow_add hpos, Real.rpow_one] at hmain
  have hdom := mul_lt_mul_of_pos_right hmain (inv_pos.mpr hpos)
  rw [mul_right_comm _ (η * c₀), mul_assoc (R ^ (-α)), mul_inv_cancel₀ hpos.ne',
    mul_one] at hdom
  have hdecay (s : ℝ) (hs : s ≤ -1) : R ^ s ≤ R⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 hs
  linarith only [hdom, mul_le_mul_of_nonneg_left (hdecay (-2) (by norm_num)) h₁,
    mul_le_mul_of_nonneg_left (hdecay (-3 / 2) (by norm_num)) h₂]

/-- Proximal dual norm monotonicity. The subgradients are `-u₁` and `-u₂`, so the potential
pairing is nonpositive. -/
theorem proximal_dual_norm_monotonicity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε δ : ℝ) (ρ u₁ u₂ d₁ d₂ : E) (hε : 0 < ε) (hεδ : ε < δ)
    (hd₁ : d₁ = ρ + ε • u₁) (hd₂ : d₂ = ρ + δ • u₂)
    (hmono : inner ℝ (u₁ - u₂) (d₁ - d₂) ≤ 0) :
    ε * ‖u₁‖ ^ 2 + δ * ‖u₂‖ ^ 2 ≤ (ε + δ) * inner ℝ u₁ u₂ ∧ ‖u₂‖ ≤ ‖u₁‖ := by
  rw [hd₁, hd₂, add_sub_add_left_eq_sub, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm u₁ u₂] at hmono
  have hbound : ε * ‖u₁‖ ^ 2 + δ * ‖u₂‖ ^ 2 ≤ (ε + δ) * inner ℝ u₁ u₂ := by
    linarith only [hmono]
  refine ⟨hbound, ?_⟩
  have hδ := hε.trans hεδ
  have hcs := hbound.trans
    (mul_le_mul_of_nonneg_left (real_inner_le_norm u₁ u₂) (add_pos hε hδ).le)
  by_contra! hlt
  have hscale : ε * ‖u₁‖ < δ * ‖u₂‖ :=
    (mul_le_mul_of_nonneg_right hεδ.le (norm_nonneg u₁)).trans_lt
      (mul_lt_mul_of_pos_left hlt hδ)
  linarith only [hcs, mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hscale)]

/-- Proximal subgradient bound. -/
theorem proximal_subgradient_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (ρ u d v₀ : E) (hε : 0 < ε) (hd : d = ρ + ε • u)
    (hmono : 0 ≤ inner ℝ (v₀ - u) (d - ρ)) :
    ‖u‖ ^ 2 ≤ inner ℝ v₀ u ∧ ‖u‖ ≤ ‖v₀‖ ∧ ‖d - ρ‖ ≤ ε * ‖v₀‖ := by
  have hdiff : d - ρ = ε • u := by rw [hd, add_sub_cancel_left]
  rw [hdiff, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq] at hmono
  have hsq := sub_nonneg.mp (nonneg_of_mul_nonneg_right hmono hε)
  have hnorm : ‖u‖ ≤ ‖v₀‖ := by
    by_contra! hlt
    have hu := (norm_nonneg v₀).trans_lt hlt
    linarith only [hsq.trans (real_inner_le_norm v₀ u), mul_lt_mul_of_pos_right hlt hu]
  refine ⟨hsq, hnorm, ?_⟩
  rw [hdiff, norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_le_mul_of_nonneg_left hnorm hε.le

/-- LPS regularized kinetic identity and nonnegativity. -/
theorem lps_regularized_kinetic_nonneg
    (f g T ε : ℝ) (_hf : 0 ≤ f) (hg : g ^ 2 ≤ T) (hε : 0 < ε) :
    T - (f ^ 2 / (f ^ 2 + ε)) * g ^ 2 =
        (T - g ^ 2) + (ε / (f ^ 2 + ε)) * g ^ 2 ∧
      0 ≤ T - (f ^ 2 / (f ^ 2 + ε)) * g ^ 2 ∧
      f ^ 4 / (f ^ 2 + ε) ^ 3 ≤ 1 / ε := by
  have hden : 0 < f ^ 2 + ε := by positivity
  have hid : T - (f ^ 2 / (f ^ 2 + ε)) * g ^ 2 =
      (T - g ^ 2) + (ε / (f ^ 2 + ε)) * g ^ 2 := by
    field_simp
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    exact add_nonneg (sub_nonneg.mpr hg) (by positivity)
  · rw [div_le_div_iff₀ (pow_pos hden 3) hε, one_mul, pow_succ (f ^ 2 + ε) 2,
      show f ^ 4 = (f ^ 2) ^ 2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg f) (le_add_of_nonneg_right hε.le) 2)
      (le_add_of_nonneg_left (sq_nonneg f)) hε.le (sq_nonneg _)

/-- Algebraic tail curvature limit. -/
theorem lps_algebraic_tail_curvature_limit
    (s I₁ : ℝ) (hs : 3 / 2 < s) (hI : 0 < I₁) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      I₁ / 2 ≤ I₁ - (s * (s - 1) * r ^ 2 - 3 * s) / (2 * (1 + r ^ 2) ^ 2) := by
  refine ⟨max 1 (s * (s - 1) / I₁), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro r hr
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  have hscale : s * (s - 1) ≤ r ^ 2 * I₁ :=
    (div_le_iff₀ hI).mp (hr₂.trans (by nlinarith only [hr₁]))
  have hnum := mul_le_mul_of_nonneg_right hscale (sq_nonneg r)
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith only [hnum, hs, hI, mul_nonneg hI.le (sq_nonneg r)]

/-- Gaussian Bohm curvature is unbounded. -/
theorem lps_gaussian_bohm_unbounded
    (a M : ℝ) (ha : 0 < a) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, R₀ ≤ r → M ≤ (a ^ 2 * r ^ 2 - 3 * a) / 2 := by
  refine ⟨max 1 ((2 * M + 3 * a) / a ^ 2), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro r hr
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  have hrpow : r ≤ r ^ 2 := by nlinarith only [hr₁]
  linarith only [(div_le_iff₀ (pow_pos ha 2)).mp (hr₂.trans hrpow)]

/-- Radial cusp sign and integrability for `-1/2 < θ < 0`. -/
theorem lps_radial_cusp_sign_and_integrability
    (θ : ℝ) (hlo : -1 / 2 < θ) (hhi : θ < 0) :
    -1 < 2 * θ ∧ θ * (θ + 1) < 0 ∧ 0 < -(θ * (θ + 1)) / 2 := by
  have hneg := mul_neg_of_neg_of_pos hhi (show 0 < θ + 1 by linarith)
  exact ⟨by linarith, hneg, div_pos (neg_pos.mpr hneg) (by norm_num)⟩

/-- The sub-quadratic Carleman exponent `b_p = (8p - 12)/(7p - 12)`. -/
noncomputable def carlemanExponent (p : ℝ) : ℝ := (8 * p - 12) / (7 * p - 12)

/-- The Carleman exponent lies in `[4/3, 2)` for `p ∈ (2, 3]` with absorption margins. -/
theorem carleman_subquadratic_exponent_strict_lt_two :
    carlemanExponent 3 = 4 / 3 ∧ carlemanExponent 2 = 2 ∧
      ∀ p : ℝ, 2 < p ∧ p ≤ 3 →
        4 / 3 ≤ carlemanExponent p ∧ carlemanExponent p < 2 ∧ 3 / p - 7 / 4 < 0 ∧
        ∀ b : ℝ, carlemanExponent p ≤ b ∧ b ≤ 2 →
          (2 - b) / 4 + (b - 1) * (3 / p - 3 / 2) ≤ 0 ∧ 0 ≤ 3 * b - 4 := by
  refine ⟨by norm_num [carlemanExponent], by norm_num [carlemanExponent], ?_⟩
  rintro p ⟨hp, hp₃⟩
  have hp₀ : 0 < p := by linarith
  have hden : 0 < 7 * p - 12 := by linarith
  have hlo : 4 / 3 ≤ carlemanExponent p := by
    unfold carlemanExponent
    rw [le_div_iff₀ hden]
    linarith
  refine ⟨hlo, ?_, ?_, ?_⟩
  · unfold carlemanExponent
    rw [div_lt_iff₀ hden]
    linarith
  · rw [sub_neg, div_lt_iff₀ hp₀]
    linarith
  · rintro b ⟨hb, _⟩
    refine ⟨?_, by linarith only [hlo.trans hb]⟩
    have hscale := (div_le_iff₀ hden).mp hb
    field_simp
    linarith only [hscale]

/-- Configuration-moment transfer from the radial maximum. -/
theorem carleman_config_moment_transfer
    (N : ℕ) (hN : 1 ≤ N) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let R := Real.sqrt (∑ i : Fin N, (x i) ^ 2)
    Real.exp (a * R ^ b) ≤ ∑ i : Fin N, Real.exp (a * (N : ℝ) ^ (b / 2) * (x i) ^ b) := by
  intro R
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image Finset.univ x hne
  have hsum : (∑ i, (x i) ^ 2) ≤ (N : ℝ) * (x j) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin N, (x j) ^ 2 :=
        Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (hx i) (hjmax i hi) 2
      _ = _ := by simp
  have hR : R ≤ Real.sqrt N * x j := by
    simpa only [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (hx j)] using
      Real.sqrt_le_sqrt hsum
  have hpow := Real.rpow_le_rpow (Real.sqrt_nonneg _) hR hb.le
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (hx j), Real.sqrt_eq_rpow (N : ℝ),
    ← Real.rpow_mul (Nat.cast_nonneg N), show 1 / (2 : ℝ) * b = b / 2 by ring] at hpow
  refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
    Real.exp (a * (N : ℝ) ^ (b / 2) * (x i) ^ b)) (fun _ _ => (Real.exp_pos _).le) hj)
  rw [Real.exp_le_exp, mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow ha.le

/-- Froese–Herbst dilation quadratic floor. -/
theorem froese_herbst_dilation_quadratic_floor (z w : ℂ) :
    -(‖w‖ ^ 2 / 16) ≤ ‖z‖ ^ 2 - (1 / 2) * (star w * z).re := by
  have h := Complex.re_le_norm (star w * z)
  rw [norm_mul, norm_star] at h
  linarith only [h, sq_nonneg (4 * ‖z‖ - ‖w‖)]

/-- Levy–Lieb strict gap from the spectral gap. -/
theorem levy_lieb_strict_gap_from_spectral_gap
    (g N δ₀ distρ q E_excess : ℝ) (hg : 0 < g) (hN : 0 < N) (hq : 0 ≤ q)
    (hgap : g * q ^ 2 ≤ E_excess) (hdist : δ₀ ≤ distρ + 2 * N * q) :
    (g / (4 * N ^ 2)) * (max 0 (δ₀ - distρ)) ^ 2 ≤ E_excess ∧
      (distρ = 0 → 0 ≤ δ₀ → (g * δ₀ ^ 2) / (4 * N ^ 2) ≤ E_excess) := by
  have hmax : max 0 (δ₀ - distρ) ≤ 2 * N * q :=
    max_le (by positivity) (by linarith only [hdist])
  have hbound : (g / (4 * N ^ 2)) * (max 0 (δ₀ - distρ)) ^ 2 ≤ E_excess := by
    calc
      _ ≤ (g / (4 * N ^ 2)) * (2 * N * q) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hmax 2) (by positivity)
      _ = g * q ^ 2 := by
        rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
        ring
      _ ≤ _ := hgap
  refine ⟨hbound, ?_⟩
  intro hzero hδ
  rwa [hzero, sub_zero, max_eq_right hδ, div_mul_eq_mul_div] at hbound

/-- Open-`ℝ³` core cutoff quadratic dominance. -/
theorem open_r3_core_cutoff_quadratic_dominance :
    Real.sqrt 2 < 2 ∧ ∀ κ ε : ℝ, 0 < κ → 0 < ε →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        (Real.exp (-2 * κ * L) / L ^ 2) / (Real.exp (-(Real.sqrt 2) * κ * L) / L) < ε := by
  have hsqrt : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨hsqrt, ?_⟩
  intro κ ε hκ hε
  refine ⟨1 / ε, by positivity, ?_⟩
  intro L hL
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hdecay := Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (neg_lt_neg hsqrt) hκ) hpos)
  calc
    _ < (Real.exp (-(Real.sqrt 2) * κ * L) / L ^ 2) /
        (Real.exp (-(Real.sqrt 2) * κ * L) / L) :=
      div_lt_div_of_pos_right (div_lt_div_of_pos_right hdecay (pow_pos hpos 2)) (by positivity)
    _ = 1 / L := by field_simp
    _ ≤ ε := (div_le_iff₀ hpos).mpr (by linarith only [(div_le_iff₀ hε).mp hL])

end FormalChemResearch.CoulombHKVRep.Analysis.OpenSpace
