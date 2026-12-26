module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Interacting global torus bounds and finite-model witnesses

Absorption inequalities (quadratic and logarithmic), two-state Bregman and polarization
bounds, two-sided form equivalence, one-body cancellation, exchange domination, ionization
ratio equivalence, thermal Gibbs mean positivity, pure-shell rank obstruction, and
even-shell Slater–Condon purification.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix
open Filter Topology

namespace FormalChemResearch.CoulombHKVRep.Analysis.Interacting

/-- The quarter-coefficient Gram identity with equality case. -/
theorem quarter_coeff_gram_internal :
    (∀ a t : ℝ, a ^ 2 / 3 + t ^ 2 - (a + t) ^ 2 / 4 = (a - 3 * t) ^ 2 / 12 ∧
      (a + t) ^ 2 / 4 ≤ a ^ 2 / 3 + t ^ 2) ∧
    (∀ F H_c : ℝ, (F + 2 * H_c) ^ 2 / 4 ≤ F ^ 2 / 3 + 4 * H_c ^ 2) := by
  have gram (a t : ℝ) :
      a ^ 2 / 3 + t ^ 2 - (a + t) ^ 2 / 4 = (a - 3 * t) ^ 2 / 12 ∧
        (a + t) ^ 2 / 4 ≤ a ^ 2 / 3 + t ^ 2 := by
    have h : a ^ 2 / 3 + t ^ 2 - (a + t) ^ 2 / 4 = (a - 3 * t) ^ 2 / 12 := by ring
    exact ⟨h, by linarith only [h, sq_nonneg (a - 3 * t)]⟩
  refine ⟨gram, fun F H_c => ?_⟩
  convert (gram F (2 * H_c)).2 using 1
  ring

/-- Quadratic absorption estimate. -/
theorem quadratic_absorption_bound (Z B J : ℝ) (_hZ : 0 ≤ Z) (_hB : 0 ≤ B) (_hJ : 0 ≤ J)
    (h : Z ^ 2 / 4 ≤ B * Z + 8 * J) :
    Z ≤ 2 * B + Real.sqrt (4 * B ^ 2 + 32 * J) := by
  have hsq : (Z - 2 * B) ^ 2 ≤ 4 * B ^ 2 + 32 * J := by nlinarith only [h]
  linarith only [Real.le_sqrt_of_sq_le hsq]

/-- Logarithmic absorption bound. -/
theorem logarithmic_absorption_bound (C a : ℝ) (hC : 0 < C) (ha : 0 < a) :
    ∃ R_max : ℝ, 0 ≤ R_max ∧
      ∀ R : ℝ, 0 ≤ R → R ≤ C * (1 + Real.log (2 + R)) ^ a → R ≤ R_max := by
  let K : ℝ := 4 * C * (2 : ℝ) ^ a
  have hK : 0 < K := by dsimp [K]; positivity
  have hgrowth := (isLittleO_log_rpow_atTop (div_pos one_pos ha)).rpow ha
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx => Real.rpow_nonneg hx _)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hgrowth.bound (c := K⁻¹) (inv_pos.mpr hK))
  let R_max := max 2 (max (Real.exp 1) S)
  have htwo : 2 ≤ R_max := le_max_left _ _
  have hexp : Real.exp 1 ≤ R_max := (le_max_left _ _).trans (le_max_right _ _)
  have hthreshold : S ≤ R_max := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R_max, (by norm_num : (0 : ℝ) ≤ 2).trans htwo, ?_⟩
  intro R _ hR
  by_contra! hlarge
  have hR₂ := htwo.trans_lt hlarge
  have hx : 0 < 2 + R := by linarith only [hR₂]
  have hlog : 1 ≤ Real.log (2 + R) :=
    (Real.le_log_iff_exp_le hx).2 (by linarith only [hexp.trans_lt hlarge, hR₂])
  have hlog_nonneg := zero_le_one.trans hlog
  have hsmall := hS (2 + R) (by linarith only [hthreshold.trans_lt hlarge, hR₂])
  change ‖Real.log (2 + R) ^ a‖ ≤ K⁻¹ * ‖((2 + R) ^ (1 / a)) ^ a‖ at hsmall
  rw [← Real.rpow_mul hx.le, div_mul_cancel₀ _ ha.ne', Real.rpow_one,
    Real.norm_of_nonneg (Real.rpow_nonneg hlog_nonneg _),
    Real.norm_of_nonneg hx.le] at hsmall
  have hscaled : K * Real.log (2 + R) ^ a ≤ 2 + R := by
    simpa only [mul_inv_cancel_left₀ hK.ne'] using mul_le_mul_of_nonneg_left hsmall hK.le
  have hpow : (1 + Real.log (2 + R)) ^ a ≤ (2 * Real.log (2 + R)) ^ a :=
    Real.rpow_le_rpow (by positivity) (by linarith only [hlog]) ha.le
  rw [Real.mul_rpow (by norm_num) (by linarith only [hlog])] at hpow
  have hbound := mul_le_mul_of_nonneg_left hpow hC.le
  dsimp [K] at hscaled
  nlinarith only [hscaled, hbound, hR, hR₂]

/-- Common-shift Bregman bound for two states, with a scalar consequence. -/
theorem two_state_common_shift_bregman_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (∀ (x₁ x₂ z₁ z₂ : E) (e M₁ M₂ a₁ a₂ : ℝ),
      0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ a₁ → 0 ≤ a₂ →
      ‖x₁ - e • z₁‖ ^ 2 ≤ M₁ * a₁ → ‖x₂ - e • z₂‖ ^ 2 ≤ M₂ * a₂ →
      (⨅ c : ℝ, ‖x₁ - c • z₁‖ ^ 2 + ‖x₂ - c • z₂‖ ^ 2) ≤ max M₁ M₂ * (a₁ + a₂)) ∧
    (∀ N_w N_ρ M D : ℝ, 0 ≤ N_w → 0 ≤ N_ρ → 0 ≤ M →
      N_w ^ 2 ≤ M * D → D ≤ N_w * N_ρ → N_w ≤ M * N_ρ) := by
  constructor
  · intro x₁ x₂ z₁ z₂ e M₁ M₂ a₁ a₂ _ _ ha₁ ha₂ h₁ h₂
    have hlower : BddBelow (Set.range fun c : ℝ => ‖x₁ - c • z₁‖ ^ 2 + ‖x₂ - c • z₂‖ ^ 2) :=
      ⟨0, by rintro _ ⟨c, rfl⟩; positivity⟩
    calc
      (⨅ c : ℝ, ‖x₁ - c • z₁‖ ^ 2 + ‖x₂ - c • z₂‖ ^ 2) ≤
          ‖x₁ - e • z₁‖ ^ 2 + ‖x₂ - e • z₂‖ ^ 2 := ciInf_le hlower e
      _ ≤ M₁ * a₁ + M₂ * a₂ := add_le_add h₁ h₂
      _ ≤ max M₁ M₂ * (a₁ + a₂) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ha₁)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) ha₂)
  · intro N_w N_ρ M D hw hρ hM hlow hupp
    rcases hw.eq_or_lt with hzero | hpos
    · simpa only [← hzero] using mul_nonneg hM hρ
    · apply le_of_mul_le_mul_left _ hpos
      simpa only [pow_two, mul_left_comm M] using hlow.trans (mul_le_mul_of_nonneg_left hupp hM)

/-- Two-state polarization dual bound. -/
theorem two_state_polarization_dual_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (ψ₁ ψ₂ : H) (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1) (c : ℝ) :
    ⟪T ψ₁, ψ₁⟫_ℝ - ⟪T ψ₂, ψ₂⟫_ℝ =
      ⟪(T ψ₁ - c • ψ₁) + (T ψ₂ - c • ψ₂), ψ₁ - ψ₂⟫_ℝ ∧
    |⟪T ψ₁, ψ₁⟫_ℝ - ⟪T ψ₂, ψ₂⟫_ℝ| ≤
      Real.sqrt 2 * Real.sqrt (‖T ψ₁ - c • ψ₁‖ ^ 2 + ‖T ψ₂ - c • ψ₂‖ ^ 2) * ‖ψ₁ - ψ₂‖ := by
  have hcross : ⟪T ψ₂, ψ₁⟫_ℝ = ⟪T ψ₁, ψ₂⟫_ℝ :=
    (hT ψ₂ ψ₁).trans (real_inner_comm (T ψ₁) ψ₂)
  have hid : ⟪T ψ₁, ψ₁⟫_ℝ - ⟪T ψ₂, ψ₂⟫_ℝ =
      ⟪(T ψ₁ - c • ψ₁) + (T ψ₂ - c • ψ₂), ψ₁ - ψ₂⟫_ℝ := by
    simp only [inner_sub_right, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hψ₁, hψ₂, hcross, real_inner_comm ψ₁ ψ₂]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  let u := T ψ₁ - c • ψ₁
  let v := T ψ₂ - c • ψ₂
  have hsum : ‖u‖ + ‖v‖ ≤ Real.sqrt 2 * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [sq_nonneg (‖u‖ - ‖v‖)]
  have hcs := norm_inner_le_norm (𝕜 := ℝ) (u + v) (ψ₁ - ψ₂)
  rw [Real.norm_eq_abs] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right ((norm_add_le u v).trans hsum) (norm_nonneg _))

/-- Two-sided equivalence of the linear-response form on a trial space. -/
theorem linear_response_two_sided_form_equiv
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (m M : ℝ) (hm : 0 < m) (hM : 0 < M) (L : V →L[ℝ] ℝ) (a : V → ℝ)
    (hform : ∀ Φ : V, m * ‖Φ‖ ^ 2 ≤ a Φ ∧ a Φ ≤ M * ‖Φ‖ ^ 2) :
    (∀ Φ : V, Φ ≠ 0 → 2 * (L Φ) ^ 2 / a Φ ≤ (2 / m) * ‖L‖ ^ 2) ∧
    (L ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ Φ : V, Φ ≠ 0 ∧
      (2 / M) * ‖L‖ ^ 2 - ε ≤ 2 * (L Φ) ^ 2 / a Φ) := by
  have hpos (Φ : V) (hΦ : Φ ≠ 0) : 0 < a Φ :=
    (mul_pos hm (pow_pos (norm_pos_iff.mpr hΦ) 2)).trans_le (hform Φ).1
  constructor
  · intro Φ hΦ
    have hnorm := (sq_le_sq₀ (norm_nonneg (L Φ)) (mul_nonneg (norm_nonneg L) (norm_nonneg Φ))).2
      (L.le_opNorm Φ)
    rw [Real.norm_eq_abs, sq_abs, mul_pow] at hnorm
    apply (div_le_iff₀ (hpos Φ hΦ)).2
    have hmul := mul_le_mul_of_nonneg_left (hform Φ).1 (show 0 ≤ (2 / m) * ‖L‖ ^ 2 by positivity)
    have hcancel : (2 / m) * ‖L‖ ^ 2 * (m * ‖Φ‖ ^ 2) = 2 * (‖L‖ ^ 2 * ‖Φ‖ ^ 2) := by
      field_simp [hm.ne']
    rw [hcancel] at hmul
    exact (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans hmul
  · intro hL ε hε
    let r := Real.sqrt (max (‖L‖ ^ 2 - ε * M / 2) 0)
    have hr_sq : r ^ 2 = max (‖L‖ ^ 2 - ε * M / 2) 0 := Real.sq_sqrt (le_max_right _ _)
    have hr : r < ‖L‖ := by
      change Real.sqrt _ < ‖L‖
      rw [Real.sqrt_lt (le_max_right _ _) (norm_nonneg L)]
      exact max_lt (sub_lt_self _ (by positivity)) (pow_pos (norm_pos_iff.mpr hL) 2)
    obtain ⟨Φ, hΦnorm, hnear⟩ := L.exists_lt_apply_of_lt_opNorm hr
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hΦ : Φ ≠ 0 := by
      rintro rfl
      simp only [map_zero, norm_zero] at hnear
      exact (not_lt_of_ge hr_nonneg) hnear
    have hnear_sq := (sq_lt_sq₀ hr_nonneg (norm_nonneg (L Φ))).2 hnear
    rw [hr_sq, Real.norm_eq_abs, sq_abs] at hnear_sq
    have hΦsq : ‖Φ‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg Φ) zero_le_one).2 hΦnorm.le
    have haM : a Φ ≤ M := (hform Φ).2.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hΦsq hM.le)
    refine ⟨Φ, hΦ, ?_⟩
    calc
      (2 / M) * ‖L‖ ^ 2 - ε ≤ 2 * (L Φ) ^ 2 / M := by
        rw [div_mul_eq_mul_div, div_sub' hM.ne']
        apply div_le_div_of_nonneg_right _ hM.le
        linarith only [(le_max_left (‖L‖ ^ 2 - ε * M / 2) 0).trans hnear_sq.le]
      _ ≤ 2 * (L Φ) ^ 2 / a Φ := div_le_div_of_nonneg_left (by positivity) (hpos Φ hΦ) haM

/-- Finite-type one-body cancellation identity. -/
theorem one_body_cancellation_fintype {α β : Type*} [Fintype α] [Fintype β]
    (w h a : α → ℝ) (d b : β → ℝ) (p k : α × β → ℝ) (s : ℝ → ℝ)
    (ha : ∑ x, a x = 1) (hpk : ∀ x y, p (x, y) * k (x, y) = a x * b y) :
    let q := fun t : ℝ => t * s t
    let ω := fun x : α => ∑ y, b y * q (p (x, y))
    let B_h := fun y : β => ∑ z, h z * q (p (z, y))
    ∑ x, ∑ y, (w x + d y) * p (x, y) * (h x * b y * s (p (x, y)) - k (x, y) * B_h y) =
      ∑ x, h x * ω x * (w x - ∑ z, a z * w z) := by
  intro q ω B_h
  let mean : ℝ := ∑ z, a z * w z
  have hmean (y : β) : ∑ x, (w x + d y) * a x = mean + d y := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ha, mul_one]
    congr 1
    unfold mean
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hcolumn (y : β) :
      ∑ x, (w x + d y) * p (x, y) * (h x * b y * s (p (x, y)) - k (x, y) * B_h y) =
        ∑ x, b y * ((w x - mean) * (h x * q (p (x, y)))) := by
    let F (x : α) := h x * q (p (x, y))
    calc
      _ = b y * (∑ x, (((w x - mean) * F x + (mean + d y) * F x) -
            ((w x + d y) * a x) * B_h y)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_sub]
        rw [show (w x + d y) * p (x, y) * (k (x, y) * B_h y) =
          (w x + d y) * (p (x, y) * k (x, y)) * B_h y by ring, hpk]
        dsimp [F, q]
        ring
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hmean]
        change _ + (mean + d y) * B_h y - (mean + d y) * B_h y = _
        ring
  change _ = ∑ x, h x * ω x * (w x - mean)
  rw [Finset.sum_comm]
  simp_rw [hcolumn]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ y, (h x * (w x - mean)) * (b y * q (p (x, y))) :=
      Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [← Finset.mul_sum]
      change h x * (w x - mean) * ω x = _
      ring

/-- Exchange contribution bounded by the direct term. -/
theorem exchange_sum_le_direct_sum {ι : Type*} [Fintype ι] (W : ι × ι → ℝ)
    (hsymm : ∀ x y, W (x, y) = W (y, x)) (hW : ∀ x y, 0 ≤ W (x, y)) (u v : ι → ℝ) :
    |∑ x, ∑ y, W (x, y) * u x * v x * u y * v y| ≤
      ∑ x, ∑ y, W (x, y) * (u x) ^ 2 * (v y) ^ 2 := by
  let direct := fun x y : ι => W (x, y) * (u x) ^ 2 * (v y) ^ 2
  have hpoint (x y : ι) :
      |W (x, y) * u x * v x * u y * v y| ≤ (direct x y + direct y x) / 2 := by
    have h := sq_nonneg (|u x * v y| - |u y * v x|)
    have habs : |u x * v y| * |u y * v x| ≤ ((u x * v y) ^ 2 + (u y * v x) ^ 2) / 2 := by
      nlinarith only [h, sq_abs (u x * v y), sq_abs (u y * v x)]
    rw [show W (x, y) * u x * v x * u y * v y = W (x, y) * ((u x * v y) * (u y * v x)) by ring,
      abs_mul, abs_mul (u x * v y), abs_of_nonneg (hW x y)]
    calc
      _ ≤ W (x, y) * (((u x * v y) ^ 2 + (u y * v x) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left habs (hW x y)
      _ = _ := by
        dsimp [direct]
        rw [← hsymm x y]
        ring
  have hswap : ∑ x, ∑ y, direct y x = ∑ x, ∑ y, direct x y := Finset.sum_comm
  calc
    _ ≤ ∑ x, |∑ y, W (x, y) * u x * v x * u y * v y| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ x, ∑ y, (direct x y + direct y x) / 2 := Finset.sum_le_sum fun x _ =>
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun y _ => hpoint x y)
    _ = ∑ x, ∑ y, direct x y := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, hswap]
      ring

/-- Ionization-ratio equivalence for the two-particle exponent margin. -/
theorem ionization_ratio_equivalence (I₁ I₂ : ℝ) (h₁ : 0 < I₁) (h₂ : 0 < I₂) :
    let α₁ := Real.sqrt (2 * I₁)
    let α₂ := Real.sqrt (2 * I₂)
    Real.sqrt (α₁ ^ 2 + α₂ ^ 2) < min (3 / 2 * α₁) (2 * α₂) ↔
      1 / 3 < I₂ / I₁ ∧ I₂ / I₁ < 5 / 4 := by
  intro α₁ α₂
  have hα₁ : 0 ≤ α₁ := Real.sqrt_nonneg _
  have hα₂ : 0 ≤ α₂ := Real.sqrt_nonneg _
  have hsq₁ : α₁ ^ 2 = 2 * I₁ := Real.sq_sqrt (by positivity)
  have hsq₂ : α₂ ^ 2 = 2 * I₂ := Real.sq_sqrt (by positivity)
  rw [lt_min_iff, Real.sqrt_lt (by positivity) (by positivity),
    Real.sqrt_lt (by positivity) (by positivity), mul_pow, mul_pow, hsq₁, hsq₂,
    lt_div_iff₀ h₁, div_lt_iff₀ h₁]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith only [hl, hr]

/-- Exponential-moment Cauchy–Schwarz inequality. -/
theorem exponential_moment_ratio_cauchy_schwarz {ι : Type*} [Fintype ι]
    (f g e : ι → ℝ) (_hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 < g i) (_he : ∀ i, 0 ≤ e i) :
    (∑ i, e i * f i) ^ 2 ≤ (∑ i, (f i) ^ 2 / g i) * (∑ i, (e i) ^ 2 * g i) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => div_nonneg (sq_nonneg _) (hg i).le
  · exact fun i _ => mul_nonneg (sq_nonneg _) (hg i).le
  · intro i _
    apply le_of_eq
    field_simp [(hg i).ne']

/-- Exchangeable four-variable ratio tends to zero. -/
theorem exchangeable_four_var_coercivity_tendsto_zero :
    let p := fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))
    let q := fun n : ℕ => 3 * (4 : ℝ) ^ (-(n : ℤ))
    Tendsto (fun n => q n / (p n + q n)) atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < q n / (p n + q n) := by
  intro p q
  have hp (n : ℕ) : 0 < p n := by dsimp [p]; positivity
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hpos (n : ℕ) : 0 < q n / (p n + q n) := div_pos (hq n) (add_pos (hp n) (hq n))
  have hpq (n : ℕ) : q n / p n = 3 * (1 / 2 : ℝ) ^ n := by
    dsimp [p, q]
    rw [mul_div_assoc, ← div_zpow, show (4 : ℝ) / 2 = 2 by norm_num,
      zpow_neg, zpow_natCast, ← inv_pow, one_div]
  refine ⟨squeeze_zero (g := fun n => 3 * (1 / 2 : ℝ) ^ n)
    (fun n => (hpos n).le) (fun n => ?_) ?_, hpos⟩
  · rw [← hpq]
    exact div_le_div_of_nonneg_left (hq n).le (hp n) (le_add_of_nonneg_right (hq n).le)
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul 3

/-- Positivity of the logarithmic mean. -/
theorem thermal_gibbs_log_mean_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < (x - y) / (Real.log x - Real.log y) := by
  rcases hne.lt_or_gt with hxy | hyx
  · exact div_pos_of_neg_of_neg (sub_neg.mpr hxy) (sub_neg.mpr (Real.log_lt_log hx hxy))
  · exact div_pos (sub_pos.mpr hyx) (sub_pos.mpr (Real.log_lt_log hy hyx))

/-- A real pure shell of rank at most four cannot be isotropic in dimension six. -/
theorem real_pure_shell_rank_lt_six (u₁ v₁ u₂ v₂ : Fin 6 → ℝ) (c : ℝ) (hc : c ≠ 0) :
    Matrix.vecMulVec u₁ u₁ + Matrix.vecMulVec v₁ v₁ +
      Matrix.vecMulVec u₂ u₂ + Matrix.vecMulVec v₂ v₂ ≠ c • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  let W : Matrix (Fin 4) (Fin 6) ℝ := ![u₁, v₁, u₂, v₂]
  have hdim : Module.finrank ℝ (Fin 4 → ℝ) < Module.finrank ℝ (Fin 6 → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    decide
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := W.mulVecLin) hdim
  obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hrow (i : Fin 4) : W i ⬝ᵥ z = 0 :=
    congrFun (LinearMap.mem_ker.mp hz) i
  have hu₁ : u₁ ⬝ᵥ z = 0 := hrow 0
  have hv₁ : v₁ ⬝ᵥ z = 0 := hrow 1
  have hu₂ : u₂ ⬝ᵥ z = 0 := hrow 2
  have hv₂ : v₂ ⬝ᵥ z = 0 := hrow 3
  intro heq
  have hzero := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M *ᵥ z) heq
  simp only [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hu₁, hv₁, hu₂, hv₂, MulOpposite.op_zero, zero_smul, add_zero] at hzero
  exact hzne ((smul_eq_zero.mp hzero.symm).resolve_left hc)

/-- Even-shell Slater–Condon purification. -/
theorem even_shell_slater_condon_purification
    {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ[ℝ] H) (_hA : ∀ u v : H, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (ψ : ι → H) (hoff : ∀ i j, i ≠ j → ⟪ψ i, A (ψ j)⟫_ℝ = 0)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    let Ψ := ∑ i, Real.sqrt (p i) • ψ i
    ⟪Ψ, A Ψ⟫_ℝ = ∑ i, p i * ⟪ψ i, A (ψ i)⟫_ℝ := by
  classical
  dsimp only
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
  · intro j _ hji
    simp only [hoff j i hji, mul_zero]

end FormalChemResearch.CoulombHKVRep.Analysis.Interacting
