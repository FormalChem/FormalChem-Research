module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bregman, Carleman, optimal-transport, and Moreau–Yosida bounds

The Bregman identity and operator-square inequality (Theorem 6A), the Carleman sublevel
optimization and Hölder composition (Theorem 6B), the `N`-particle Pythagorean variance
identity and lower bound, and the Moreau–Yosida contraction and linear-rate estimates
(Theorem 6C).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace FormalChemResearch.CoulombHKVRep.Analysis.Bregman

/-- Two-state Bregman identity with the Rayleigh–Ritz gap. -/
theorem bregman_eq_rayleigh_ritz_gap
    (E1 E2 E1_of_2 E2_of_1 int_v1_r1 int_v1_r2 int_v2_r1 int_v2_r2 : ℝ)
    (h12 : E1_of_2 = E2 + (int_v1_r2 - int_v2_r2))
    (h21 : E2_of_1 = E1 + (int_v2_r1 - int_v1_r1))
    (hrr1 : E1 ≤ E1_of_2) (hrr2 : E2 ≤ E2_of_1) :
    -((int_v1_r1 - int_v2_r1) - (int_v1_r2 - int_v2_r2)) =
        (E1_of_2 - E1) + (E2_of_1 - E2) ∧
      0 ≤ -((int_v1_r1 - int_v2_r1) - (int_v1_r2 - int_v2_r2)) := by
  have hgap : -((int_v1_r1 - int_v2_r1) - (int_v1_r2 - int_v2_r2)) =
      (E1_of_2 - E1) + (E2_of_1 - E2) := by
    rw [h12, h21]
    ring
  exact ⟨hgap, hgap ▸ add_nonneg (sub_nonneg.mpr hrr1) (sub_nonneg.mpr hrr2)⟩

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cauchy–Schwarz for the positive semidefinite form induced by a symmetric positive operator. -/
theorem operator_square_bregman_bound
    (P : H →L[ℝ] H) (hsymm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, P x⟫_ℝ) (x y : H) :
    ⟪x, P y⟫_ℝ ^ 2 ≤ ⟪x, P x⟫_ℝ * ⟪y, P y⟫_ℝ := by
  have hcross : ⟪y, P x⟫_ℝ = ⟪x, P y⟫_ℝ :=
    (real_inner_comm (P x) y).trans (hsymm x y)
  have hquadratic : discrim ⟪x, P x⟫_ℝ (2 * ⟪x, P y⟫_ℝ) ⟪y, P y⟫_ℝ ≤ 0 := by
    refine discrim_le_zero fun t ↦ ?_
    have h := hpos (t • x + y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hcross] at h
    nlinarith only [h]
  unfold discrim at hquadratic
  nlinarith only [hquadratic]

/-- The `H^{-1}` operator-square bound with an explicit `H^1` energy cap. -/
theorem operator_square_hminus1_bound
    (P : H →L[ℝ] H) (hsymm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, P x⟫_ℝ) (x y : H)
    (M norm_h1_sq D_HK : ℝ) (hM : 0 ≤ M) (hnorm : 0 ≤ norm_h1_sq) (_hD : 0 ≤ D_HK)
    (hx : ⟪x, P x⟫_ℝ ≤ M * norm_h1_sq) (hy : ⟪y, P y⟫_ℝ ≤ D_HK) :
    ⟪x, P y⟫_ℝ ^ 2 ≤ M * norm_h1_sq * D_HK :=
  (operator_square_bregman_bound P hsymm hpos x y).trans
    (mul_le_mul hx hy (hpos y) (mul_nonneg hM hnorm))

end Operator

/-- Balancing the sublevel and Carleman terms optimizes the Hölder exponent. -/
theorem carleman_sublevel_holder_opt
    (I D C1 C2 α : ℝ) (_hI : 0 ≤ I) (hD : 0 < D) (hC1 : 0 < C1)
    (hC2 : 0 < C2) (hα : 0 < α)
    (hsub : ∀ ε : ℝ, 0 < ε →
      I ≤ C1 * ε ^ (-2 : ℝ) * D ^ ((1 : ℝ) / 2) + C2 * ε ^ α) :
    I ≤ 2 * C1 ^ (α / (2 + α)) * C2 ^ (2 / (2 + α)) *
      D ^ (α / (2 * (2 + α))) := by
  let A := C1 * D ^ ((1 : ℝ) / 2)
  let ε := (A / C2) ^ (2 + α)⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  have hratio : 0 < A / C2 := div_pos hA hC2
  have hdenom : 0 < 2 + α := by positivity
  have hε : 0 < ε := Real.rpow_pos_of_pos hratio _
  have hεpow : ε ^ (2 + α) = A / C2 := Real.rpow_inv_rpow hratio.le hdenom.ne'
  have hbalance : A * ε ^ (-2 : ℝ) = C2 * ε ^ α := by
    calc
      A * ε ^ (-2 : ℝ) = C2 * (A / C2) * ε ^ (-2 : ℝ) := by
        rw [mul_comm C2 (A / C2), div_mul_cancel₀ _ hC2.ne']
      _ = C2 * (ε ^ (2 + α) * ε ^ (-2 : ℝ)) := by rw [hεpow, mul_assoc]
      _ = C2 * ε ^ α := by
        rw [← Real.rpow_add hε, show 2 + α + (-2 : ℝ) = α by ring]
  have hscaled : C2 * ε ^ α =
      C1 ^ (α / (2 + α)) * C2 ^ (2 / (2 + α)) * D ^ (α / (2 * (2 + α))) := by
    have hC2exp : 1 - α / (2 + α) = 2 / (2 + α) := by
      field_simp
      ring
    have hDexp : (1 / 2 : ℝ) * (α / (2 + α)) = α / (2 * (2 + α)) := by
      field_simp
    dsimp [ε]
    rw [← Real.rpow_mul hratio.le, inv_mul_eq_div, Real.div_rpow hA.le hC2.le]
    calc
      C2 * (A ^ (α / (2 + α)) / C2 ^ (α / (2 + α))) =
          A ^ (α / (2 + α)) * (C2 / C2 ^ (α / (2 + α))) := by ring
      _ = A ^ (α / (2 + α)) * C2 ^ (2 / (2 + α)) := by
        rw [← hC2exp, Real.rpow_sub hC2, Real.rpow_one]
      _ = _ := by
        dsimp [A]
        rw [Real.mul_rpow hC1.le (Real.rpow_nonneg hD.le _), ← Real.rpow_mul hD.le, hDexp]
        ring
  have h := hsub ε hε
  calc
    I ≤ A * ε ^ (-2 : ℝ) + C2 * ε ^ α := by
      simpa only [A, mul_right_comm C1] using h
    _ = _ := by rw [hbalance, hscaled]; ring

/-- A sublevel bound with no polynomial remainder forces the integral to vanish. -/
theorem carleman_sublevel_holder_zero
    (I C2 α : ℝ) (hI : 0 ≤ I) (hC2 : 0 < C2) (hα : 0 < α)
    (hsub : ∀ ε : ℝ, 0 < ε → I ≤ C2 * ε ^ α) :
    I = 0 := by
  by_contra hne
  have hIpos : 0 < I := lt_of_le_of_ne hI (Ne.symm hne)
  have hratio : 0 < I / (2 * C2) := by positivity
  let ε := (I / (2 * C2)) ^ α⁻¹
  have hεpow : ε ^ α = I / (2 * C2) := Real.rpow_inv_rpow hratio.le hα.ne'
  have h := hsub ε (Real.rpow_pos_of_pos hratio _)
  rw [hεpow] at h
  have hsmall : C2 * (I / (2 * C2)) = I / 2 := by field_simp
  rw [hsmall] at h
  linarith

/-- Composing the square Bregman bound gives the one-third Hölder exponent. -/
theorem global_nonvanishing_one_third_holder
    (v_norm rho_norm C : ℝ) (hv : 0 ≤ v_norm) (hrho : 0 ≤ rho_norm) (hC : 0 ≤ C)
    (h : v_norm ^ 2 ≤ C * (v_norm * rho_norm) ^ ((1 : ℝ) / 2)) :
    v_norm ≤ C ^ ((2 : ℝ) / 3) * rho_norm ^ ((1 : ℝ) / 3) := by
  rcases hv.eq_or_lt with hzero | hvpos
  · rw [← hzero]
    positivity
  have hroot_sq : ((v_norm * rho_norm) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = v_norm * rho_norm := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hv hrho)]
    norm_num
  have hsquare : (v_norm ^ 2) ^ 2 ≤ (C * (v_norm * rho_norm) ^ ((1 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h 2
  have hcubic : v_norm ^ 3 ≤ C ^ 2 * rho_norm := by
    apply le_of_mul_le_mul_right _ hvpos
    rw [mul_pow, hroot_sq] at hsquare
    nlinarith only [hsquare]
  have hpow := Real.rpow_le_rpow (pow_nonneg hv 3) hcubic (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow (sq_nonneg C) hrho, ← Real.rpow_natCast, ← Real.rpow_mul hv,
    ← Real.rpow_natCast, ← Real.rpow_mul hC] at hpow
  norm_num at hpow
  exact hpow

section ProductMeasure

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

private theorem integral_coordinate {N : ℕ} (j : Fin N) (f : Ω → ℝ) :
    ∫ X : Fin N → Ω, f (X j) ∂(Measure.pi (fun _ : Fin N ↦ μ)) =
      (μ.real Set.univ) ^ (N - 1) * (∫ x, f x ∂μ) := by
  let g (i : Fin N) (x : Ω) := if i = j then f x else 1
  have hprod (X : Fin N → Ω) : (∏ i, g i (X i)) = f (X j) := by
    simp only [g, Finset.prod_ite_eq_of_mem' _ _ _ (Finset.mem_univ j)]
  simp_rw [← hprod]
  rw [integral_fintype_prod_eq_prod,
    ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
  have herase : (∏ i ∈ Finset.univ.erase j, ∫ x, g i x ∂μ) =
      (μ.real Set.univ) ^ (N - 1) := by
    calc
      _ = ∏ _i ∈ Finset.univ.erase j, μ.real Set.univ := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [g, Finset.ne_of_mem_erase hi, integral_const]
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]; simp
  rw [herase]
  simp [g]

private theorem coordinate_cross_moment {N : ℕ}
    (f : Ω → ℝ) (hf : Integrable f μ) (hmean : ∫ x, f x ∂μ = 0)
    (i j : Fin N) (hij : i ≠ j) :
    Integrable (fun X : Fin N → Ω ↦ f (X i) * f (X j)) (Measure.pi (fun _ : Fin N ↦ μ)) ∧
      (∫ X : Fin N → Ω, f (X i) * f (X j) ∂(Measure.pi (fun _ : Fin N ↦ μ))) = 0 := by
  let g (k : Fin N) (x : Ω) := (if k = i then f x else 1) * (if k = j then f x else 1)
  have hprod (X : Fin N → Ω) : (∏ k, g k (X k)) = f (X i) * f (X j) := by
    simp only [g, Finset.prod_mul_distrib,
      Finset.prod_ite_eq_of_mem' _ _ _ (Finset.mem_univ _)]
  simp_rw [← hprod]
  constructor
  · refine Integrable.fintype_prod fun k ↦ ?_
    by_cases hki : k = i
    · simpa [g, hki, hij] using hf
    · by_cases hkj : k = j
      · simpa [g, hki, hkj, hij.symm] using hf
      · simp [g, hki, hkj]
  · rw [integral_fintype_prod_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [g, hij] using hmean

/-- The `N`-particle Pythagorean variance identity, including the empty product at `N = 0`. -/
theorem n_particle_pythagorean_variance_identity
    (N : ℕ) (f : Ω → ℝ) (hf : MemLp f 2 μ) (hmean : ∫ x, f x ∂μ = 0) (a : ℝ) :
    ∫ X : Fin N → Ω, ((∑ j : Fin N, f (X j)) + a) ^ 2 ∂(Measure.pi (fun _ : Fin N ↦ μ)) =
      (N : ℝ) * (μ.real Set.univ) ^ (N - 1) * (∫ x, f x ^ 2 ∂μ) +
        a ^ 2 * (μ.real Set.univ) ^ N := by
  let ν := Measure.pi (fun _ : Fin N ↦ μ)
  let S (X : Fin N → Ω) := ∑ j : Fin N, f (X j)
  let Q (X : Fin N → Ω) := ∑ i : Fin N, ∑ j : Fin N, f (X i) * f (X j)
  have hf₁ := hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hpair (i j : Fin N) : Integrable (fun X : Fin N → Ω ↦ f (X i) * f (X j)) ν := by
    by_cases hij : i = j
    · subst j
      simpa only [← pow_two] using
        (integrable_comp_eval (μ := fun _ : Fin N ↦ μ) (i := i) hf.integrable_sq)
    · exact (coordinate_cross_moment μ f hf₁ hmean i j hij).1
  have hS : Integrable S ν := integrable_finsetSum _ fun i _ ↦ integrable_comp_eval (i := i) hf₁
  have hQ : Integrable Q ν := integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hpair i j
  have hSmean : ∫ X, S X ∂ν = 0 := by
    rw [show (∫ X, S X ∂ν) = ∑ i : Fin N, ∫ X, f (X i) ∂ν from
      integral_finsetSum _ (fun i _ ↦ integrable_comp_eval (i := i) hf₁)]
    simp [ν, integral_coordinate, hmean]
  have hdiag (i : Fin N) :
      (∑ j : Fin N, ∫ X, f (X i) * f (X j) ∂ν) =
        (μ.real Set.univ) ^ (N - 1) * (∫ x, f x ^ 2 ∂μ) := by
    calc
      _ = ∫ X, f (X i) * f (X i) ∂ν := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          exact (coordinate_cross_moment μ f hf₁ hmean i j hji.symm).2
        · simp
      _ = _ := by simpa only [ν, ← pow_two] using integral_coordinate μ i (fun x ↦ f x ^ 2)
  have hQmean : ∫ X, Q X ∂ν =
      (N : ℝ) * ((μ.real Set.univ) ^ (N - 1) * (∫ x, f x ^ 2 ∂μ)) := by
    unfold Q
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hpair i j))]
    simp_rw [integral_finsetSum _ (fun j _ ↦ hpair _ j), hdiag]
    simp
  have hν : ν.real Set.univ = (μ.real Set.univ) ^ N := by
    simp [ν, measureReal_def, Measure.pi_univ, Finset.prod_const, ENNReal.toReal_pow]
  have hexpand (X : Fin N → Ω) : (S X + a) ^ 2 = (Q X + (2 * a) * S X) + a ^ 2 := by
    have hSQ : S X ^ 2 = Q X := by
      rw [pow_two]
      exact Fintype.sum_mul_sum _ _
    rw [← hSQ]
    ring
  change (∫ X, (S X + a) ^ 2 ∂ν) = _
  simp_rw [hexpand]
  have hsum : Integrable (fun X ↦ Q X + (2 * a) * S X) ν := hQ.add (hS.const_mul (2 * a))
  rw [integral_add hsum (integrable_const _),
    integral_add hQ (hS.const_mul (2 * a)), integral_const_mul, hSmean, hQmean,
    integral_const, hν, smul_eq_mul]
  ring

/-- Dropping the square of the constant term gives the `N`-particle variance lower bound. -/
theorem n_particle_variance_lower_bound
    (N : ℕ) (f : Ω → ℝ) (hf : MemLp f 2 μ) (hmean : ∫ x, f x ∂μ = 0) (a : ℝ) :
    (N : ℝ) * (μ.real Set.univ) ^ (N - 1) * (∫ x, f x ^ 2 ∂μ) ≤
      ∫ X : Fin N → Ω, ((∑ j : Fin N, f (X j)) + a) ^ 2 ∂(Measure.pi (fun _ : Fin N ↦ μ)) := by
  rw [n_particle_pythagorean_variance_identity μ N f hf hmean a]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg a) (pow_nonneg measureReal_nonneg N))

end ProductMeasure

section MoreauYosida

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Moreau–Yosida contraction in the `H^2` norm. -/
theorem moreau_yosida_h2_contraction
    (T : H ≃L[ℝ] H) (hsymm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (v₀ vε ρ₀ ρε : H) (ε : ℝ) (hε : 0 < ε)
    (hprox : T (ρε - ρ₀) = ε • T.symm vε)
    (hmono : 0 ≤ ⟪v₀ - vε, ρε - ρ₀⟫_ℝ) :
    ‖T.symm vε‖ ≤ ‖T.symm v₀‖ ∧ ‖T (ρε - ρ₀)‖ ≤ ε * ‖T.symm v₀‖ := by
  have hpair : ⟪v₀ - vε, ρε - ρ₀⟫_ℝ = ⟪T.symm (v₀ - vε), T (ρε - ρ₀)⟫_ℝ := by
    rw [← hsymm, T.apply_symm_apply]
  rw [hpair, hprox, real_inner_smul_right, map_sub, inner_sub_left] at hmono
  have hin : ⟪T.symm vε, T.symm vε⟫_ℝ ≤ ⟪T.symm v₀, T.symm vε⟫_ℝ :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hmono hε)
  have hnorm : ‖T.symm vε‖ ≤ ‖T.symm v₀‖ := by
    have hsq := hin.trans (real_inner_le_norm (T.symm v₀) (T.symm vε))
    rw [real_inner_self_eq_norm_mul_norm] at hsq
    by_contra! hlt
    exact (not_lt_of_ge hsq) (mul_lt_mul_of_pos_right hlt ((norm_nonneg _).trans_lt hlt))
  refine ⟨hnorm, ?_⟩
  rw [hprox, norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_le_mul_of_nonneg_left hnorm hε.le

/-- Linear-rate convergence of Moreau–Yosida inversion on `H^2`. -/
theorem moreau_yosida_h2_linear_convergence
    (T : H ≃L[ℝ] H) (hsymm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (v₀ vε ρ₀ ρε : H) (ε L : ℝ) (hε : 0 < ε) (hL : 0 ≤ L)
    (hprox : T (ρε - ρ₀) = ε • T.symm vε)
    (hmono : 0 ≤ ⟪v₀ - vε, ρε - ρ₀⟫_ℝ)
    (hHK : ‖vε - v₀‖ ≤ L * ‖T (ρε - ρ₀)‖) :
    ‖vε - v₀‖ ≤ ε * L * ‖T.symm v₀‖ := by
  have h := (moreau_yosida_h2_contraction T hsymm v₀ vε ρ₀ ρε ε hε hprox hmono).2
  calc
    ‖vε - v₀‖ ≤ L * ‖T (ρε - ρ₀)‖ := hHK
    _ ≤ L * (ε * ‖T.symm v₀‖) := mul_le_mul_of_nonneg_left h hL
    _ = ε * L * ‖T.symm v₀‖ := by ring

end MoreauYosida

end FormalChemResearch.CoulombHKVRep.Analysis.Bregman
