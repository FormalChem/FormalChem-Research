module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Spectral band and inverse-norm blow-up for compact perturbations

Weyl sequences, compact-perturbation resolvent bounds, the unweighted non-coercivity criterion,
the inverse-norm blow-up as the density floor tends to zero, and the exact weighted `2I`
statement of the Bakry–Émery symmetrization. The 3D Coulomb Sobolev/Hölder exponent identities
are also certified.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace FormalChemResearch.CoulombHKVRep.Analysis.SpectralBand

/-- Approximate eigenvectors of unit norm give a lower bound on the inverse norm. -/
theorem weyl_sequence_inv_norm_lower_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E ≃L[ℝ] E) (f : ℕ → E)
    {μ : ℝ} (hμ : 0 < μ) (hunit : ∀ n, ‖f n‖ = 1)
    (hweyl : Tendsto (fun n => ‖A (f n) - μ • f n‖) atTop (𝓝 0)) :
    μ⁻¹ ≤ ‖(A.symm : E →L[ℝ] E)‖ := by
  let B : E →L[ℝ] E := A.symm
  have hlim : Tendsto (fun n => ‖B‖ * (‖A (f n) - μ • f n‖ + μ)) atTop
      (𝓝 (‖B‖ * μ)) := by
    simpa only [zero_add] using (hweyl.add_const μ).const_mul ‖B‖
  rw [← one_div, div_le_iff₀ hμ]
  apply ge_of_tendsto' hlim
  intro n
  have hnorm : ‖A (f n)‖ ≤ ‖A (f n) - μ • f n‖ + μ := by
    have hscalar : ‖μ • f n‖ = μ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hμ, hunit n]
    have htriangle := norm_sub_norm_le (A (f n)) (μ • f n)
    rw [hscalar] at htriangle
    linarith
  calc
    1 = ‖B (A (f n))‖ := by simpa [B] using (hunit n).symm
    _ ≤ ‖B‖ * ‖A (f n)‖ := B.le_opNorm _
    _ ≤ ‖B‖ * (‖A (f n) - μ • f n‖ + μ) :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg B)

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Compact

variable [CompleteSpace H]

/-- A compact operator sends a bounded weakly null sequence to a norm-null sequence. -/
theorem isCompactOperator_weak_tendsto_zero (K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (f : ℕ → H) (hbounded : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C)
    (hweak : ∀ y : H, Tendsto (fun n => ⟪y, f n⟫_ℝ) atTop (𝓝 0)) :
    Tendsto (fun n => ‖K (f n)‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨s, hs, himage⟩ := hK.image_closedBall_subset_compact (f := K.toLinearMap) C
  apply tendsto_of_subseq_tendsto
  intro subseq hsubseq
  obtain ⟨z, _, further, hfurther, hz⟩ := hs.tendsto_subseq
    (x := fun n => K (f (subseq n))) fun n =>
      himage ⟨f (subseq n), mem_closedBall_zero_iff.mpr (hC _), rfl⟩
  have hweakImage : Tendsto (fun n => ⟪z, K (f (subseq (further n)))⟫_ℝ) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left] using
      ((hweak (K.adjoint z)).comp hsubseq).comp hfurther.tendsto_atTop
  have hstrongInner : Tendsto (fun n => ⟪z, K (f (subseq (further n)))⟫_ℝ) atTop
      (𝓝 ⟪z, z⟫_ℝ) :=
    ((InnerProductSpace.toDual ℝ H z).continuous.tendsto z).comp hz
  have hz0 : z = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
    (tendsto_nhds_unique hstrongInner hweakImage)
  exact ⟨further, by simpa only [Function.comp_def, hz0, norm_zero] using hz.norm⟩

/-- A weakly null approximate eigenvector sequence persists under a compact perturbation. -/
theorem compact_perturb_mult_inv_lower_bound (M K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (A : H ≃L[ℝ] H) (hA : A.toContinuousLinearMap = M + K) (f : ℕ → H)
    {μ : ℝ} (hμ : 0 < μ) (hunit : ∀ n, ‖f n‖ = 1)
    (hweak : ∀ y : H, Tendsto (fun n => ⟪y, f n⟫_ℝ) atTop (𝓝 0))
    (hM : Tendsto (fun n => ‖M (f n) - μ • f n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖A (f n) - μ • f n‖) atTop (𝓝 0) ∧
      μ⁻¹ ≤ ‖(A.symm : H →L[ℝ] H)‖ := by
  have hsmall := isCompactOperator_weak_tendsto_zero K hK f ⟨1, fun n => (hunit n).le⟩ hweak
  have hsum : Tendsto (fun n => (M (f n) - μ • f n) + K (f n)) atTop (𝓝 (0 : H)) := by
    simpa only [zero_add] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr hM).add
        (tendsto_zero_iff_norm_tendsto_zero.mpr hsmall)
  have hAapply (n : ℕ) : A (f n) = M (f n) + K (f n) :=
    congrArg (fun T : H →L[ℝ] H => T (f n)) hA
  have hweyl : Tendsto (fun n => ‖A (f n) - μ • f n‖) atTop (𝓝 0) := by
    simpa only [hAapply, sub_add_eq_add_sub, norm_zero] using hsum.norm
  exact ⟨hweyl, weyl_sequence_inv_norm_lower_bound A f hμ hunit hweyl⟩

/-- A weakly null unit sequence at zero rules out a positive lower bound. -/
theorem unweighted_zero_inf_not_bounded_below (M K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (hex : ∃ f : ℕ → H, (∀ n, ‖f n‖ = 1) ∧
      (∀ y : H, Tendsto (fun n => ⟪y, f n⟫_ℝ) atTop (𝓝 0)) ∧
      Tendsto (fun n => ‖M (f n)‖) atTop (𝓝 0)) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ u : H, c * ‖u‖ ≤ ‖(M + K) u‖ := by
  obtain ⟨f, hunit, hweak, hM⟩ := hex
  have hsmall := isCompactOperator_weak_tendsto_zero K hK f ⟨1, fun n => (hunit n).le⟩ hweak
  have hsum : Tendsto (fun n => ‖M (f n)‖ + ‖K (f n)‖) atTop (𝓝 0) := by
    simpa only [zero_add] using hM.add hsmall
  rintro ⟨c, hc, hlower⟩
  apply not_le_of_gt hc
  apply ge_of_tendsto' hsum
  intro n
  simpa only [hunit n, mul_one, add_apply] using
    (hlower (f n)).trans (norm_add_le (M (f n)) (K (f n)))

/-- The unweighted operator at zero infimum cannot be a continuous linear equivalence. -/
theorem unweighted_zero_inf_not_equiv (M K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (hex : ∃ f : ℕ → H, (∀ n, ‖f n‖ = 1) ∧
      (∀ y : H, Tendsto (fun n => ⟪y, f n⟫_ℝ) atTop (𝓝 0)) ∧
      Tendsto (fun n => ‖M (f n)‖) atTop (𝓝 0)) :
    ¬ ∃ A : H ≃L[ℝ] H, A.toContinuousLinearMap = M + K := by
  rintro ⟨A, hA⟩
  let B : H →L[ℝ] H := A.symm
  have hB : 0 < ‖B‖ + 1 := by linarith [norm_nonneg B]
  apply unweighted_zero_inf_not_bounded_below M K hK hex
  refine ⟨(‖B‖ + 1)⁻¹, inv_pos.mpr hB, fun u => ?_⟩
  have hAu : A u = (M + K) u := congrArg (fun T : H →L[ℝ] H => T u) hA
  rw [← hAu, ← div_eq_inv_mul]
  apply (div_le_iff₀ hB).2
  calc
    ‖u‖ = ‖B (A u)‖ := by simp [B]
    _ ≤ ‖B‖ * ‖A u‖ := B.le_opNorm _
    _ ≤ ‖A u‖ * (‖B‖ + 1) := by
      rw [mul_comm ‖A u‖]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end Compact

/-- Positive Weyl values `2 * ρmin k` approaching zero force the inverse norms to diverge. -/
theorem blowup_as_rho_min_tendsto_zero (A : ℕ → H ≃L[ℝ] H) (ρmin : ℕ → ℝ)
    (hρ : ∀ k, 0 < 2 * ρmin k) (hρzero : Tendsto ρmin atTop (𝓝 0))
    (hweyl : ∀ k, ∃ f : ℕ → H, (∀ n, ‖f n‖ = 1) ∧
      Tendsto (fun n => ‖A k (f n) - (2 * ρmin k) • f n‖) atTop (𝓝 0)) :
    Tendsto (fun k => ‖((A k).symm : H →L[ℝ] H)‖) atTop atTop := by
  have hpos : Tendsto (fun k => 2 * ρmin k) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hρ⟩
    simpa only [mul_zero] using hρzero.const_mul 2
  apply tendsto_atTop_mono _ (tendsto_inv_nhdsGT_zero.comp hpos)
  intro k
  obtain ⟨f, hunit, hresidual⟩ := hweyl k
  exact weyl_sequence_inv_norm_lower_bound (A k) f (hρ k) hunit hresidual

/-- Every orthonormal sequence is weakly null by Bessel's inequality. -/
private theorem orthonormal_tendsto_inner_zero {e : ℕ → H} (he : Orthonormal ℝ e) (y : H) :
    Tendsto (fun n => ⟪y, e n⟫_ℝ) atTop (𝓝 0) := by
  have hsq := (he.inner_products_summable y).tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), real_inner_comm y] using hsq.sqrt

/-- An orthonormal sequence gives approximate eigenvectors at `2` for `2 • I + K`. -/
theorem weighted_bakry_emery_inv_lower_bound [CompleteSpace H]
    (S : H ≃L[ℝ] H) (K : H →L[ℝ] H)
    (hK : IsCompactOperator K) (hS : S.toContinuousLinearMap = (2 : ℝ) •
      ContinuousLinearMap.id ℝ H + K) (e : ℕ → H) (he : Orthonormal ℝ e) :
    Tendsto (fun n => ‖S (e n) - (2 : ℝ) • e n‖) atTop (𝓝 0) ∧
      (1 / 2 : ℝ) ≤ ‖(S.symm : H →L[ℝ] H)‖ := by
  simpa only [one_div] using compact_perturb_mult_inv_lower_bound
    ((2 : ℝ) • ContinuousLinearMap.id ℝ H) K hK S hS e (by norm_num : (0 : ℝ) < 2)
    he.norm_eq_one (orthonormal_tendsto_inner_zero he) (by simp)

/-- For the exact scalar operator, the inverse, its norm, and the norm scaling are explicit. -/
theorem weighted_one_electron_exact_two [Nontrivial H] (S : H ≃L[ℝ] H)
    (hS : S.toContinuousLinearMap = (2 : ℝ) • ContinuousLinearMap.id ℝ H) :
    (S.symm : H →L[ℝ] H) = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H ∧
      ‖(S.symm : H →L[ℝ] H)‖ = (1 / 2 : ℝ) ∧
      ∀ u : H, ‖u‖ = (1 / 2 : ℝ) * ‖S u‖ := by
  have hSapply (u : H) : S u = (2 : ℝ) • u :=
    congrArg (fun T : H →L[ℝ] H => T u) hS
  have hinv : (S.symm : H →L[ℝ] H) = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H := by
    ext u
    apply S.injective
    change S (S.symm u) = S ((1 / 2 : ℝ) • u)
    rw [S.apply_symm_apply, hSapply, smul_smul]
    norm_num
  refine ⟨hinv, ?_, ?_⟩
  · rw [hinv, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    norm_num
  · intro u
    rw [hSapply, norm_smul, Real.norm_eq_abs]
    norm_num
    ring

end Hilbert

/-- The 3D Coulomb Hölder and Sobolev exponents have a strict compactness margin. -/
theorem coulomb_3d_sobolev_exponents (p : ℝ) (hp : 2 < p ∧ p < 3) :
    let q := 6 * p / (6 - p)
    let s := 2 - 3 / p
    let θ := 3 / (2 * p)
    let r := 2 * p / (p - 1)
    let p' := p / (p - 1)
    (3 < q ∧ q < 6 ∧ 1 / 6 + 1 / q = 1 / p) ∧
    (1 / 2 < s ∧ s < 1 ∧ 1 / 2 - s / 3 = 1 / q) ∧
    (1 / 2 < θ ∧ θ < 3 / 4 ∧ 3 < r ∧ r < 4 ∧
      1 / p + 2 / r = 1 ∧ 1 / 2 - θ / 3 = 1 / r) ∧
    (s + θ = 2 - 3 / (2 * p) ∧ s + θ < 2 ∧ 1 / 2 < 2 - (s + θ)) ∧
    (3 / 2 < p' ∧ p' < 2 ∧ p' < 3) := by
  rcases hp with ⟨hp₂, hp₃⟩
  have hp₀ : 0 < p := by linarith
  have h6p : 0 < 6 - p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have h2p : 0 < 2 * p := by positivity
  have h6mul : 0 < 6 * p := by positivity
  have hq₀ : 0 < 6 * p / (6 - p) := div_pos h6mul h6p
  have hr₀ : 0 < 2 * p / (p - 1) := div_pos h2p hp1
  have hθlo : 1 / 2 < 3 / (2 * p) := (lt_div_iff₀ h2p).2 (by linarith)
  have hsθ : (2 - 3 / p) + 3 / (2 * p) = 2 - 3 / (2 * p) := by
    field_simp
    ring
  dsimp only
  refine ⟨⟨(lt_div_iff₀ h6p).2 (by linarith), (div_lt_iff₀ h6p).2 (by linarith), ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨hθlo, (div_lt_iff₀ h2p).2 (by linarith),
      (lt_div_iff₀ hp1).2 (by linarith), (div_lt_iff₀ hp1).2 (by linarith), ?_, ?_⟩,
    ⟨hsθ, by rw [hsθ]; linarith, by rw [hsθ]; linarith⟩,
    ⟨(lt_div_iff₀ hp1).2 (by linarith), (div_lt_iff₀ hp1).2 (by linarith),
      (div_lt_iff₀ hp1).2 (by linarith)⟩⟩
  · field_simp
    ring
  · have h := (div_lt_iff₀ hp₀).2 (show 3 < (3 / 2) * p by linarith)
    linarith
  · have h := (lt_div_iff₀ hp₀).2 (show 1 * p < 3 by linarith)
    linarith
  · field_simp
    ring
  · field_simp
    ring
  · field_simp

end FormalChemResearch.CoulombHKVRep.Analysis.SpectralBand
