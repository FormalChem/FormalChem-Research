module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Interacting pure-state versus ensemble classification

Rank bounds and Frobenius distance gaps for pure-state real densities, the octahedral
six-well model (adjacency spectrum, second-order splitting, pure-Hubbard channel sums),
the `K_6` Schur complement and kernel, projection trace-distance identities, heat-kernel
variational obstruction, transversal-block injectivity, and odd-electron spin degeneracy.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace FormalChemResearch.CoulombHKVRep.Analysis.PureEnsemble

/-- A pure-state real density matrix is positive semidefinite with rank at most `2h`, and has
unit trace under the normalization. -/
theorem pure_state_real_density_psd_and_rank_le
    (d h : ℕ) (x y : Fin h → Fin d → ℝ) :
    let C := ∑ ν : Fin h, (Matrix.vecMulVec (x ν) (x ν) + Matrix.vecMulVec (y ν) (y ν))
    C.IsHermitian ∧ (∀ v : Fin d → ℝ, 0 ≤ dotProduct v (C.mulVec v)) ∧
      C.rank ≤ 2 * h ∧
      ((∑ ν : Fin h, ((∑ i : Fin d, (x ν i) ^ 2) + (∑ i : Fin d, (y ν i) ^ 2))) = 1 →
        C.trace = 1) := by
  intro C
  let B : Matrix (Fin d) (Fin h ⊕ Fin h) ℝ := fun i k => Sum.elim x y k i
  have hGram : C = B * Bᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    change _ = ∑ k : Fin h ⊕ Fin h, Sum.elim x y k i * Sum.elim x y k j
    simp only [C, Matrix.sum_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, hGram, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · intro v
    have htranspose : v ᵥ* B = Bᵀ *ᵥ v := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Bᵀ v
    rw [hGram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, htranspose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((Bᵀ).mulVec v i)
  · rw [hGram]
    exact (Matrix.rank_mul_le_left B Bᵀ).trans (by
      simpa [two_mul] using Matrix.rank_le_card_width B)
  · intro hnorm
    simpa only [C, Matrix.trace_sum, Matrix.trace_add, Matrix.trace_vecMulVec, dotProduct,
      pow_two] using hnorm

/-- Every density matrix of rank at most `2h` is realized by a pure state on `h` pairs. -/
theorem rank_le_two_h_realizable_by_pure_state
    (d h : ℕ) (p : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (_hmass : ∑ i, p i = 1)
    (hsupport : ∀ i : Fin d, 2 * h ≤ i.val → p i = 0) :
    let w : ℕ → Fin d → ℝ := fun k =>
      if hk : k < d then Real.sqrt (p ⟨k, hk⟩) • u ⟨k, hk⟩ else 0
    let x : Fin h → Fin d → ℝ := fun ν => w ν.val
    let y : Fin h → Fin d → ℝ := fun ν => w (h + ν.val)
    (∑ ν : Fin h, (Matrix.vecMulVec (x ν) (x ν) + Matrix.vecMulVec (y ν) (y ν))) =
      ∑ i : Fin d, p i • Matrix.vecMulVec (u i) (u i) := by
  intro w x y
  let G : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k => Matrix.vecMulVec (w k) (w k)
  have hG (i : Fin d) : G i.val = p i • Matrix.vecMulVec (u i) (u i) := by
    ext a b
    simp only [G, w, dite_eq_left i.isLt, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    calc
      _ = (Real.sqrt (p i)) ^ 2 * (u i a * u i b) := by ring
      _ = _ := by rw [Real.sq_sqrt (hp i)]
  have hzero (k : ℕ) (hk : min (h + h) d ≤ k) : G k = 0 := by
    by_cases hkd : k < d
    · have hkh : 2 * h ≤ k := by omega
      rw [show G k = G (⟨k, hkd⟩ : Fin d).val from rfl, hG, hsupport ⟨k, hkd⟩ hkh, zero_smul]
    · ext i j
      simp [G, w, hkd]
  have hsum (n : ℕ) (hn : min (h + h) d ≤ n) :
      (∑ k ∈ Finset.range (min (h + h) d), G k) = ∑ k ∈ Finset.range n, G k :=
    Finset.sum_subset (Finset.range_mono hn) fun k _ hk =>
      hzero k (Nat.le_of_not_lt fun hlt => hk (Finset.mem_range.mpr hlt))
  change (∑ ν : Fin h, (G ν.val + G (h + ν.val))) = _
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range G,
    Fin.sum_univ_eq_sum_range (fun k => G (h + k)),
    ← Finset.sum_range_add]
  calc
    _ = ∑ k ∈ Finset.range d, G k := (hsum (h + h) (min_le_left _ _)).symm.trans
      (hsum d (min_le_right _ _))
    _ = _ := by rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => hG i

private theorem isotropic_distance_expansion {d : ℕ} (hd : (d : ℝ) ≠ 0)
    (lam : Fin d → ℝ) (hmass : ∑ i, lam i = 1) :
    (∑ i, (lam i - 1 / (d : ℝ)) ^ 2) = (∑ i, lam i ^ 2) - 1 / (d : ℝ) := by
  calc
    _ = ∑ i, (lam i ^ 2 - (2 / (d : ℝ)) * lam i + (1 / (d : ℝ)) ^ 2) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

/-- Rank-constrained isotropic Frobenius lower bound and its attainment. -/
theorem isotropic_frobenius_distance_rank_bound
    (d r : ℕ) (hr : 1 ≤ r) (hd : r < d) :
    (∀ (lam : Fin d → ℝ) (S : Finset (Fin d)), (∀ i, 0 ≤ lam i) →
      (∑ i, lam i = 1) → S.card ≤ r → (∀ i ∉ S, lam i = 0) →
      ((d : ℝ) - r) / ((r : ℝ) * d) ≤ ∑ i, (lam i - 1 / (d : ℝ)) ^ 2) ∧
    (∀ (S : Finset (Fin d)), S.card = r →
      let lam : Fin d → ℝ := fun i => if i ∈ S then 1 / (r : ℝ) else 0
      (∑ i, lam i = 1) ∧
        (∑ i, (lam i - 1 / (d : ℝ)) ^ 2) = ((d : ℝ) - r) / ((r : ℝ) * d)) := by
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hvalue : ((d : ℝ) - r) / ((r : ℝ) * d) = 1 / (r : ℝ) - 1 / (d : ℝ) := by
    field_simp
  constructor
  · intro lam S _ hmass hcard hsupport
    have hsum : (∑ i ∈ S, lam i) = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hsupport i hi).trans hmass
    have hsq : (∑ i ∈ S, lam i ^ 2) = ∑ i, lam i ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hsupport i hi]
    have hCS := sq_sum_le_card_mul_sum_sq (s := S) (f := lam)
    rw [hsum, hsq, one_pow] at hCS
    have hcardR : (S.card : ℝ) ≤ r := by exact_mod_cast hcard
    have hbound : 1 / (r : ℝ) ≤ ∑ i, lam i ^ 2 :=
      (div_le_iff₀ hr_pos).2 (by
        rw [mul_comm]
        exact hCS.trans (mul_le_mul_of_nonneg_right hcardR (Finset.sum_nonneg fun i _ =>
          sq_nonneg (lam i))))
    rw [hvalue, isotropic_distance_expansion hd_pos.ne' lam hmass]
    exact sub_le_sub_right hbound _
  · intro S hcard lam
    have hsum (n : ℕ) (hn : n ≠ 0) :
        (∑ i, lam i ^ n) = (r : ℝ) * (1 / (r : ℝ)) ^ n := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [lam, hi, hn])]
      calc
        _ = ∑ _i ∈ S, (1 / (r : ℝ)) ^ n :=
          Finset.sum_congr rfl fun i hi => by simp [lam, hi]
        _ = _ := by simp [hcard, nsmul_eq_mul]
    have hmass : (∑ i, lam i) = 1 := by
      simpa [hr_pos.ne'] using hsum 1 (by norm_num)
    refine ⟨hmass, ?_⟩
    rw [isotropic_distance_expansion hd_pos.ne' lam hmass, hsum 2 (by norm_num), hvalue]
    field_simp

/-- Numerical special cases `1/6`, `1/20`, `1/12`. -/
theorem isotropic_frobenius_special_cases :
    ((3 : ℝ) - 2) / (2 * 3) = 1 / 6 ∧
      ((5 : ℝ) - 4) / (4 * 5) = 1 / 20 ∧
      ((6 : ℝ) - 4) / (4 * 6) = 1 / 12 := by
  norm_num

/-- Adjacency matrix of the octahedron graph (three opposite pairs). -/
def A_oct : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if i.val / 2 = j.val / 2 then 0 else 1

/-- Exact spectrum of the octahedron adjacency matrix with an orthogonal eigenbasis. -/
theorem octahedron_adjacency_exact_spectrum :
    let a : Fin 6 → ℝ := ![1, 1, 1, 1, 1, 1]
    let px : Fin 6 → ℝ := ![1, -1, 0, 0, 0, 0]
    let py : Fin 6 → ℝ := ![0, 0, 1, -1, 0, 0]
    let pz : Fin 6 → ℝ := ![0, 0, 0, 0, 1, -1]
    let b : Fin 6 → ℝ := ![1, 1, -1, -1, 0, 0]
    let c : Fin 6 → ℝ := ![1, 1, 1, 1, -2, -2]
    A_oct.mulVec a = (4 : ℝ) • a ∧
      A_oct.mulVec px = 0 ∧ A_oct.mulVec py = 0 ∧ A_oct.mulVec pz = 0 ∧
      A_oct.mulVec b = (-2 : ℝ) • b ∧ A_oct.mulVec c = (-2 : ℝ) • c ∧
      dotProduct a px = 0 ∧ dotProduct a py = 0 ∧ dotProduct a pz = 0 ∧
      dotProduct a b = 0 ∧ dotProduct a c = 0 ∧
      dotProduct px py = 0 ∧ dotProduct px pz = 0 ∧
      dotProduct px b = 0 ∧ dotProduct px c = 0 ∧
      dotProduct py pz = 0 ∧ dotProduct py b = 0 ∧ dotProduct py c = 0 ∧
      dotProduct pz b = 0 ∧ dotProduct pz c = 0 ∧ dotProduct b c = 0 := by
  dsimp only
  and_intros <;> first
    | (funext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, A_oct, Fin.sum_univ_six])
    | norm_num [dotProduct, Fin.sum_univ_six]

/-- Second-order `T1g` energy. -/
noncomputable def E2_T1g (U V1 V2 t : ℝ) : ℝ :=
  (-31 * U ^ 2 + 48 * U * V1 + 14 * U * V2 - 80 * V1 ^ 2 + 112 * V1 * V2 - 63 * V2 ^ 2) /
    (864 * t)

/-- Second-order `T2g` energy. -/
noncomputable def E2_T2g (U V1 V2 t : ℝ) : ℝ :=
  (-47 * U ^ 2 + 48 * U * V1 + 46 * U * V2 - 80 * V1 ^ 2 + 112 * V1 * V2 - 79 * V2 ^ 2) /
    (864 * t)

/-- Exact second-order octahedral splitting. -/
theorem octahedron_second_order_splitting_exact :
    (∀ (U V1 V2 t : ℝ), 0 < t →
      E2_T1g U V1 V2 t - E2_T2g U V1 V2 t = (U - V2) ^ 2 / (54 * t) ∧
      (U ≠ V2 → E2_T2g U V1 V2 t < E2_T1g U V1 V2 t)) ∧
    (∀ (U α : ℝ), 0 < U → 0 ≤ α → α ≤ 1 / 2 →
      let V1 := α * U
      let V2 := α * U / Real.sqrt 2
      V1 < (U + V2) / 2 ∧ U ≠ V2) := by
  constructor
  · intro U V1 V2 t ht
    have hdiff : E2_T1g U V1 V2 t - E2_T2g U V1 V2 t = (U - V2) ^ 2 / (54 * t) := by
      unfold E2_T1g E2_T2g
      field_simp
      ring
    refine ⟨hdiff, fun hUV => sub_pos.mp ?_⟩
    rw [hdiff]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hUV)) (by positivity)
  · intro U α hU hα hhalf V1 V2
    have hsqrt : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hV1 : 0 ≤ V1 := mul_nonneg hα hU.le
    have hV2 : 0 ≤ V2 := div_nonneg hV1 (Real.sqrt_nonneg _)
    have hV1_half : V1 ≤ U / 2 := by
      dsimp [V1]
      linarith only [mul_le_mul_of_nonneg_right hhalf hU.le]
    have hV2_lt : V2 < U :=
      (div_le_self hV1 hsqrt).trans_lt (hV1_half.trans_lt (by linarith only [hU]))
    refine ⟨?_, hV2_lt.ne.symm⟩
    rcases hV1_half.eq_or_lt with heq | hlt
    · have hV2_pos : 0 < V2 := div_pos (show 0 < V1 by rw [heq]; positivity) (by positivity)
      linarith only [heq, hV2_pos]
    · linarith only [hlt, hV2]

/-- Exact pure-Hubbard channel sums and their difference `1/54`. -/
theorem octahedron_pure_hubbard_channel_sum :
    (-((5 / 18 : ℚ) / 6 + (1 / 36) / 8 + (1 / 18) / 12) = -47 / 864) ∧
    (-((1 / 6 : ℚ) / 6 + (1 / 36) / 8 + (1 / 18) / 12) = -31 / 864) ∧
    ((-31 / 864 : ℚ) - (-47 / 864) = 1 / 54) ∧
    (-((5 / 18 : ℝ) / 6 + (1 / 36) / 8 + (1 / 18) / 12) = -47 / 864) ∧
    (-((1 / 6 : ℝ) / 6 + (1 / 36) / 8 + (1 / 18) / 12) = -31 / 864) ∧
    ((-31 / 864 : ℝ) - (-47 / 864) = 1 / 54) := by
  norm_num

/-- Schur-complement matrix `L_{K_6} = -11ᵀ`. -/
def L_K6 : Matrix (Fin 6) (Fin 6) ℝ := fun _ _ => -1

/-- Spectrum and five-dimensional kernel of `L_{K_6}`. -/
theorem k6_schur_complement_spectrum_and_kernel :
    L_K6.mulVec (fun _ => (1 : ℝ)) = (-6 : ℝ) • (fun _ => (1 : ℝ)) ∧
      (∀ v : Fin 6 → ℝ, (∑ i, v i = 0) ↔ L_K6.mulVec v = 0) ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin L_K6)) = 5 := by
  have happly (v : Fin 6 → ℝ) (i : Fin 6) : (L_K6.mulVec v) i = -(∑ j, v j) := by
    simp [Matrix.mulVec, dotProduct, L_K6, Finset.sum_neg_distrib]
  have hzero (v : Fin 6 → ℝ) : (∑ i, v i = 0) ↔ L_K6.mulVec v = 0 := by
    constructor
    · intro hv
      funext i
      simp [happly, hv]
    · intro hv
      have h := congrFun hv (0 : Fin 6)
      simpa [happly] using h
  refine ⟨?_, hzero, ?_⟩
  · funext i
    norm_num [happly, Fin.sum_univ_six]
  · let σ : (Fin 6 → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin 6, LinearMap.proj i
    have hσ (v : Fin 6 → ℝ) : σ v = ∑ i, v i := by simp [σ, LinearMap.sum_apply]
    have hker : (Matrix.mulVecLin L_K6).ker = σ.ker := by
      ext v
      simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hσ] using (hzero v).symm
    have hsurj : Function.Surjective σ := by
      intro s
      refine ⟨fun _ => s / 6, ?_⟩
      rw [hσ]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hdim := σ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi,
      Fintype.card_fin] at hdim
    rw [hker]
    omega

/-- Projection trace-distance identity for a pure state. -/
theorem pure_state_projection_trace_distance_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ p : H) (hΨ : ‖Ψ‖ = 1) (inner_orth : ⟪p, Ψ - p⟫_ℝ = 0) :
    ‖p‖ ^ 2 + ‖Ψ - p‖ ^ 2 = 1 ∧
      (0 < ‖p‖ → let ψ := ‖p‖⁻¹ • p
        ‖ψ‖ = 1 ∧ ⟪Ψ, ψ⟫_ℝ = ‖p‖ ∧ 1 - ⟪Ψ, ψ⟫_ℝ ^ 2 = ‖Ψ - p‖ ^ 2) := by
  have hsum : ‖p‖ ^ 2 + ‖Ψ - p‖ ^ 2 = 1 := by
    simpa only [add_comm p (Ψ - p), sub_add_cancel, hΨ, pow_two, mul_one] using
      (norm_add_sq_eq_norm_sq_add_norm_sq_real inner_orth).symm
  refine ⟨hsum, ?_⟩
  intro hp ψ
  have hoverlap : ⟪Ψ, p⟫_ℝ = ‖p‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at inner_orth
    rw [real_inner_comm]
    linarith only [inner_orth]
  have hψ : ⟪Ψ, ψ⟫_ℝ = ‖p‖ := by
    rw [show ψ = ‖p‖⁻¹ • p from rfl, real_inner_smul_right, hoverlap, pow_two]
    simp [hp.ne']
  refine ⟨?_, hψ, ?_⟩
  · simp [ψ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), hp.ne']
  · rw [hψ]
    linarith only [hsum]

/-- Heat-kernel variational gap obstruction. -/
theorem heat_kernel_variational_gap_obstruction
    (N : ℕ) (g Ds d0 dist_s_0 norm_Q_sq dist_psi_s : ℝ)
    (_hg : 0 < g) (_hDs_nonneg : 0 ≤ Ds) (_hDs_lt : Ds < g)
    (_hQ_nonneg : 0 ≤ norm_Q_sq) (hQ : norm_Q_sq ≤ Ds / g)
    (hdist : dist_psi_s ≤ 2 * N * Real.sqrt norm_Q_sq)
    (htri : d0 ≤ dist_s_0 + dist_psi_s) :
    d0 ≤ dist_s_0 + 2 * N * Real.sqrt (Ds / g) ∧
      (dist_s_0 + 2 * N * Real.sqrt (Ds / g) < d0 → False) := by
  have hbound : d0 ≤ dist_s_0 + 2 * N * Real.sqrt (Ds / g) :=
    htri.trans (add_le_add_right (hdist.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (by positivity))) _)
  exact ⟨hbound, not_lt_of_ge hbound⟩

/-- Transversal interacting block is injective. -/
theorem interacting_transversal_block_injective
    {E F W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup W] [Module ℝ W]
    (pairEW : E →ₗ[ℝ] W →ₗ[ℝ] ℝ) (pairFF : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (χ : E →ₗ[ℝ] W) (S : E →ₗ[ℝ] F) (S_adj : F →ₗ[ℝ] W)
    (hadj : ∀ f b, pairEW f (S_adj b) = pairFF (S f) b)
    (hinj : Function.Injective S_adj)
    (hUCP : ∀ f : E, S f = 0 → pairEW f (-(χ f)) = 0 → f = 0) :
    Function.Injective (fun fb : LinearMap.ker S × F => χ fb.1.val + S_adj fb.2) := by
  rintro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ heq
  change χ f₁.val + S_adj b₁ = χ f₂.val + S_adj b₂ at heq
  let f : E := f₁.val - f₂.val
  have hSf : S f = 0 := by
    simp [f, LinearMap.mem_ker.mp f₁.property, LinearMap.mem_ker.mp f₂.property]
  have hblock : χ f + S_adj (b₁ - b₂) = 0 := by
    rw [show f = f₁.val - f₂.val from rfl, map_sub, map_sub, sub_add_sub_comm, heq, sub_self]
  have hχ : -(χ f) = S_adj (b₁ - b₂) := by
    calc
      -(χ f) = -(χ f) + (χ f + S_adj (b₁ - b₂)) := by rw [hblock, add_zero]
      _ = _ := neg_add_cancel_left _ _
  have hf : f = 0 := hUCP f hSf (by rw [hχ, hadj, hSf, map_zero, LinearMap.zero_apply])
  have hff : f₁ = f₂ := Subtype.ext (sub_eq_zero.mp hf)
  have hbb : b₁ = b₂ := hinj (add_left_cancel (by simpa only [hff] using heq))
  exact Prod.ext hff hbb

/-- Odd-electron half-integer spin degeneracy. -/
theorem odd_electron_half_integer_spin_degeneracy :
    (∀ N : ℕ, Odd N → (-1 : ℤ) ^ N = -1) ∧
    (∀ twoS : ℕ, (-1 : ℤ) ^ twoS = -1 →
      let h := twoS + 1
      Even h ∧ 2 ≤ h) := by
  refine ⟨fun _ hN => hN.neg_one_pow, fun twoS hspin => ?_⟩
  have hodd : Odd twoS := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℤ) ≠ 1)).mp hspin
  refine ⟨hodd.add_one, ?_⟩
  obtain ⟨k, hk⟩ := hodd
  omega

end FormalChemResearch.CoulombHKVRep.Analysis.PureEnsemble
