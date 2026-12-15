import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix

noncomputable section

namespace Conjectures.EnzymeCRNT.MatrixLifting

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ν]

/-- The continuous linear map of a matrix, also for rectangular matrices. -/
def toCLM (M : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

@[simp]
theorem toCLM_eq_toEuclideanCLM (M : Matrix ι ι ℝ) :
    toCLM M = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) M :=
  rfl

omit [DecidableEq κ] in
private theorem ofLp_toCLM (M : Matrix κ ι ℝ) (y : EuclideanSpace ℝ ι) :
    (toCLM M y).ofLp = M *ᵥ y.ofLp :=
  rfl

omit [DecidableEq κ] in
private theorem inner_toCLM (M : Matrix κ ι ℝ)
    (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    inner ℝ x (toCLM M y) = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, ofLp_toCLM, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq κ] in
theorem inner_toCLM_eq_sum (M : Matrix κ ι ℝ)
    (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    inner ℝ x (toCLM M y) = ∑ i, ∑ j, x i * M i j * y j := by
  simp only [inner_toCLM, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem toCLM_transpose (M : Matrix κ ι ℝ) :
    toCLM M.transpose = (toCLM M).adjoint := by
  ext y : 1
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, ← real_inner_comm (toCLM M x) y,
    inner_toCLM, inner_toCLM, Matrix.dotProduct_transpose_mulVec]

private theorem toCLM_mul_apply (M : Matrix ν κ ℝ) (N : Matrix κ ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    toCLM (M * N) x = toCLM M (toCLM N x) := by
  apply WithLp.ofLp_injective
  rw [ofLp_toCLM, ofLp_toCLM, ofLp_toCLM, Matrix.mulVec_mulVec]

private abbrev quadratic (P : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  inner ℝ y (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) P y)

private theorem quadratic_one (y : EuclideanSpace ℝ ι) :
    quadratic (1 : Matrix ι ι ℝ) y = ‖y‖ ^ 2 := by
  simp [quadratic]

private theorem quadratic_congruence (U : Matrix κ ι ℝ) (P : Matrix κ κ ℝ)
    (y : EuclideanSpace ℝ ι) :
    quadratic (U.transpose * P * U) y = quadratic P (toCLM U y) := by
  change inner ℝ y (toCLM (U.transpose * P * U) y) =
    inner ℝ (toCLM U y) (toCLM P (toCLM U y))
  rw [Matrix.mul_assoc, toCLM_mul_apply, toCLM_mul_apply, toCLM_transpose,
    ContinuousLinearMap.adjoint_inner_right]

omit [DecidableEq κ] in
private theorem inner_toCLM_lower (M : Matrix κ ι ℝ)
    (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    -(‖toCLM M‖ * ‖x‖ * ‖y‖) ≤ inner ℝ x (toCLM M y) := by
  have h := (abs_real_inner_le_norm x (toCLM M y)).trans
    (mul_le_mul_of_nonneg_left ((toCLM M).le_opNorm y) (norm_nonneg x))
  simpa only [mul_left_comm ‖x‖, mul_assoc] using (abs_le.mp h).1

/-- A symmetric form with a positive direction and a coercive Lyapunov derivative. -/
def IsLyapunovWitness (J P : Matrix ι ι ℝ) : Prop :=
  P.transpose = P ∧
    (∃ α : ℝ, 0 < α ∧ ∀ y : EuclideanSpace ℝ ι,
      α * ‖y‖ ^ 2 ≤
        inner ℝ y (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (J.transpose * P + P * J) y)) ∧
    (∃ v : EuclideanSpace ℝ ι, 0 < inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) P v))

theorem isLyapunovWitness_conj {U : Matrix κ ι ℝ} {Uinv : Matrix ι κ ℝ}
    (hU : U * Uinv = 1) (hUinv : Uinv * U = 1) {J₁ P₁ : Matrix ι ι ℝ}
    (h : IsLyapunovWitness J₁ P₁) :
    IsLyapunovWitness (U * J₁ * Uinv) (Uinv.transpose * P₁ * Uinv) := by
  obtain ⟨hP, ⟨α, hα, hcoercive⟩, ⟨v, hv⟩⟩ := h
  have htranspose : U.transpose * Uinv.transpose = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hUinv
  have hderivative :
      (U * J₁ * Uinv).transpose * (Uinv.transpose * P₁ * Uinv) +
          (Uinv.transpose * P₁ * Uinv) * (U * J₁ * Uinv) =
        Uinv.transpose * (J₁.transpose * P₁ + P₁ * J₁) * Uinv := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.transpose Uinv.transpose, htranspose, Matrix.one_mul,
      ← Matrix.mul_assoc Uinv U, hUinv]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  let d : ℝ := ‖toCLM U‖ + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hleft (y : EuclideanSpace ℝ κ) : toCLM U (toCLM Uinv y) = y := by
    rw [← toCLM_mul_apply, hU, toCLM_eq_toEuclideanCLM, map_one]
    rfl
  have hright : toCLM Uinv (toCLM U v) = v := by
    rw [← toCLM_mul_apply, hUinv, toCLM_eq_toEuclideanCLM, map_one]
    rfl
  refine ⟨?_, ⟨α / d ^ 2, by positivity, ?_⟩, ⟨toCLM U v, ?_⟩⟩
  · simp [Matrix.transpose_mul, Matrix.mul_assoc, hP]
  · intro y
    change α / d ^ 2 * ‖y‖ ^ 2 ≤ quadratic _ y
    rw [hderivative, quadratic_congruence]
    have hnorm : ‖y‖ ≤ d * ‖toCLM Uinv y‖ := by
      calc
        ‖y‖ = ‖toCLM U (toCLM Uinv y)‖ := by rw [hleft]
        _ ≤ ‖toCLM U‖ * ‖toCLM Uinv y‖ := (toCLM U).le_opNorm _
        _ ≤ d * ‖toCLM Uinv y‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    calc
      α / d ^ 2 * ‖y‖ ^ 2 ≤ α / d ^ 2 * (d * ‖toCLM Uinv y‖) ^ 2 := by gcongr
      _ = α * ‖toCLM Uinv y‖ ^ 2 := by field_simp
      _ ≤ _ := hcoercive _
  · change 0 < quadratic _ (toCLM U v)
    rwa [quadratic_congruence, hright]

theorem isLyapunovWitness_affine_perturbation {J P : Matrix ι ι ℝ}
    (h : IsLyapunovWitness J P) (K : Matrix ι ι ℝ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M ≥ M₀, IsLyapunovWitness (J + (1 / M) • K) P := by
  obtain ⟨hP, ⟨α, hα, hcoercive⟩, hv⟩ := h
  let E := K.transpose * P + P * K
  let d := ‖toCLM E‖
  refine ⟨2 * (d + 1) / α, by dsimp [d]; positivity, ?_⟩
  intro M hM
  have hMpos : 0 < M := lt_of_lt_of_le (by dsimp [d]; positivity) hM
  have hbound : (1 / M) * d ≤ α / 2 := by
    have h := (div_le_iff₀ hα).mp hM
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hMpos]
    linarith
  refine ⟨hP, ⟨α / 2, by positivity, ?_⟩, hv⟩
  intro y
  have herr : -(d * ‖y‖ ^ 2) ≤ quadratic E y := by
    simpa only [d, toCLM_eq_toEuclideanCLM, pow_two, mul_assoc] using inner_toCLM_lower E y y
  have hpert :
      (J + (1 / M) • K).transpose * P + P * (J + (1 / M) • K) =
        (J.transpose * P + P * J) + (1 / M) • E := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, add_mul, mul_add,
      Matrix.smul_mul, Matrix.mul_smul, E, smul_add]
    abel
  rw [hpert, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    inner_add_right, real_inner_smul_right]
  have herr' := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 1 / M)
  have hbound' := mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖y‖)
  linarith [hcoercive y]

/-- The common fast block of the insertion Jacobian. -/
def fastBlockF (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * lam, 1; 2 * lam, -2]

/-- The normalized fast-block Lyapunov matrix. -/
def fastBlockPF (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-(1 / (8 * lam * (lam + 1)))) •
    !![4 * lam ^ 2 + 2 * lam + 4, 4 * lam ^ 2 + 2;
       4 * lam ^ 2 + 2, 4 * lam ^ 2 + 2 * lam + 1]

theorem fastBlockPF_transpose (lam : ℝ) :
    (fastBlockPF lam).transpose = fastBlockPF lam := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem fastBlock_lyapunov_eq {lam : ℝ} (hlam : 0 < lam) :
    (fastBlockF lam).transpose * fastBlockPF lam + fastBlockPF lam * fastBlockF lam = 1 := by
  have hne : lam ≠ 0 := ne_of_gt hlam
  have hne' : lam + 1 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fastBlockF, fastBlockPF, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

/-- The inverse of the fast block for positive `lam`. -/
def fastBlockFInv (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (2 * lam)) • !![-2, -1; -2 * lam, -2 * lam]

theorem fastBlockF_mul_inv {lam : ℝ} (hlam : 0 < lam) :
    fastBlockF lam * fastBlockFInv lam = 1 := by
  have hne : lam ≠ 0 := ne_of_gt hlam
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fastBlockF, fastBlockFInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

theorem fastBlockFInv_mul {lam : ℝ} (hlam : 0 < lam) :
    fastBlockFInv lam * fastBlockF lam = 1 :=
  mul_eq_one_comm.mp (fastBlockF_mul_inv hlam)

private theorem inner_fromBlocks (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) (y : EuclideanSpace ℝ (ι ⊕ κ)) :
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (y.ofLp ∘ Sum.inl)
    let z : EuclideanSpace ℝ κ := WithLp.toLp 2 (y.ofLp ∘ Sum.inr)
    quadratic (Matrix.fromBlocks A B C D) y =
      (quadratic A x + inner ℝ x (toCLM B z)) +
        (inner ℝ z (toCLM C x) + quadratic D z) := by
  dsimp only
  simp only [quadratic, ← toCLM_eq_toEuclideanCLM, inner_toCLM, Matrix.fromBlocks_mulVec]
  rw [show ∀ (u : ι → ℝ) (v : κ → ℝ), y.ofLp ⬝ᵥ Sum.elim u v =
      (y.ofLp ∘ Sum.inl) ⬝ᵥ u + (y.ofLp ∘ Sum.inr) ⬝ᵥ v by
    intros
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]]
  simp only [dotProduct_add]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem norm_sq_sum (y : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖y‖ ^ 2 =
      ‖(WithLp.toLp 2 (y.ofLp ∘ Sum.inl) : EuclideanSpace ℝ ι)‖ ^ 2 +
        ‖(WithLp.toLp 2 (y.ofLp ∘ Sum.inr) : EuclideanSpace ℝ κ)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rfl

/-- A coercive slow Lyapunov form lifts through the block shear for small positive `ε`. -/
theorem isLyapunovWitness_block_shear {ι_s : Type*} [Fintype ι_s] [DecidableEq ι_s]
    {lam : ℝ} (hlam : 0 < lam)
    (A : Matrix ι_s ι_s ℝ) (B_m1 B_0 : Matrix ι_s (Fin 2) ℝ)
    (C : Matrix (Fin 2) ι_s ℝ) (D_0 : Matrix (Fin 2) (Fin 2) ℝ)
    {P₀ : Matrix ι_s ι_s ℝ}
    (h : IsLyapunovWitness (A - B_m1 * fastBlockFInv lam * C) P₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ →
      ∃ P_eps : Matrix (ι_s ⊕ Fin 2) (ι_s ⊕ Fin 2) ℝ,
        IsLyapunovWitness
          (Matrix.fromBlocks A (ε⁻¹ • B_m1 + B_0) C (ε⁻¹ • fastBlockF lam + D_0)) P_eps := by
  let F := fastBlockF lam
  let PF := fastBlockPF lam
  let R := B_m1 * fastBlockFInv lam
  let Jsmall := A - R * C
  let T := Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) (-R) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Tinv := Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) R 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let P := Matrix.fromBlocks P₀ 0 0 PF
  let E₁₂ := Jsmall * R + B_0 - R * D_0
  let E₂₂ := C * R + D_0
  let H := C.transpose * PF + P₀ * E₁₂
  let G := E₂₂.transpose * PF + PF * E₂₂
  have hinverse : T * Tinv = 1 ∧ Tinv * T = 1 := by
    constructor <;> simp [T, Tinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hRF : R * F = B_m1 := by
    simp [R, F, Matrix.mul_assoc, fastBlockFInv_mul hlam]
  change IsLyapunovWitness Jsmall P₀ at h
  obtain ⟨hP₀, ⟨α, hα, hslow⟩, ⟨v, hv⟩⟩ := h
  have hPF : PF.transpose = PF := fastBlockPF_transpose lam
  have hF : F.transpose * PF + PF * F = 1 := fastBlock_lyapunov_eq hlam
  have hsymm : P.transpose = P := by
    simp [P, Matrix.fromBlocks_transpose, hP₀, hPF]
  have hpos : ∃ v, 0 < quadratic P v := by
    let w : EuclideanSpace ℝ (ι_s ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim v.ofLp 0)
    refine ⟨w, ?_⟩
    have hx : (WithLp.toLp 2 (w.ofLp ∘ Sum.inl) : EuclideanSpace ℝ ι_s) = v := rfl
    have hz : (WithLp.toLp 2 (w.ofLp ∘ Sum.inr) : EuclideanSpace ℝ (Fin 2)) = 0 := rfl
    change 0 < quadratic (Matrix.fromBlocks P₀ 0 0 PF) w
    rw [inner_fromBlocks]
    dsimp only
    rw [hx, hz, map_zero, inner_zero_right, inner_zero_left]
    simpa [quadratic] using hv
  let b := ‖toCLM H‖ + ‖toCLM H.transpose‖
  let q := b ^ 2 / (2 * α)
  let L := ‖toCLM G‖ + q + 1
  have hq : 2 * α * q = b ^ 2 := by
    dsimp [q]
    field_simp
  have hL : 0 < L := by dsimp [L, q]; positivity
  refine ⟨L⁻¹, inv_pos.mpr hL, ?_⟩
  intro ε hε
  obtain ⟨hεpos, hεle⟩ := hε
  let J := Matrix.fromBlocks A (ε⁻¹ • B_m1 + B_0) C (ε⁻¹ • F + D_0)
  let Jtilde := Matrix.fromBlocks Jsmall E₁₂ C (ε⁻¹ • F + E₂₂)
  -- The identity R * F = B_m1 cancels the singular upper-right block.
  have hshear : T * J * Tinv = Jtilde := by
    simp only [T, J, Tinv, Jtilde, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, Matrix.fromBlocks_inj]
    refine ⟨by simp [Jsmall, sub_eq_add_neg, Matrix.neg_mul], ?_, trivial, ?_⟩
    · simp only [Jsmall, E₁₂, sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_smul,
        hRF, smul_neg]
      abel
    · dsimp [E₂₂]
      abel
  have hfast :
      (ε⁻¹ • F + E₂₂).transpose * PF + PF * (ε⁻¹ • F + E₂₂) =
        ε⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + G := by
    have he :
        (ε⁻¹ • F + E₂₂).transpose * PF + PF * (ε⁻¹ • F + E₂₂) =
          ε⁻¹ • (F.transpose * PF + PF * F) + G := by
      simp only [G, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_add]
      abel
    rw [he, hF]
  have hderivative :
      Jtilde.transpose * P + P * Jtilde =
        Matrix.fromBlocks (Jsmall.transpose * P₀ + P₀ * Jsmall) H H.transpose
          (ε⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + G) := by
    simp only [Jtilde, P, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.fromBlocks_inj, hfast]
    simp [H, Matrix.transpose_mul, hP₀, hPF, add_comm]
  have htilde : IsLyapunovWitness Jtilde P := by
    let β := min (α / 2) 1
    have hβ : 0 < β := lt_min (by positivity) zero_lt_one
    refine ⟨hsymm, ⟨β, hβ, ?_⟩, hpos⟩
    intro y
    let x : EuclideanSpace ℝ ι_s := WithLp.toLp 2 (y.ofLp ∘ Sum.inl)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (y.ofLp ∘ Sum.inr)
    change β * ‖y‖ ^ 2 ≤ quadratic _ y
    rw [hderivative, inner_fromBlocks, norm_sq_sum]
    change β * (‖x‖ ^ 2 + ‖z‖ ^ 2) ≤
      (quadratic (Jsmall.transpose * P₀ + P₀ * Jsmall) x + inner ℝ x (toCLM H z)) +
        (inner ℝ z (toCLM H.transpose x) +
          quadratic (ε⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + G) z)
    have hfastform :
        quadratic (ε⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + G) z =
          ε⁻¹ * ‖z‖ ^ 2 + quadratic G z := by
      unfold quadratic
      rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        inner_add_right, real_inner_smul_right]
      simp
    rw [hfastform]
    have hG : -(‖toCLM G‖ * ‖z‖ ^ 2) ≤ quadratic G z := by
      simpa only [toCLM_eq_toEuclideanCLM, pow_two, mul_assoc] using inner_toCLM_lower G z z
    have hcross : -(b * ‖x‖ * ‖z‖) ≤
        inner ℝ x (toCLM H z) + inner ℝ z (toCLM H.transpose x) := by
      dsimp [b]
      linarith only [inner_toCLM_lower H x z, inner_toCLM_lower H.transpose z x]
    -- Absorb the mixed term into half of the slow coercivity and the fast bound.
    have hyoung : b * ‖x‖ * ‖z‖ ≤ α / 2 * ‖x‖ ^ 2 + q * ‖z‖ ^ 2 := by
      apply le_of_mul_le_mul_left (a := 2 * α) _ (by positivity)
      nlinarith only [sq_nonneg (α * ‖x‖ - b * ‖z‖),
        congrArg (fun t : ℝ => t * ‖z‖ ^ 2) hq]
    have hfastbound : L ≤ ε⁻¹ := by
      simpa using (inv_anti₀ hεpos hεle)
    have hfastbound' := mul_le_mul_of_nonneg_right hfastbound (sq_nonneg ‖z‖)
    change (‖toCLM G‖ + q + 1) * ‖z‖ ^ 2 ≤ ε⁻¹ * ‖z‖ ^ 2 at hfastbound'
    have hβx := mul_le_mul_of_nonneg_right (min_le_left (α / 2) 1) (sq_nonneg ‖x‖)
    have hβz := mul_le_mul_of_nonneg_right (min_le_right (α / 2) 1) (sq_nonneg ‖z‖)
    linarith only [hslow x, hcross, hG, hyoung, hfastbound', hβx, hβz]
  obtain ⟨hTTinv, hTinvT⟩ := hinverse
  have hback : Tinv * Jtilde * T = J := by
    rw [← hshear]
    calc
      Tinv * (T * J * Tinv) * T = (Tinv * T) * J * (Tinv * T) := by noncomm_ring
      _ = J := by simp [hTinvT]
  refine ⟨T.transpose * P * T, ?_⟩
  change IsLyapunovWitness J _
  rw [← hback]
  exact isLyapunovWitness_conj hTinvT hTTinv htilde

private def baseJInt : Matrix (Fin 5) (Fin 5) ℤ :=
    !![-24000, 0, 240100, 240000, 1000;
      0, -201, 201500, 201100, 0;
      24000, 0, -240600, -240000, 0;
      0, 201, -201000, -221100, 0;
      -1100, -1100, -1100, -1100, -2200]

private def basePInt : Matrix (Fin 5) (Fin 5) ℤ :=
    !![696852352356332200444452783205399252831200, 32262139642502726835461349316118851043520,
       706084023359293993867755784370799618246000, 18960627811207781893843449762366748643520,
       182285539161783073171250067979075169654400;
       32262139642502726835461349316118851043520, 20588593792828258709575192075292937160812,
       39768759357670288639038077192479490539530, 10723853499751047441406782314071902520812,
       -20935294356391073759817094140574101180000;
       706084023359293993867755784370799618246000, 39768759357670288639038077192479490539530,
       717375520135884582209451486791407659188275, 23541951768503107008075074180231253939530,
       173318689073613125933019814801649780636400;
       18960627811207781893843449762366748643520, 10723853499751047441406782314071902520812,
       23541951768503107008075074180231253939530, 4732903952150077615728009377258533160812,
       -9492623422223826779132512211008581180000;
       182285539161783073171250067979075169654400, -20935294356391073759817094140574101180000,
       173318689073613125933019814801649780636400, -9492623422223826779132512211008581180000,
       73290694622118823409251415812022311963200]

private def basePDenom : ℕ := 210460109931216616708969531926260833353600

private abbrev castBaseMatrix : Matrix (Fin 5) (Fin 5) ℤ →+* Matrix (Fin 5) (Fin 5) ℝ :=
  (Int.castRingHom ℝ).mapMatrix

private def baseJFin : Matrix (Fin 5) (Fin 5) ℝ := (1 / 200 : ℝ) • castBaseMatrix baseJInt

private def basePFin : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / (basePDenom : ℝ)) • castBaseMatrix basePInt

private abbrev baseIndex : Fin 2 ⊕ Fin 3 ≃ Fin 5 := finSumFinEquiv

/-- The reduced Jacobian of the `(1, 1, 0)` base case, in order `(x₀, x₁, c₀, c₁, c₂)`. -/
def baseJ0 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ :=
  baseJFin.submatrix baseIndex baseIndex

/-- The exact symmetric Lyapunov certificate of the base Jacobian. -/
def baseP0 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ :=
  basePFin.submatrix baseIndex baseIndex

private theorem basePFin_transpose : basePFin.transpose = basePFin := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem baseInt_lyapunov_eq :
    baseJInt.transpose * basePInt + basePInt * baseJInt =
      (200 * (basePDenom : ℤ)) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide +kernel

private theorem baseFin_lyapunov_eq :
    baseJFin.transpose * basePFin + basePFin * baseJFin = 1 := by
  have hc := congrArg castBaseMatrix baseInt_lyapunov_eq
  rw [map_add, map_mul, map_mul] at hc
  have hcast :
      castBaseMatrix ((200 * (basePDenom : ℤ)) • (1 : Matrix (Fin 5) (Fin 5) ℤ)) =
        (200 * (basePDenom : ℝ)) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
    ext i j
    change ((((200 * (basePDenom : ℤ)) • (1 : Matrix (Fin 5) (Fin 5) ℤ)) i j : ℤ) : ℝ) =
      (((200 * (basePDenom : ℝ)) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) i j)
    by_cases h : i = j <;> simp [h]
  rw [hcast] at hc
  change (castBaseMatrix baseJInt).transpose * castBaseMatrix basePInt +
    castBaseMatrix basePInt * (castBaseMatrix baseJInt) =
      (200 * (basePDenom : ℝ)) • (1 : Matrix (Fin 5) (Fin 5) ℝ) at hc
  simp only [baseJFin, basePFin, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm (1 / (basePDenom : ℝ)) (1 / 200)]
  rw [← smul_add, hc, smul_smul]
  norm_num [basePDenom]

theorem base_m3_isLyapunovWitness : IsLyapunovWitness baseJ0 baseP0 := by
  have hsymm : baseP0.transpose = baseP0 := by
    change basePFin.transpose.submatrix baseIndex baseIndex = _
    rw [basePFin_transpose]
    rfl
  have hderivative : baseJ0.transpose * baseP0 + baseP0 * baseJ0 = 1 := by
    change (baseJFin.transpose.submatrix baseIndex baseIndex) * baseP0 +
      baseP0 * baseJ0 = 1
    unfold baseP0 baseJ0
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    change (baseJFin.transpose * basePFin + basePFin * baseJFin).submatrix
      baseIndex baseIndex = 1
    rw [baseFin_lyapunov_eq, Matrix.submatrix_one_equiv]
  refine ⟨hsymm, ⟨1, zero_lt_one, ?_⟩, ?_⟩
  · intro y
    change 1 * ‖y‖ ^ 2 ≤ quadratic _ y
    rw [hderivative, quadratic_one, one_mul]
  · let i : Fin 2 ⊕ Fin 3 := Sum.inl 0
    let v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 3) := WithLp.toLp 2 (Pi.single i 1)
    refine ⟨v, ?_⟩
    have hv : quadratic baseP0 v = baseP0 i i := by
      simp [quadratic, ← toCLM_eq_toEuclideanCLM, inner_toCLM, v, Matrix.mulVec_single,
        single_dotProduct]
    change 0 < quadratic baseP0 v
    rw [hv]
    change 0 < basePFin 0 0
    norm_num [basePFin, basePDenom, castBaseMatrix, basePInt]

end Conjectures.EnzymeCRNT.MatrixLifting
