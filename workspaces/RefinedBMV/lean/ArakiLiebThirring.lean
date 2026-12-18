import Foundation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV

open Matrix NormedSpace Filter
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
variable {d n m : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

def ConjectureL (d n m : ℕ) : Prop :=
  ∀ α β : Matrix (Fin d) (Fin d) ℂ,
    α.IsHermitian → β.IsHermitian →
    ((exp ((n : ℂ) • α + (m : ℂ) • β)).trace).re ≤
      (wordAvg n m (exp α) (exp β)).re

theorem conjectureL_symm (h : ConjectureL d n m) : ConjectureL d m n := by
  intro α β hα hβ
  rw [add_comm, wordAvg_symm]
  exact h β α hβ hα

/-- Construct Schur's orthonormal triangularizing basis by compressing to the
orthogonal complement of one eigenvector. -/
private theorem schur_basis (k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hk : Module.finrank ℂ E = k)
    (T : E →ₗ[ℂ] E) : ∃ b : OrthonormalBasis (Fin k) ℂ E,
      ∀ i j, j < i → inner ℂ (b i) (T (b j)) = 0 := by
  classical
  induction k generalizing E with
  | zero => exact ⟨(stdOrthonormalBasis ℂ E).reindex (finCongr hk), fun i => Fin.elim0 i⟩
  | succ k ih =>
    let : Fact (Module.finrank ℂ E = k + 1) := ⟨hk⟩
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hk]; omega)
    obtain ⟨mu, hmu⟩ := Module.End.exists_eigenvalue T
    obtain ⟨x, hx, hx0⟩ := hmu.exists_hasEigenvector
    let v := ((‖x‖ : ℂ)⁻¹) • x
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, norm_ne_zero_iff.mpr hx0]
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv
    have hTv : T v = mu • v := by
      rw [show T v = (‖x‖ : ℂ)⁻¹ • T x from T.map_smul _ _, Module.End.mem_eigenspace_iff.mp hx,
        smul_comm]
    let W := (Submodule.span ℂ {v})ᗮ
    let S := W.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ W.subtype
    obtain ⟨b, hb⟩ := ih (E := W) (Submodule.finrank_orthogonal_span_singleton hv0) S
    let c := Matrix.vecCons v (fun i => (b i : E))
    have hc : Orthonormal ℂ c := by
      apply orthonormal_vecCons_iff.mpr
      exact ⟨hv, fun i => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property,
        W.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal⟩
    have hd : Fintype.card (Fin (k + 1)) = Module.finrank ℂ E := by simp [hk]
    let B := basisOfLinearIndependentOfCardEqFinrank hc.linearIndependent hd
    have hB : ⇑B = c := coe_basisOfLinearIndependentOfCardEqFinrank ..
    let b' := B.toOrthonormalBasis (hB ▸ hc)
    have hb' : ⇑b' = c := by simp [b', hB]
    refine ⟨b', fun i j hij => ?_⟩
    rw [hb']
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show i ≠ 0 from ne_bot_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij))
    refine Fin.cases ?_ (fun j hj => ?_) j hij
    · intro _
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_succ, hTv, inner_smul_right]
      rw [inner_eq_zero_symm.mpr (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (b i).property), mul_zero]
    · simpa only [c, Matrix.cons_val_succ, S, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
        hb i j (Fin.succ_lt_succ_iff.mp hj)

private theorem triangular_pow_diag (Z : Mat) (hZ : Z.BlockTriangular id)
    (p : ℕ) (i : Fin d) : (Z ^ p) i i = Z i i ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hj | hj
      · rw [show (Z ^ p) i j = 0 from hZ.pow p hj, zero_mul]
      · rw [show Z j i = 0 from hZ hj, mul_zero]
    · simp

private theorem unitary_diag_entry (U : Matrix.unitaryGroup (Fin d) ℂ)
    (a : Fin d → ℝ) (i : Fin d) :
    ((Unitary.conjStarAlgAut ℂ _ U (diagonal (Complex.ofReal ∘ a))) i i).re =
      ∑ j, ‖(U : Mat) i j‖ ^ 2 * a j := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Complex.re_sum]
  simp only [Matrix.mul_diagonal, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Scalar Jensen with the squared moduli of a row of the eigenvector unitary as weights. -/
private theorem psd_diag_pow (A : Mat) (hA : A.PosSemidef) (r : ℕ) (i : Fin d) :
    (A i i).re ^ r ≤ ((A ^ r) i i).re := by
  let U := hA.1.eigenvectorUnitary
  let a := hA.1.eigenvalues
  let e := Unitary.conjStarAlgAut ℂ _ U
  have h : A = e (diagonal (Complex.ofReal ∘ a)) := hA.1.spectral_theorem
  have hw := unitary_diag_entry U (fun _ => 1) i
  simp only [Function.comp_def, Complex.ofReal_one, Matrix.diagonal_one, map_one,
    Matrix.one_apply_eq, Complex.one_re, mul_one] at hw
  rw [h, ← map_pow, Matrix.diagonal_pow]
  have hh : (Complex.ofReal ∘ a) ^ r = Complex.ofReal ∘ (fun j => a j ^ r) := by
    funext j; simp
  rw [hh, unitary_diag_entry U a, unitary_diag_entry U]
  exact Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun j _ => sq_nonneg _) hw.symm
    (fun j _ => hA.eigenvalues_nonneg j) _

/-- In a Schur basis the trace of a power depends only on the diagonal. Each squared
diagonal entry is bounded by the squared norm of its column. -/
private theorem triangular_trace_bound (Z : Mat) (hZ : Z.BlockTriangular id) (r : ℕ) :
    ((Z ^ (2 * r)).trace).re ≤ (((Zᴴ * Z) ^ r).trace).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [triangular_pow_diag Z hZ]
  have hi : ‖Z i i‖ ^ 2 ≤ ((Zᴴ * Z) i i).re := by
    simp only [Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact Finset.single_le_sum (f := fun j => ‖Z j i‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  calc
    _ ≤ ‖Z i i ^ (2 * r)‖ := Complex.re_le_norm _
    _ = (‖Z i i‖ ^ 2) ^ r := by rw [norm_pow, pow_mul]
    _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) hi r).trans
      (psd_diag_pow _ (Matrix.posSemidef_conjTranspose_mul_self _) r i)

private theorem trace_bound (Z : Mat) (r : ℕ) :
    ((Z ^ (2 * r)).trace).re ≤ (((Zᴴ * Z) ^ r).trace).re := by
  let c := EuclideanSpace.basisFun (Fin d) ℂ
  let e := LinearMap.toMatrixOrthonormal c
  let T := e.symm Z
  obtain ⟨b, hb⟩ := schur_basis d (by simp) T
  let g := LinearMap.toMatrixOrthonormal b
  have htr (S) : (e S).trace = (g S).trace :=
    (LinearMap.trace_eq_matrix_trace ℂ c.toBasis S).symm.trans
      (LinearMap.trace_eq_matrix_trace ℂ b.toBasis S)
  have htri : (g T).BlockTriangular id := fun i j hj => by
    rw [LinearMap.toMatrixOrthonormal_apply_apply]; exact hb i j hj
  have h := triangular_trace_bound (g T) htri r
  change _ ≤ (((star (g T) * g T) ^ r).trace).re at h
  rw [← map_pow g, ← map_star g, ← map_mul g, ← map_pow g, ← htr, ← htr] at h
  simpa only [map_pow, map_mul, map_star, T, StarAlgEquiv.apply_symm_apply, Matrix.star_eq_conjTranspose] using h

private theorem trace_cyclic_pow (A B : Mat) (r : ℕ) (hr : 1 ≤ r) :
    ((A * B) ^ r).trace = ((B * A) ^ r).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [pow_succ, ← mul_assoc, mul_pow_mul, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']

theorem trace_pow_two_mul_le {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (r : ℕ) (hr : 1 ≤ r) :
    (((X * Y) ^ (2 * r)).trace).re ≤ (((X ^ 2 * Y ^ 2) ^ r).trace).re := by
  have h := trace_bound (X * Y) r
  rw [Matrix.conjTranspose_mul, hX.1.eq, hY.1.eq, mul_assoc, ← mul_assoc X X Y, ← sq,
    trace_cyclic_pow Y _ r hr, mul_assoc, ← sq] at h
  exact h

open scoped Topology Matrix.Norms.L2Operator

/-- The local inverse of the exponential at zero linearizes one Lie–Trotter
step. Its derivative at the identity is the identity map. -/
theorem lie_trotter (H K : Mat) :
    Tendsto (fun N : ℕ => (exp (((N : ℂ)⁻¹) • H) * exp (((N : ℂ)⁻¹) • K)) ^ N)
      atTop (𝓝 (exp (H + K))) := by
  let I := ContinuousLinearEquiv.refl ℂ Mat
  have he : HasStrictFDerivAt (exp : Mat → Mat) (I : Mat →L[ℂ] Mat) 0 :=
    hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp I 0
  let F := fun z : ℂ => exp (z • H) * exp (z • K)
  have hF : HasDerivAt F (H + K) 0 := by
    simpa [F, Pi.mul_def] using (hasDerivAt_exp_smul_const H (0 : ℂ)).mul
      (hasDerivAt_exp_smul_const K (0 : ℂ))
  have h0 : F 0 = exp (0 : Mat) := by simp [F]
  have hL : HasFDerivAt L (I.symm : Mat →L[ℂ] Mat) (F 0) := h0 ▸ he.to_localInverse.hasFDerivAt
  have hLF : HasDerivAt (L ∘ F) (H + K) 0 := hL.comp_hasDerivAt 0 hF
  have hL0 : L (F 0) = 0 := h0 ▸ he.localInverse_apply_image
  have hseq : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).ofReal
  have hne : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hseq, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    simpa using (Nat.cast_ne_zero.mpr hN.ne' : (N : ℂ) ≠ 0)
  have hscaled : Tendsto (fun N : ℕ => (N : ℂ) • L (F (N : ℂ)⁻¹)) atTop (𝓝 (H + K)) := by
    simpa [Function.comp_def, hL0] using hLF.tendsto_slope_zero.comp hne
  have hinv : ∀ᶠ N : ℕ in atTop, exp (L (F (N : ℂ)⁻¹)) = F (N : ℂ)⁻¹ :=
    (h0 ▸ hF.continuousAt.tendsto.comp hseq).eventually he.eventually_right_inverse
  apply ((exp_analytic (𝕂 := ℂ) (H + K)).continuousAt.tendsto.comp hscaled).congr'
  filter_upwards [hinv] with N hN
  change exp ((N : ℂ) • L (F (N : ℂ)⁻¹)) = (F (N : ℂ)⁻¹) ^ N
  rw [Nat.cast_smul_eq_nsmul ℂ, Matrix.exp_nsmul, hN]

private theorem exp_smul_nat_inv_psd (H : Mat) (hH : H.IsHermitian) (k : ℕ) :
    (exp (((k : ℂ)⁻¹) • H)).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp
    (IsSelfAdjoint.exp_nonneg (hH.smul (show IsSelfAdjoint ((k : ℂ)⁻¹) by
      simp [IsSelfAdjoint])))

theorem trace_exp_add_le_trace_pow {d : ℕ} (H K : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (m : ℕ) (hm : 1 ≤ m) :
    ((exp (H + K)).trace).re ≤
      (((exp (((m : ℂ)⁻¹) • H) * exp (((m : ℂ)⁻¹) • K)) ^ m).trace).re := by
  let f (n : ℕ) := ((exp (((n : ℂ)⁻¹) • H) * exp (((n : ℂ)⁻¹) • K)) ^ n).trace.re
  have step (n : ℕ) (hn : 1 ≤ n) : f (2 * n) ≤ f n := by
    have sqr (A : Matrix (Fin d) (Fin d) ℂ) :
        exp ((((2 * n : ℕ) : ℂ)⁻¹) • A) ^ 2 = exp (((n : ℂ)⁻¹) • A) := by
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 2
      push_cast
      field_simp
    exact (trace_pow_two_mul_le _ _ (exp_smul_nat_inv_psd H hH (2 * n))
      (exp_smul_nat_inv_psd K hK (2 * n)) n hn).trans_eq (by rw [sqr, sqr])
  have bound (k : ℕ) : f (2 ^ k * m) ≤ f m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (step _ (Nat.mul_pos (by positivity) hm)).trans ih
  have hlim := (lie_trotter H K).comp (show Tendsto (fun k : ℕ => 2 ^ k * m) atTop atTop from
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right (2 ^ k) hm)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))))
  exact le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (continuous_id.matrix_trace.continuousAt.tendsto.comp hlim)) (.of_forall bound)

private theorem exp_smul_eq_rpow (A : Mat) (hA : A.IsHermitian) (s : ℝ) :
    exp (s • A) = (exp A) ^ s := by
  have ha : IsSelfAdjoint A := hA
  have hs : IsSelfAdjoint (s • A) := hA.smul (IsSelfAdjoint.all _)
  rw [← CFC.real_exp_eq_normedSpace_exp hs, ← cfc_comp_const_mul s Real.exp A,
    ← CFC.real_exp_eq_normedSpace_exp ha, CFC.cfc_rpow (fun x _ => Real.exp_pos x)]
  congr 1
  funext x
  rw [mul_comm, Real.exp_mul]

theorem conjectureE_implies_conjectureL {d n m : ℕ} (hm : 1 ≤ m)
    (hE : ConjectureE d n m) : ConjectureL d n m := by
  intro α β hα hβ
  have h := trace_exp_add_le_trace_pow ((n : ℂ) • α) ((m : ℂ) • β)
    (hα.smul (by simp [IsSelfAdjoint])) (hβ.smul (by simp [IsSelfAdjoint])) m hm
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : ((m : ℂ)⁻¹ * n) • α = ((n : ℝ) / m) • α := by
    rw [← algebraMap_smul ℂ ((n : ℝ) / m) α]
    congr 1
    simp [div_eq_inv_mul]
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hm', one_smul, hn, exp_smul_eq_rpow α hα] at h
  exact h.trans (hE (exp α) (exp β) (Matrix.nonneg_iff_posSemidef.mp
    (IsSelfAdjoint.exp_nonneg (show IsSelfAdjoint α from hα)))
    (Matrix.nonneg_iff_posSemidef.mp
    (IsSelfAdjoint.exp_nonneg (show IsSelfAdjoint β from hβ))))

end
end RefinedBMV
