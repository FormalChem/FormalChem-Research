module

public import FormalChemResearch.CoupledCluster.Incidence.Orientation

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.Incidence
open MvPolynomial Matrix
open CCSD (krullDim krullDim_mono)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

/-- Standard `4 × 5` rank-`r` matrix `diag(1, …, 1, 0, …)`. -/
def stdMat45 (r : ℕ) : Matrix (Fin 4) (Fin 5) ℂ :=
  Matrix.of (fun i j => if i.val = j.val ∧ i.val < r then (1 : ℂ) else 0)

/-- Elementary `GL_4 × GL_5` equivalence normal form for any `4 × 5` complex matrix `A`. -/
theorem exists_rect45_normal_form (A : Matrix (Fin 4) (Fin 5) ℂ) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ) (r : ℕ),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ r ≤ 4 ∧ Pᵀ * A * Q = stdMat45 r := by
  classical
  let K := LinearMap.ker A.mulVecLin
  let R := LinearMap.range A.mulVecLin
  let r := A.rank
  have hr4 : r ≤ 4 := by simpa using Matrix.rank_le_card_height A
  have hr5 : r ≤ 5 := by omega
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl K
  have hrank_ker : r + Module.finrank ℂ K = 5 := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h
  have hdimK : Module.finrank ℂ K = 5 - r := by omega
  have hdimW : Module.finrank ℂ W = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    rw [Module.finrank_pi, Fintype.card_fin] at h
    omega
  let bW : Module.Basis (Fin r) ℂ W := Module.finBasisOfFinrankEq ℂ W hdimW
  let bK : Module.Basis (Fin (5 - r)) ℂ K := Module.finBasisOfFinrankEq ℂ K hdimK
  let Q : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j =>
    if h : j.val < r then (bW ⟨j.val, h⟩).val i else (bK ⟨j.val - r, by omega⟩).val i
  have hQ_det : Q.det ≠ 0 := by
    have hinj : Function.Injective Q.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let vW : W := ∑ j : Fin r, c ⟨j.val, by omega⟩ • bW j
      let vK : K := ∑ j : Fin (5 - r), c ⟨r + j.val, by omega⟩ • bK j
      have hsum : vW.val + vK.val = 0 := by
        funext i
        have hi := congrFun hc i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply] at hi
        have hsplit : ∑ j : Fin 5,
            (if h : j.val < r then (bW ⟨j.val, h⟩).val i else (bK ⟨j.val - r, by omega⟩).val i) * c j =
            (∑ j : Fin r, c ⟨j.val, by omega⟩ * (bW j).val i) +
            (∑ j : Fin (5 - r), c ⟨r + j.val, by omega⟩ * (bK j).val i) := by
          let e : Fin r ⊕ Fin (5 - r) ≃ Fin 5 :=
            { toFun := fun x => match x with
                | Sum.inl j => ⟨j.val, by omega⟩
                | Sum.inr j => ⟨r + j.val, by omega⟩
              invFun := fun j => if h : j.val < r then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - r, by omega⟩
              left_inv := fun x => by
                cases x with
                | inl j => simp [j.isLt]
                | inr j =>
                  have h : ¬ r + j.val < r := by omega
                  simp only [dite_eq_right h]
                  congr 1; exact Fin.ext (by dsimp only; omega)
              right_inv := fun j => by
                by_cases h : j.val < r
                · simp [h]
                · simp only [dite_eq_right h]; exact Fin.ext (by dsimp only; omega) }
          rw [← e.sum_comp, Fintype.sum_sum_type]
          congr 1
          · apply Finset.sum_congr rfl; intro j _
            simp only [e, Equiv.coe_fn_mk, j.isLt, dite_true, mul_comm]
          · apply Finset.sum_congr rfl; intro j _
            have hge : ¬ r + j.val < r := by omega
            simp only [e, Equiv.coe_fn_mk, dite_eq_right hge]
            have hsub : (⟨r + j.val - r, by omega⟩ : Fin (5 - r)) = j := Fin.ext (by dsimp only; omega)
            rw [hsub, mul_comm]
        rw [hsplit] at hi
        simpa [vW, vK, Finset.sum_apply, Submodule.coe_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
      have hvW0 : vW = 0 := by
        have hmem : vW.val ∈ K := by
          have : vW.val = -vK.val := eq_neg_of_add_eq_zero_left hsum
          rw [this]; exact K.neg_mem vK.property
        have hbot : vW.val ∈ K ⊓ W := ⟨hmem, vW.property⟩
        rw [hW.inf_eq_bot] at hbot
        exact Subtype.ext (by simpa using hbot)
      have hvK0 : vK = 0 := Subtype.ext (by
        have : vW.val = 0 := congrArg Subtype.val hvW0
        rw [this, zero_add] at hsum; exact hsum)
      funext j
      by_cases hj : j.val < r
      · have h0 := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hvW0 ⟨j.val, hj⟩
        simpa using h0
      · have h0 := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hvK0 ⟨j.val - r, by omega⟩
        have heq : (⟨r + (j.val - r), by omega⟩ : Fin 5) = j := Fin.ext (by dsimp only; omega)
        rwa [heq] at h0
    have hbij : Function.Bijective Q.mulVecLin := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eQ := LinearEquiv.ofBijective Q.mulVecLin hbij
    let Qinv : Matrix (Fin 5) (Fin 5) ℂ := eQ.symm.toLinearMap.toMatrix'
    have hmul1 : Q * Qinv = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      simp only [Qinv, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact eQ.apply_symm_apply v
    intro h0
    have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl R
  have hdimU' : Module.finrank ℂ U' = 4 - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hU'
    rw [Module.finrank_pi, Fintype.card_fin] at h
    change r + Module.finrank ℂ U' = 4 at h
    omega
  let bU' : Module.Basis (Fin (4 - r)) ℂ U' := Module.finBasisOfFinrankEq ℂ U' hdimU'
  let P₀ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j =>
    if h : j.val < r then (A *ᵥ (bW ⟨j.val, h⟩).val) i else (bU' ⟨j.val - r, by omega⟩).val i
  have hP₀_det : P₀.det ≠ 0 := by
    have hinj : Function.Injective P₀.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let vW : W := ∑ j : Fin r, c ⟨j.val, by omega⟩ • bW j
      let vR : Point 4 := A *ᵥ vW.val
      let vU : U' := ∑ j : Fin (4 - r), c ⟨r + j.val, by omega⟩ • bU' j
      have hvR_mem : vR ∈ R := ⟨vW.val, rfl⟩
      have hsum : vR + vU.val = 0 := by
        funext i
        have hi := congrFun hc i
        change ∑ j : Fin 4, P₀ i j * c j = 0 at hi
        simp only [P₀, Matrix.of_apply] at hi
        have hsplit : ∑ j : Fin 4,
            (if h : j.val < r then (A *ᵥ (bW ⟨j.val, h⟩).val) i else (bU' ⟨j.val - r, by omega⟩).val i) * c j =
            (∑ j : Fin r, c ⟨j.val, by omega⟩ * (A *ᵥ (bW j).val) i) +
            (∑ j : Fin (4 - r), c ⟨r + j.val, by omega⟩ * (bU' j).val i) := by
          let e : Fin r ⊕ Fin (4 - r) ≃ Fin 4 :=
            { toFun := fun x => match x with
                | Sum.inl j => ⟨j.val, by omega⟩
                | Sum.inr j => ⟨r + j.val, by omega⟩
              invFun := fun j => if h : j.val < r then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - r, by omega⟩
              left_inv := fun x => by
                cases x with
                | inl j => simp [j.isLt]
                | inr j =>
                  have h : ¬ r + j.val < r := by omega
                  simp only [dite_eq_right h]
                  congr 1; exact Fin.ext (by dsimp only; omega)
              right_inv := fun j => by
                by_cases h : j.val < r
                · simp [h]
                · simp only [dite_eq_right h]; exact Fin.ext (by dsimp only; omega) }
          rw [← e.sum_comp, Fintype.sum_sum_type]
          congr 1
          · apply Finset.sum_congr rfl; intro j _
            simp only [e, Equiv.coe_fn_mk, j.isLt, dite_true, mul_comm]
          · apply Finset.sum_congr rfl; intro j _
            have hge : ¬ r + j.val < r := by omega
            simp only [e, Equiv.coe_fn_mk, dite_eq_right hge]
            have hsub : (⟨r + j.val - r, by omega⟩ : Fin (4 - r)) = j := Fin.ext (by dsimp only; omega)
            rw [hsub, mul_comm]
        rw [hsplit] at hi
        have hvRi : vR i = ∑ j : Fin r, c ⟨j.val, by omega⟩ * (A *ᵥ (bW j).val) i := by
          have : A.mulVecLin vW.val = ∑ j : Fin r, c ⟨j.val, by omega⟩ • A.mulVecLin (bW j).val := by
            simp only [vW, Submodule.coe_sum, map_sum, SetLike.val_smul, map_smul]
          simpa [vR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun this i
        change vR i + vU.val i = 0
        rw [hvRi]
        simpa [vU, Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, smul_eq_mul] using hi
      have hvR0 : vR = 0 := by
        have hmem : vR ∈ U' := by
          have : vR = -vU.val := eq_neg_of_add_eq_zero_left hsum
          rw [this]; exact U'.neg_mem vU.property
        have hbot : vR ∈ R ⊓ U' := ⟨hvR_mem, hmem⟩
        rw [hU'.inf_eq_bot] at hbot
        simpa using hbot
      have hvW0 : vW = 0 := by
        have hmemK : vW.val ∈ K := hvR0
        have hbot : vW.val ∈ K ⊓ W := ⟨hmemK, vW.property⟩
        rw [hW.inf_eq_bot] at hbot
        exact Subtype.ext (by simpa using hbot)
      have hvU0 : vU = 0 := Subtype.ext (by rw [hvR0, zero_add] at hsum; exact hsum)
      funext j
      by_cases hj : j.val < r
      · have h0 := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hvW0 ⟨j.val, hj⟩
        simpa using h0
      · have h0 := Fintype.linearIndependent_iff.mp bU'.linearIndependent _ hvU0 ⟨j.val - r, by omega⟩
        have heq : (⟨r + (j.val - r), by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
        rwa [heq] at h0
    have hbij : Function.Bijective P₀.mulVecLin := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eP := LinearEquiv.ofBijective P₀.mulVecLin hbij
    let Pinv : Matrix (Fin 4) (Fin 4) ℂ := eP.symm.toLinearMap.toMatrix'
    have hmul1 : P₀ * Pinv = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      simp only [Pinv, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact eP.apply_symm_apply v
    intro h0
    have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hAQ : A * Q = P₀ * stdMat45 r := by
    ext i j
    simp only [Matrix.mul_apply, Q, P₀, stdMat45, Matrix.of_apply]
    by_cases hj : j.val < r
    · simp only [dite_eq_left hj]
      have hcol : ∑ x : Fin 5, A i x * (bW ⟨j.val, hj⟩).val x = (A *ᵥ (bW ⟨j.val, hj⟩).val) i := rfl
      rw [hcol]
      let j4 : Fin 4 := ⟨j.val, by omega⟩
      rw [Finset.sum_eq_single j4]
      · simp [j4, hj]
      · intro k _ hk
        have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [dite_eq_right hj]
      have hker0 : ∑ x : Fin 5, A i x * (bK ⟨j.val - r, by omega⟩).val x = 0 :=
        congrFun (bK ⟨j.val - r, by omega⟩).property i
      rw [hker0]
      symm
      apply Finset.sum_eq_zero; intro k _
      have hnot : ¬ (k.val = j.val ∧ k.val < r) := by omega
      simp [hnot]
  let P : Matrix (Fin 4) (Fin 4) ℂ := (P₀⁻¹)ᵀ
  have hP_det : P.det ≠ 0 := by
    rw [show P.det = (P₀⁻¹).det from Matrix.det_transpose _]
    have hmul : P₀ * P₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP₀_det)
    intro h0
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  refine ⟨P, Q, r, hP_det, hQ_det, hr4, ?_⟩
  have hPT : Pᵀ = P₀⁻¹ := Matrix.transpose_transpose P₀⁻¹
  rw [hPT, Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP₀_det), Matrix.one_mul]

/-- Unpack `α : Point 20` as a `4 × 5` complex matrix. -/
def mat45 (α : Point 20) : Matrix (Fin 4) (Fin 5) ℂ :=
  Matrix.of fun i j => α ⟨5 * i.val + j.val, by omega⟩

/-- Crude `U * V` factorization bound: the rank-`r` locus in `ℂ^(4 × 5)` has Krull dimension `≤ 9 * r`. -/
theorem rect45_rank_krullDim_le (r : ℕ) (hr : r ≤ 4) :
    krullDim {α : Point 20 | ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ Pᵀ * mat45 α * Q = stdMat45 r} ≤ 9 * r := by
  let F : Fin 20 → Poly (9 * r) := fun m =>
    ∑ k : Fin r,
      X ⟨4 * k.val + m.val / 5, by have := k.isLt; have := m.isLt; omega⟩ *
      X ⟨4 * r + 5 * k.val + m.val % 5, by have := k.isLt; have := m.isLt; omega⟩
  have hsub : {α : Point 20 | ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ Pᵀ * mat45 α * Q = stdMat45 r} ⊆
      polyMap F '' (Set.univ : Set (Point (9 * r))) := by
    rintro α ⟨P, Q, hP, hQ, hcongr⟩
    have hPT_det : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
    have hA : mat45 α = Pᵀ⁻¹ * stdMat45 r * Q⁻¹ := by
      calc
        mat45 α = (Pᵀ⁻¹ * Pᵀ) * mat45 α * (Q * Q⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPT_det),
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), Matrix.one_mul, Matrix.mul_one]
        _ = Pᵀ⁻¹ * (Pᵀ * mat45 α * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Pᵀ⁻¹ * stdMat45 r * Q⁻¹ := by rw [hcongr]
    let t : Point (9 * r) := fun idx =>
      if h : idx.val < 4 * r then
        Pᵀ⁻¹ ⟨idx.val % 4, by omega⟩ ⟨idx.val / 4, by omega⟩
      else
        Q⁻¹ ⟨(idx.val - 4 * r) / 5, by omega⟩ ⟨(idx.val - 4 * r) % 5, by omega⟩
    refine ⟨t, Set.mem_univ _, ?_⟩
    funext m
    let i : Fin 4 := ⟨m.val / 5, by omega⟩
    let j : Fin 5 := ⟨m.val % 5, by omega⟩
    have hm_eq : mat45 α i j = α m := by
      simp only [mat45, Matrix.of_apply, i, j]
      exact congrArg α (Fin.ext (by dsimp only; omega))
    rw [← hm_eq, hA]
    simp only [polyMap, Function.comp_apply, F, map_sum, map_mul, aeval_X, Matrix.mul_apply, stdMat45, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcol : ∑ a : Fin 4, ∑ b : Fin 5,
        Pᵀ⁻¹ i a * (if a.val = b.val ∧ a.val < r then (1 : ℂ) else 0) * Q⁻¹ b j =
        ∑ k : Fin r, Pᵀ⁻¹ i ⟨k.val, by omega⟩ * Q⁻¹ ⟨k.val, by omega⟩ j := by
      let S_r : Finset (Fin 4) := Finset.univ.image (fun k : Fin r => (⟨k.val, by omega⟩ : Fin 4))
      rw [← Finset.sum_subset (Finset.subset_univ S_r)]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro k _
          let kb : Fin 5 := ⟨k.val, by omega⟩
          rw [Finset.sum_eq_single kb]
          · simp [kb, k.isLt]
          · intro b _ hbk
            have hne : k.val ≠ b.val := fun h => hbk (Fin.ext h.symm)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ b _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _
        have hge : ¬ a.val < r := by
          intro hlt
          exact ha (Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
    rw [hcol]
    apply Finset.sum_congr rfl; intro k _
    have hk1 : 4 * k.val + m.val / 5 < 4 * r := by have := k.isLt; have := m.isLt; omega
    have hk2 : ¬ (4 * r + 5 * k.val + m.val % 5 < 4 * r) := by omega
    simp only [t, dite_eq_left hk1, dite_eq_right hk2]
    have ha1 : (⟨(4 * k.val + m.val / 5) % 4, by omega⟩ : Fin 4) = i :=
      Fin.ext (by dsimp only [i]; have := m.isLt; omega)
    have ha2 : (⟨(4 * k.val + m.val / 5) / 4, by omega⟩ : Fin 4) = ⟨k.val, by omega⟩ :=
      Fin.ext (by dsimp only; have := m.isLt; omega)
    have hb1 : (⟨(4 * r + 5 * k.val + m.val % 5 - 4 * r) / 5, by omega⟩ : Fin 5) = ⟨k.val, by omega⟩ :=
      Fin.ext (by dsimp only; have := m.isLt; omega)
    have hb2 : (⟨(4 * r + 5 * k.val + m.val % 5 - 4 * r) % 5, by omega⟩ : Fin 5) = j :=
      Fin.ext (by dsimp only [j]; have := m.isLt; omega)
    rw [ha1, ha2, hb1, hb2]
  exact (krullDim_mono hsub).trans ((krullDim_poly_image_le Set.univ F).trans (krullDim_le_ambient (9 * r) Set.univ))

/-- The `GL_4 × GL_5`-equivariant trilinear form `Ψ(A, X, Y)` governing `Z(5,10)`. -/
def triForm510 (A : Matrix (Fin 4) (Fin 5) ℂ)
    (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ)
    (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5),
    (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
    A (σ 0) (τ 0) * Y (σ 1) (τ 1) (τ 2) * X (σ 2) (σ 3) (τ 3) (τ 4)

theorem triForm510_congr (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ)
    (A : Matrix (Fin 4) (Fin 5) ℂ)
    (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ)
    (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) :
    triForm510 (Pᵀ * A * Q)
      (fun i j k l => ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5,
        P a i * P b j * Q c k * Q d l * X a b c d)
      (fun i j k => ∑ a : Fin 4, ∑ b : Fin 5, ∑ c : Fin 5,
        P a i * Q b j * Q c k * Y a b c) =
    P.det * Q.det * triForm510 A X Y := by
  classical
  have hentry (a : Fin 4) (b : Fin 5) :
      (Pᵀ * A * Q) a b = ∑ x : Fin 4, ∑ y : Fin 5, P x a * Q y b * A x y := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  have hdet_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n → Fin n) :
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin n, M (idx k) (σ k)) =
      (Matrix.of fun k j => M (idx k) j).det := by
    rw [Matrix.det_apply', ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    apply Finset.sum_congr rfl; intro σ _
    simp only [Equiv.inv_apply, map_inv, Matrix.of_apply]
    have hsgn : ((Equiv.Perm.sign σ)⁻¹ : ℤˣ) = Equiv.Perm.sign σ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsgn]
    congr 1
    rw [← Equiv.prod_comp σ (fun k => M (idx k) (σ⁻¹ k))]
    apply Finset.prod_congr rfl; intro i _
    simp
  have hexp (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5)) :
      (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
      (Pᵀ * A * Q) (σ 0) (τ 0) *
      (∑ a : Fin 4, ∑ b : Fin 5, ∑ c : Fin 5, P a (σ 1) * Q b (τ 1) * Q c (τ 2) * Y a b c) *
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5,
        P a (σ 2) * P b (σ 3) * Q c (τ 3) * Q d (τ 4) * X a b c d) =
      ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
        A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
        ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
        ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)) := by
    let e4 : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
      { toFun := fun f => (f 0, f 1, f 2, f 3)
        invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
        left_inv := fun f => by funext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    let e5 : (Fin 5 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
      { toFun := fun g => (g 0, g 1, g 2, g 3, g 4)
        invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]
        left_inv := fun g => by funext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    rw [← e4.symm.sum_comp]
    simp_rw [← e5.symm.sum_comp]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_four, Fin.prod_univ_five, e4, e5,
      Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hentry]
    -- Expand LHS step by step in exact order `f0, f1, f2, f3, g0, g1, g2, g3, g4`
    have hA1 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (∑ f0 : Fin 4, ∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) =
        ∑ f0 : Fin 4, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) := Finset.mul_sum _ _ _
    rw [hA1, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro f0 _
    have hY1 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
        (∑ f1 : Fin 4, ∑ g1 : Fin 5, ∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) =
        ∑ f1 : Fin 4, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
          (∑ g1 : Fin 5, ∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) :=
      Finset.mul_sum _ _ _
    rw [hY1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro f1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f3 _
    have hG0 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) =
        ∑ g0 : Fin 5, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) := Finset.mul_sum _ _ _
    rw [hG0, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g0 _
    have hG1 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
        (∑ g1 : Fin 5, ∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) =
        ∑ g1 : Fin 5, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
          (∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) := Finset.mul_sum _ _ _
    rw [hG1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g1 _
    have hG2 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
        (∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) =
        ∑ g2 : Fin 5, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
          (P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) := Finset.mul_sum _ _ _
    rw [hG2, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g3 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g4 _
    ring
  unfold triForm510
  simp_rw [hexp]
  have hreord :
      (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5),
        ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
          A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
          ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
          ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k))) =
      ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
        A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
        (Matrix.of fun k j => P (f k) j).det *
        (Matrix.of fun k j => Q (g k) j).det := by
    calc
      (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5),
          ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
            A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
            ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
            ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)))
          = ∑ σ : Equiv.Perm (Fin 4), ∑ f : Fin 4 → Fin 4, ∑ τ : Equiv.Perm (Fin 5),
              ∑ g : Fin 5 → Fin 5,
                A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
                ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
                ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)) := by
            apply Finset.sum_congr rfl; intro σ _; rw [Finset.sum_comm]
      _ = ∑ f : Fin 4 → Fin 4, ∑ σ : Equiv.Perm (Fin 4), ∑ g : Fin 5 → Fin 5,
            ∑ τ : Equiv.Perm (Fin 5),
              A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
              ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
              ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro f _
            apply Finset.sum_congr rfl; intro σ _
            rw [Finset.sum_comm]
      _ = ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5, ∑ σ : Equiv.Perm (Fin 4),
            ∑ τ : Equiv.Perm (Fin 5),
              A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
              ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
              ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)) := by
            apply Finset.sum_congr rfl; intro f _; rw [Finset.sum_comm]
      _ = _ := by
            apply Finset.sum_congr rfl; intro f _
            apply Finset.sum_congr rfl; intro g _
            rw [← hdet_row P f, ← hdet_row Q g]
            have h1 : A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
                (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) =
                ∑ σ : Equiv.Perm (Fin 4),
                  A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
                  ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) := Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro σ _
            rw [Finset.mul_sum]
  rw [hreord]
  let inj4 : Finset (Fin 4 → Fin 4) := Finset.univ.filter Function.Injective
  let inj5 : Finset (Fin 5 → Fin 5) := Finset.univ.filter Function.Injective
  have hfilt4 : ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
      A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
      (Matrix.of fun k j => P (f k) j).det * (Matrix.of fun k j => Q (g k) j).det =
      ∑ f ∈ inj4, ∑ g ∈ inj5,
      A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
      (Matrix.of fun k j => P (f k) j).det * (Matrix.of fun k j => Q (g k) j).det := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun f : Fin 4 → Fin 4 => Function.Injective f) Finset.univ)]
    · apply Finset.sum_congr rfl; intro f _
      symm
      apply Finset.sum_subset (Finset.filter_subset (fun g : Fin 5 → Fin 5 => Function.Injective g) Finset.univ)
      intro g _ hng
      have hnot : ¬ Function.Injective g := by simpa [inj5] using hng
      simp only [Function.Injective, not_forall] at hnot
      obtain ⟨a, b, hab, hne⟩ := hnot
      have hdet0 : (Matrix.of fun k j => Q (g k) j).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by funext j; simp [hab])
      rw [hdet0, mul_zero]
    · intro f _ hnf
      have hnot : ¬ Function.Injective f := by simpa [inj4] using hnf
      simp only [Function.Injective, not_forall] at hnot
      obtain ⟨a, b, hab, hne⟩ := hnot
      have hdet0 : (Matrix.of fun k j => P (f k) j).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by funext j; simp [hab])
      apply Finset.sum_eq_zero; intro g _
      rw [hdet0, mul_zero, zero_mul]
  rw [hfilt4, Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin 4) => (σ : Fin 4 → Fin 4))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
    (fun σ₁ _ σ₂ _ h => Equiv.ext (congrFun h))
    (fun f hf => ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp (Finset.mem_filter.mp hf).2),
      Finset.mem_univ _, rfl⟩)
    (fun σ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun τ : Equiv.Perm (Fin 5) => (τ : Fin 5 → Fin 5))
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.injective⟩)
    (fun τ₁ _ τ₂ _ h => Equiv.ext (congrFun h))
    (fun g hg => ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp (Finset.mem_filter.mp hg).2),
      Finset.mem_univ _, rfl⟩)
    (fun τ _ => ?_)
  have hsubP : (Matrix.of fun k j => P (σ k) j) = P.submatrix σ id := rfl
  have hsubQ : (Matrix.of fun k j => Q (τ k) j) = Q.submatrix τ id := rfl
  have hdP : (P.submatrix σ id).det = (Equiv.Perm.sign σ : ℂ) * P.det := by
    simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute σ P
  have hdQ : (Q.submatrix τ id).det = (Equiv.Perm.sign τ : ℂ) * Q.det := by
    simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute τ Q
  rw [hsubP, hsubQ, hdP, hdQ]
  ring

end FormalChemResearch.CoupledCluster.Ordered.Incidence
