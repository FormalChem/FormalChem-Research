import Conjectures.CoupledCluster.CCGlobalTopology

/-! # Full CCSD radial bounds and reduction along a dressed doubles branch -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped Topology InnerProductSpace

namespace W4_CoupledCluster.CCFullCCSDTopology

open CCGlobalTopology

-- The Euclidean space used by CCGlobalTopology (its local abbreviation is private).
private abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)
private abbrev Bilinear (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] V
private abbrev Trilinear (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] Bilinear V
private abbrev Quadrilinear (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] Trilinear V

variable {N : ℕ}

def quarticResidual (bp : E N) (Q2 Q3 Q4 : E N → E N) (t : E N) : E N :=
  bp + t + Q2 t + Q3 t + Q4 t

def ccsdResidual (bp : E N) (C2 : Bilinear (E N)) (C3 : Trilinear (E N)) (C4 : Quadrilinear (E N))
    (t : E N) : E N :=
  bp + t + (1 / 2 : ℝ) • C2 t t + (1 / 6 : ℝ) • C3 t t t + (1 / 24 : ℝ) • C4 t t t t

theorem quartic_radial_coercivity {R α₃ α₄ α₅ : ℝ} (hR : 0 < R)
    (bp : E N) (Q2 Q3 Q4 : E N → E N)
    (h₂ : ∀ u, |⟪Q2 u, u⟫_ℝ| ≤ α₃ * ‖u‖ ^ 3)
    (h₃ : ∀ u, -α₄ * ‖u‖ ^ 4 ≤ ⟪Q3 u, u⟫_ℝ)
    (h₄ : ∀ u, |⟪Q4 u, u⟫_ℝ| ≤ α₅ * ‖u‖ ^ 5)
    (hmargin : ‖bp‖ + α₃ * R ^ 2 + α₄ * R ^ 3 + α₅ * R ^ 4 < R) :
    ∀ t ∈ sphere (0 : E N) R, 0 < ⟪quarticResidual bp Q2 Q3 Q4 t, t⟫_ℝ := by
  intro t ht
  have hn := mem_sphere_zero_iff_norm.mp ht
  have hb := neg_le_of_abs_le (abs_real_inner_le_norm bp t)
  have hq := neg_le_of_abs_le (h₂ t)
  have hc := h₃ t
  have hd := neg_le_of_abs_le (h₄ t)
  rw [hn] at hb hq hc hd
  simp only [quarticResidual, inner_add_left, real_inner_self_eq_norm_sq, hn]
  nlinarith only [hb, hq, hc, hd, mul_lt_mul_of_pos_right hmargin hR]

theorem quartic_exists_zero_of_radial_bounds [NeZero N] {R α₃ α₄ α₅ : ℝ} (hR : 0 < R)
    (bp : E N) {Q2 Q3 Q4 : E N → E N}
    (hQ2 : ContDiff ℝ 1 Q2) (hQ3 : ContDiff ℝ 1 Q3) (hQ4 : ContDiff ℝ 1 Q4)
    (h₂ : ∀ u, |⟪Q2 u, u⟫_ℝ| ≤ α₃ * ‖u‖ ^ 3)
    (h₃ : ∀ u, -α₄ * ‖u‖ ^ 4 ≤ ⟪Q3 u, u⟫_ℝ)
    (h₄ : ∀ u, |⟪Q4 u, u⟫_ℝ| ≤ α₅ * ‖u‖ ^ 5)
    (hmargin : ‖bp‖ + α₃ * R ^ 2 + α₄ * R ^ 3 + α₅ * R ^ 4 < R) :
    ∃ t ∈ ball (0 : E N) R, quarticResidual bp Q2 Q3 Q4 t = 0 :=
  brouwer_exists_zero_of_acute_angle hR
    ((((contDiff_const.add contDiff_id).add hQ2).add hQ3).add hQ4)
    (quartic_radial_coercivity hR bp Q2 Q3 Q4 h₂ h₃ h₄ hmargin)

theorem ccsd_exists_zero_of_gauge_and_onesided_quartic [NeZero N] {R M₂ α₄ M₄ : ℝ}
    (hR : 0 < R) (bp : E N) (C2 : Bilinear (E N)) (C3 : Trilinear (E N)) (C4 : Quadrilinear (E N)) (θ : ℝ)
    (h₂ : ∀ u, ‖gaugeShift C2 θ u u‖ ≤ M₂ * ‖u‖ ^ 2)
    (h₃ : ∀ u, -α₄ * ‖u‖ ^ 4 ≤ (1 / 6 : ℝ) * ⟪C3 u u u, u⟫_ℝ)
    (h₄ : ∀ u, ‖C4 u u u u‖ ≤ M₄ * ‖u‖ ^ 4)
    (hmargin : ‖bp‖ + (M₂ / 2) * R ^ 2 + α₄ * R ^ 3 + (M₄ / 24) * R ^ 4 < R) :
    ∃ t ∈ ball (0 : E N) R, ccsdResidual bp C2 C3 C4 t = 0 := by
  apply quartic_exists_zero_of_radial_bounds hR bp
    ((C2.contDiff.clm_apply contDiff_id).const_smul (1 / 2 : ℝ))
    (((C3.contDiff.clm_apply contDiff_id).clm_apply contDiff_id).const_smul (1 / 6 : ℝ))
    ((((C4.contDiff.clm_apply contDiff_id).clm_apply contDiff_id).clm_apply contDiff_id).const_smul
      (1 / 24 : ℝ)) _ _ _ hmargin
  · intro u
    simpa only [id_eq, real_inner_smul_left, gauge_shift_cubic_eq] using
      cubic_bound_of_quadratic_norm_bound (gaugeShift C2 θ) h₂ u
  · simpa only [id_eq, real_inner_smul_left] using h₃
  · intro u
    change |⟪(1 / 24 : ℝ) • C4 u u u u, u⟫_ℝ| ≤ _
    simp only [real_inner_smul_left, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24)]
    calc
      _ ≤ 1 / 24 * (‖C4 u u u u‖ * ‖u‖) := by
        gcongr
        exact abs_real_inner_le_norm _ _
      _ ≤ 1 / 24 * ((M₄ * ‖u‖ ^ 4) * ‖u‖) := by gcongr; exact h₄ u
      _ = _ := by ring

/-- The cubic residual term contributes a nonnegative quartic radial form for every scale. -/
theorem positive_quartic_stabilization_exists_zero [NeZero N] (bp : E N) {c : ℝ} (hc : 0 ≤ c) :
    ∃ t ∈ ball (0 : E N) (‖bp‖ + 1), bp + t + c • (‖t‖ ^ 2 • t) = 0 := by
  apply brouwer_exists_zero_of_acute_angle (by positivity)
    ((contDiff_const.add contDiff_id).add (((contDiff_norm_sq ℝ).smul contDiff_id).const_smul c))
  intro t ht
  change 0 < ⟪bp + t + c • (‖t‖ ^ 2 • t), t⟫_ℝ
  have hn := mem_sphere_zero_iff_norm.mp ht
  have hb := neg_le_of_abs_le (abs_real_inner_le_norm bp t)
  rw [hn] at hb
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  nlinarith only [hb, norm_nonneg bp, mul_nonneg hc (mul_self_nonneg ((‖bp‖ + 1) ^ 2))]

/-! ## Elimination of the doubles Jacobian block -/

variable {n m : ℕ}
local notation "X" => E n
local notation "Y" => E m

def blockJacobian (A : X →ₗ[ℝ] X) (B : Y →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] Y) :
    X × Y →ₗ[ℝ] X × Y :=
  (A.coprod B).prod (C.coprod D)

private theorem block_det_matrix (A : X →ₗ[ℝ] X) (B : Y →ₗ[ℝ] X)
    (C : X →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] Y) :
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let d := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (blockJacobian A B C D).det =
      (Matrix.fromBlocks (A.toMatrix b b) (B.toMatrix d b) (C.toMatrix b d) (D.toMatrix d d)).det := by
  intro b d
  rw [← LinearMap.det_toMatrix (b.prod d)]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, blockJacobian]

theorem block_schur_det_factorization (A : X →ₗ[ℝ] X) (B : Y →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y)
    (D : Y →ₗ[ℝ] Y) (e : Y ≃ₗ[ℝ] Y) (he : e.toLinearMap = D) :
    (blockJacobian A B C D).det = D.det * (A - B.comp (e.symm.toLinearMap.comp C)).det := by
  subst D
  let S := A - B.comp (e.symm.toLinearMap.comp C)
  let U := blockJacobian (LinearMap.id : X →ₗ[ℝ] X) (B.comp e.symm.toLinearMap) 0 LinearMap.id
  let L := blockJacobian S 0 C e.toLinearMap
  have hfac : blockJacobian A B C e.toLinearMap = U.comp L := by
    apply LinearMap.ext
    rintro ⟨v, w⟩
    apply Prod.ext <;> simp [U, L, S, blockJacobian, LinearMap.coprod_apply]
    abel
  have hu : U.det = 1 := by
    rw [show U = _ from rfl, block_det_matrix]
    simp only [map_zero, Matrix.det_fromBlocks_zero₂₁, LinearMap.toMatrix_id, Matrix.det_one, one_mul]
  have hl : L.det = S.det * e.toLinearMap.det := by
    rw [show L = _ from rfl, block_det_matrix]
    simp [Matrix.det_fromBlocks_zero₁₂]
  rw [hfac, LinearMap.det_comp, hu, hl, one_mul, mul_comm]

section Partials

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Partial derivatives are actual Fréchet derivatives of the indicated slices. -/
def singlesPartial (f : X × Y → Z) (p : X × Y) : X →L[ℝ] Z :=
  fderiv ℝ (fun x => f (x, p.2)) p.1

def doublesPartial (f : X × Y → Z) (p : X × Y) : Y →L[ℝ] Z :=
  fderiv ℝ (fun y => f (p.1, y)) p.2

private theorem singlesPartial_eq {f : X × Y → Z} {p : X × Y} (hf : DifferentiableAt ℝ f p) :
    singlesPartial f p = (fderiv ℝ f p).comp (.inl ℝ X Y) := by
  exact (hf.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv

private theorem doublesPartial_eq {f : X × Y → Z} {p : X × Y} (hf : DifferentiableAt ℝ f p) :
    doublesPartial f p = (fderiv ℝ f p).comp (.inr ℝ X Y) := by
  exact (hf.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

private theorem fderiv_apply_blocks {f : X × Y → Z} {p : X × Y} (hf : DifferentiableAt ℝ f p)
    (v : X) (w : Y) : fderiv ℝ f p (v, w) = singlesPartial f p v + doublesPartial f p w := by
  rw [singlesPartial_eq hf, doublesPartial_eq hf, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_add]
  simp

private theorem fderiv_graph_apply {f : X × Y → Z} {b : X → Y} {x : X}
    (hf : DifferentiableAt ℝ f (x, b x)) (hb : DifferentiableAt ℝ b x) (v : X) :
    fderiv ℝ (fun z => f (z, b z)) x v =
      singlesPartial f (x, b x) v + doublesPartial f (x, b x) (fderiv ℝ b x v) := by
  have hg := hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hb.hasFDerivAt)
  change fderiv ℝ (f ∘ fun z => (id z, b z)) x v = _
  rw [hg.fderiv]
  exact fderiv_apply_blocks hf v _

end Partials

private theorem invertible_of_det {D : Y →L[ℝ] Y} (hD : D.det ≠ 0) : D.IsInvertible := by
  refine ⟨(LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hD)).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  exact LinearMap.equivOfIsUnitDet_apply (f := D.toLinearMap) _

section Reduction

variable {f₁ : E n × E m → E n} {f₂ : E n × E m → E m} {b : E n → E m} {x : E n}

theorem implicit_reduced_fderiv_eq_schur
    (h₁ : DifferentiableAt ℝ f₁ (x, b x)) (h₂ : DifferentiableAt ℝ f₂ (x, b x))
    (hb : DifferentiableAt ℝ b x) (hz : (fun z => f₂ (z, b z)) =ᶠ[𝓝 x] fun _ => 0)
    (hD : (doublesPartial f₂ (x, b x)).IsInvertible) :
    fderiv ℝ (fun z => f₁ (z, b z)) x =
      singlesPartial f₁ (x, b x) - (doublesPartial f₁ (x, b x)).comp
        ((doublesPartial f₂ (x, b x)).inverse.comp (singlesPartial f₂ (x, b x))) := by
  have hz' : fderiv ℝ (fun z => f₂ (z, b z)) x = 0 :=
    hz.fderiv_eq.trans (hasFDerivAt_const (0 : E m) x).fderiv
  apply ContinuousLinearMap.ext
  intro v
  have he := fderiv_graph_apply h₂ hb v
  rw [hz'] at he
  have hd : (doublesPartial f₂ (x, b x)).inverse (singlesPartial f₂ (x, b x) v) =
      -(fderiv ℝ b x v) := by
    apply hD.inverse_apply_eq.mpr
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left he.symm
  rw [fderiv_graph_apply h₁ hb]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, hd, map_neg, sub_neg_eq_add]

theorem coupled_jacobian_det_eq_doubles_mul_reduced
    (h₁ : DifferentiableAt ℝ f₁ (x, b x)) (h₂ : DifferentiableAt ℝ f₂ (x, b x))
    (hb : DifferentiableAt ℝ b x) (hz : (fun z => f₂ (z, b z)) =ᶠ[𝓝 x] fun _ => 0)
    (hD : (doublesPartial f₂ (x, b x)).IsInvertible) :
    (fderiv ℝ (fun p => (f₁ p, f₂ p)) (x, b x)).det =
      (doublesPartial f₂ (x, b x)).det * (fderiv ℝ (fun z => f₁ (z, b z)) x).det := by
  let p := (x, b x)
  obtain ⟨e, he⟩ := hD
  have hj : (fderiv ℝ (fun p => (f₁ p, f₂ p)) p).toLinearMap =
      blockJacobian (singlesPartial f₁ p).toLinearMap (doublesPartial f₁ p).toLinearMap
        (singlesPartial f₂ p).toLinearMap (doublesPartial f₂ p).toLinearMap := by
    rw [h₁.fderiv_prodMk h₂]
    apply LinearMap.ext
    rintro ⟨v, w⟩
    exact Prod.ext (fderiv_apply_blocks h₁ v w) (fderiv_apply_blocks h₂ v w)
  have hinv : (doublesPartial f₂ (x, b x)).inverse = e.symm.toContinuousLinearMap := by
    rw [← he, ContinuousLinearMap.inverse_equiv]
  rw [implicit_reduced_fderiv_eq_schur h₁ h₂ hb hz ⟨e, he⟩, hinv]
  change LinearMap.det _ = _ * _
  rw [hj]
  exact block_schur_det_factorization _ _ _ _ e.toLinearEquiv (congrArg ContinuousLinearMap.toLinearMap he)

theorem ccsd_fold_iff_reduced_schur_singular
    (h₁ : DifferentiableAt ℝ f₁ (x, b x)) (h₂ : DifferentiableAt ℝ f₂ (x, b x))
    (hb : DifferentiableAt ℝ b x) (hz : (fun z => f₂ (z, b z)) =ᶠ[𝓝 x] fun _ => 0)
    (hD : (doublesPartial f₂ (x, b x)).det ≠ 0) :
    (fderiv ℝ (fun p => (f₁ p, f₂ p)) (x, b x)).det = 0 ↔
      (fderiv ℝ (fun z => f₁ (z, b z)) x).det = 0 := by
  rw [coupled_jacobian_det_eq_doubles_mul_reduced h₁ h₂ hb hz (invertible_of_det hD)]
  simp [hD]

end Reduction

theorem coupled_ccsd_nested_brouwer_existence [NeZero n] {R : ℝ} (hR : 0 < R)
    (f₁ : X × Y → X) (f₂ : X × Y → Y) (b : X → Y) (A : X ≃L[ℝ] X)
    (hf : ContDiff ℝ 1 f₁) (hb : ContDiff ℝ 1 b)
    (hz : ∀ x ∈ closedBall (0 : X) R, f₂ (x, b x) = 0)
    (hangle : ∀ x ∈ sphere (0 : X) R, 0 < ⟪A.symm (f₁ (x, b x)), x⟫_ℝ) :
    ∃ x ∈ ball (0 : X) R, f₁ (x, b x) = 0 ∧ f₂ (x, b x) = 0 := by
  obtain ⟨x, hx, he⟩ := brouwer_exists_zero_preconditioned hR A
    (hf.comp (contDiff_id.prodMk hb)) hangle
  exact ⟨x, hx, he, hz x (ball_subset_closedBall hx)⟩

/-- The local implicit solution stays in the doubles ball by interiority and continuity.
Closed-ball uniqueness then identifies it locally with the given branch. -/
theorem dressed_ccd_unique_branch_contDiffOn {U : Set X} (hU : IsOpen U) {R : ℝ}
    {f₂ : X × Y → Y} {b : X → Y} (hf : ContDiff ℝ 1 f₂)
    (hint : ∀ x ∈ U, b x ∈ ball (0 : Y) R) (hz : ∀ x ∈ U, f₂ (x, b x) = 0)
    (hu : ∀ x ∈ U, ∀ y ∈ closedBall (0 : Y) R, f₂ (x, y) = 0 → y = b x)
    (hD : ∀ x ∈ U, (doublesPartial f₂ (x, b x)).det ≠ 0) : ContDiffOn ℝ 1 b U := by
  intro x hx
  let p := (x, b x)
  have hc : ContDiffAt ℝ 1 f₂ p := hf.contDiffAt
  have hi : ((fderiv ℝ f₂ p).comp (.inr ℝ X Y)).IsInvertible := by
    rw [← doublesPartial_eq (hc.differentiableAt one_ne_zero)]
    exact invertible_of_det (hD x hx)
  let ψ := hc.implicitFunction one_ne_zero hi
  have hψ : ContDiffAt ℝ 1 ψ x := hc.contDiffAt_implicitFunction one_ne_zero hi
  have hbase : ψ x = b x := hc.implicitFunction_apply_self one_ne_zero hi
  have hin : ∀ᶠ z in 𝓝 x, ψ z ∈ ball (0 : Y) R :=
    hψ.continuousAt (isOpen_ball.mem_nhds (hbase ▸ hint x hx))
  have heq : b =ᶠ[𝓝 x] ψ := by
    filter_upwards [hU.mem_nhds hx, hin, hc.eventually_apply_implicitFunction one_ne_zero hi]
      with z hzU hzB hzψ
    exact (hu z hzU (ψ z) (ball_subset_closedBall hzB) (hzψ.trans (hz x hx))).symm
  exact (hψ.congr_of_eventuallyEq heq).contDiffWithinAt

/-! ## Continuation on the dressed branch

The singles equation varies along its linear homotopy, while the doubles equation remains
fixed. Thus the same doubles branch reduces every parameter slice. -/

def homotopySingles (A : X ≃L[ℝ] X) (f₁ : X × Y → X) (s : ℝ) (p : X × Y) : X :=
  (1 - s) • A p.1 + s • f₁ p

def coupledHomotopy (A : X ≃L[ℝ] X) (f₁ : X × Y → X) (f₂ : X × Y → Y) (s : ℝ)
    (p : X × Y) : X × Y :=
  (homotopySingles A f₁ s p, f₂ p)

private theorem homotopy_fold {R s : ℝ} {f₁ : X × Y → X} {f₂ : X × Y → Y} {b : X → Y}
    (A : X ≃L[ℝ] X) (hf : ContDiff ℝ 1 f₁) (hd : ContDiff ℝ 1 f₂) (hb : ContDiff ℝ 1 b)
    (hz : ∀ z ∈ ball (0 : X) R, f₂ (z, b z) = 0)
    {x : X} (hx : x ∈ ball (0 : X) R) (hD : (doublesPartial f₂ (x, b x)).det ≠ 0) :
    (fderiv ℝ (coupledHomotopy A f₁ f₂ s) (x, b x)).det = 0 ↔
      (sliceDerivative (linearHomotopy A (fun z => f₁ (z, b z))) (s, x)).det = 0 := by
  have h₁ : ContDiff ℝ 1 (homotopySingles A f₁ s) :=
    ((A.toContinuousLinearMap.contDiff.comp contDiff_fst).const_smul (1 - s)).add (hf.const_smul s)
  exact ccsd_fold_iff_reduced_schur_singular (h₁.differentiable one_ne_zero _)
    (hd.differentiable one_ne_zero _) (hb.differentiable one_ne_zero x)
    (by filter_upwards [isOpen_ball.mem_nhds hx] with z h using hz z h) hD

/-- Regular full homotopy zeros imply uniqueness of the coupled zero on the chosen graph. -/
theorem coupled_ccsd_homotopy_uniqueness {R : ℝ} (hR : 0 < R)
    (A : X ≃L[ℝ] X) {f₁ : X × Y → X} {f₂ : X × Y → Y} {b : X → Y}
    (hf : ContDiff ℝ 1 f₁) (hd : ContDiff ℝ 1 f₂) (hb : ContDiff ℝ 1 b)
    (hz : ∀ x ∈ ball (0 : X) R, f₂ (x, b x) = 0)
    (hD : ∀ x ∈ ball (0 : X) R, (doublesPartial f₂ (x, b x)).det ≠ 0)
    (hangle : ∀ x ∈ sphere (0 : X) R, 0 < ⟪A.symm (f₁ (x, b x)), x⟫_ℝ)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : X) R, coupledHomotopy A f₁ f₂ s (x, b x) = 0 →
      (fderiv ℝ (coupledHomotopy A f₁ f₂ s) (x, b x)).det ≠ 0) :
    ∃! x, x ∈ ball (0 : X) R ∧ f₁ (x, b x) = 0 ∧ f₂ (x, b x) = 0 := by
  obtain ⟨x, hx, he, huniq, _⟩ := global_uniqueness_of_nonsingular_linear_homotopy hR A
    (hf.comp (contDiff_id.prodMk hb)) hangle (fun s hs z hzB hzero =>
      (homotopy_fold A hf hd hb hz hzB (hD z hzB)).not.mp
        (hreg s hs z hzB (Prod.ext hzero (hz z hzB))))
  exact ⟨x, ⟨hx, he, hz x hx⟩, fun z h => huniq z h.1 h.2.1⟩

/-- Two distinct branch zeros, or one with reversed reduced orientation, force a singular
zero of the full coupled homotopy at some positive parameter. -/
theorem coupled_ccsd_singularity_obstruction {R : ℝ} (hR : 0 < R)
    (A : X ≃L[ℝ] X) {f₁ : X × Y → X} {f₂ : X × Y → Y} {b : X → Y}
    (hf : ContDiff ℝ 1 f₁) (hd : ContDiff ℝ 1 f₂) (hb : ContDiff ℝ 1 b)
    (hz : ∀ x ∈ ball (0 : X) R, f₂ (x, b x) = 0)
    (hD : ∀ x ∈ ball (0 : X) R, (doublesPartial f₂ (x, b x)).det ≠ 0)
    (hangle : ∀ x ∈ sphere (0 : X) R, 0 < ⟪A.symm (f₁ (x, b x)), x⟫_ℝ)
    (h : (∃ x ∈ ball (0 : X) R, ∃ y ∈ ball (0 : X) R,
          x ≠ y ∧ f₁ (x, b x) = 0 ∧ f₁ (y, b y) = 0) ∨
      (∃ x ∈ ball (0 : X) R, f₁ (x, b x) = 0 ∧
        (fderiv ℝ (fun z => f₁ (z, b z)) x).det * A.toContinuousLinearMap.det < 0)) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∃ x ∈ ball (0 : X) R, coupledHomotopy A f₁ f₂ s (x, b x) = 0 ∧
      (fderiv ℝ (coupledHomotopy A f₁ f₂ s) (x, b x)).det = 0 := by
  obtain ⟨s, hs, x, hx, he, hsing⟩ := singularity_hypersurface_obstruction hR A
    (hf.comp (contDiff_id.prodMk hb)) hangle h
  exact ⟨s, hs, x, hx, Prod.ext he (hz x hx), (homotopy_fold A hf hd hb hz hx (hD x hx)).mpr hsing⟩

/-! ## Molecular scalar certificates

The input norm and tensor estimates are hypotheses on the molecular coefficients. All scalar
comparisons below use rational bounds rounded outwards from stage4_ccsd_benchmarks.json. -/

private theorem flat_quartic_positive {β L M P : ℝ} (hL : 0 < L)
    (hβ : 1 < 2 * L * β) (hM : 0 ≤ M) (hP : 0 ≤ P) (r : ℝ) (hr : 0 ≤ r) :
    0 < β - r + (L / 2) * r ^ 2 + (M / 6) * r ^ 3 + (P / 24) * r ^ 4 := by
  have hq : 0 < β - r + L / 2 * r ^ 2 := by
    apply (mul_pos_iff_of_pos_left (show 0 < 2 * L by positivity)).mp
    nlinarith only [hβ, sq_nonneg (L * r - 1)]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hq (by positivity)) (by positivity)

/-- BeH2_z=2.70, dimension 6, gauge parameter 0.84 (standard EMSL/PySCF STO-3G). -/
theorem beh2_z270_full_ccsd_beyond_flattened_quartic_kantorovich
    (bp : E 6) (C2 : Bilinear (E 6)) (C3 : Trilinear (E 6)) (C4 : Quadrilinear (E 6))
    (hlo : 0.29952 ≤ ‖bp‖) (hhi : ‖bp‖ ≤ 0.29953)
    (h₂ : ∀ u, ‖gaugeShift C2 0.84 u u‖ ≤ 0.82155 * ‖u‖ ^ 2)
    (h₃ : ∀ u, -0.07799 * ‖u‖ ^ 4 ≤ (1 / 6 : ℝ) * ⟪C3 u u u, u⟫_ℝ)
    (h₄ : ∀ u, ‖C4 u u u u‖ ≤ 0.43130 * ‖u‖ ^ 4) :
    (∀ r : ℝ, 0 ≤ r → 0 < ‖bp‖ - r + (1.72408 / 2) * r ^ 2 +
      (1.23841 / 6) * r ^ 3 + (0.43129 / 24) * r ^ 4) ∧
    ∃ t ∈ ball (0 : E 6) (9 / 10), ccsdResidual bp C2 C3 C4 t = 0 := by
  refine ⟨flat_quartic_positive (L := 1.72408) (by norm_num) (by linarith only [hlo])
      (by norm_num) (by norm_num), ?_⟩
  exact ccsd_exists_zero_of_gauge_and_onesided_quartic (by norm_num) bp C2 C3 C4 0.84 h₂ h₃ h₄
    (by linarith only [hhi])

/-- BeH2_z=2.74, dimension 6, gauge parameter 0.855 (standard EMSL/PySCF STO-3G). -/
theorem beh2_z274_full_ccsd_beyond_flattened_quartic_kantorovich
    (bp : E 6) (C2 : Bilinear (E 6)) (C3 : Trilinear (E 6)) (C4 : Quadrilinear (E 6))
    (hlo : 0.37991 ≤ ‖bp‖) (hhi : ‖bp‖ ≤ 0.37992)
    (h₂ : ∀ u, ‖gaugeShift C2 0.855 u u‖ ≤ 1.01520 * ‖u‖ ^ 2)
    (h₃ : ∀ u, -0.09276 * ‖u‖ ^ 4 ≤ (1 / 6 : ℝ) * ⟪C3 u u u, u⟫_ℝ)
    (h₄ : ∀ u, ‖C4 u u u u‖ ≤ 0.46724 * ‖u‖ ^ 4) :
    (∀ r : ℝ, 0 ≤ r → 0 < ‖bp‖ - r + (2.09532 / 2) * r ^ 2 +
      (1.47153 / 6) * r ^ 3 + (0.46723 / 24) * r ^ 4) ∧
    ∃ t ∈ ball (0 : E 6) (78 / 100), ccsdResidual bp C2 C3 C4 t = 0 := by
  refine ⟨flat_quartic_positive (L := 2.09532) (by norm_num) (by linarith only [hlo])
      (by norm_num) (by norm_num), ?_⟩
  exact ccsd_exists_zero_of_gauge_and_onesided_quartic (by norm_num) bp C2 C3 C4 0.855 h₂ h₃ h₄
    (by linarith only [hhi])

/-- H4_trap_R2=2.2, dimension 26, gauge parameter 0.72. -/
theorem h4_trap_R22_full_ccsd_beyond_flattened_quartic_kantorovich
    (bp : E 26) (C2 : Bilinear (E 26)) (C3 : Trilinear (E 26)) (C4 : Quadrilinear (E 26))
    (hlo : 0.22908 ≤ ‖bp‖) (hhi : ‖bp‖ ≤ 0.22909)
    (h₂ : ∀ u, ‖gaugeShift C2 0.72 u u‖ ≤ 1.39349 * ‖u‖ ^ 2)
    (h₃ : ∀ u, -0.24422 * ‖u‖ ^ 4 ≤ (1 / 6 : ℝ) * ⟪C3 u u u, u⟫_ℝ)
    (h₄ : ∀ u, ‖C4 u u u u‖ ≤ 2.94775 * ‖u‖ ^ 4) :
    (∀ r : ℝ, 0 ≤ r → 0 < ‖bp‖ - r + (2.79583 / 2) * r ^ 2 +
      (3.84379 / 6) * r ^ 3 + (2.94774 / 24) * r ^ 4) ∧
    ∃ t ∈ ball (0 : E 26) (52 / 100), ccsdResidual bp C2 C3 C4 t = 0 := by
  refine ⟨flat_quartic_positive (L := 2.79583) (by norm_num) (by linarith only [hlo])
      (by norm_num) (by norm_num), ?_⟩
  exact ccsd_exists_zero_of_gauge_and_onesided_quartic (by norm_num) bp C2 C3 C4 0.72 h₂ h₃ h₄
    (by linarith only [hhi])

/-- H4_trap_R2=1.9, 8 singles and 18 doubles. The dressed quadratic test is subcritical
at the sampled singles amplitude. -/
theorem h4_trap_R19_nested_dressed_ccd_subcritical (bp : E 26) (bpD : E 18) {MD₂ : ℝ}
    (hlo : 0.28717 ≤ ‖bp‖) (hd : ‖bpD‖ ≤ 0.28699) (hm : MD₂ ≤ 1.60251) :
    (∀ r : ℝ, 0 ≤ r → 0 < ‖bp‖ - r + (6.31982 / 2) * r ^ 2 +
      (8.76090 / 6) * r ^ 3 + (4.87369 / 24) * r ^ 4) ∧
    2 * MD₂ * ‖bpD‖ ≤ 2 * 1.60251 * 0.28699 ∧ (2 * 1.60251 * 0.28699 : ℝ) < 1 := by
  refine ⟨flat_quartic_positive (L := 6.31982) (by norm_num) (by linarith only [hlo])
      (by norm_num) (by norm_num), ?_, by norm_num⟩
  calc
    _ ≤ 2 * 1.60251 * ‖bpD‖ := by gcongr
    _ ≤ _ := by gcongr

end W4_CoupledCluster.CCFullCCSDTopology
