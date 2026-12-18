import Conjectures.CoupledCluster.CCFoldBifurcation

/-! # Global existence and continuation of coupled-cluster roots -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Metric MeasureTheory Filter
open scoped Topology InnerProductSpace Polynomial ENNReal

namespace W4_CoupledCluster.CCGlobalTopology

private abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

private theorem det_ne_zero_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {D : V →L[ℝ] V} (hD : Injective D) : D.det ≠ 0 :=
  mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp (not_not_intro (LinearMap.ker_eq_bot.mpr hD))

private def derivativeEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (D : V →L[ℝ] V) (hD : D.det ≠ 0) : V ≃L[ℝ] V :=
  (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hD)).toContinuousLinearEquiv

private theorem derivativeEquiv_toCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (D : V →L[ℝ] V) (hD : D.det ≠ 0) :
    (derivativeEquiv D hD : V →L[ℝ] V) = D := by
  ext x
  exact LinearMap.equivOfIsUnitDet_apply _ x

private theorem integral_det_polynomial {N : ℕ} {R : ℝ} (D : E N → E N →L[ℝ] E N)
    (hD : ContinuousOn D (closedBall 0 R)) :
    ∃ P : ℝ[X], ∀ a : ℝ, P.eval a =
      ∫ x in ball (0 : E N) R, (ContinuousLinearMap.id ℝ (E N) + a • D x).det := by
  classical
  let K := closedBall (0 : E N) R
  have hK : MeasurableSet K := isClosed_closedBall.measurableSet
  let μ : Measure K := (volume.restrict (ball (0 : E N) R)).comap Subtype.val
  let _ : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    have himage : Subtype.val '' (univ : Set K) = K := by ext x; simp
    rw [Measure.comap_apply _ Subtype.val_injective (MeasurableEmbedding.subtype_coe hK).measurableSet_image'
      _ MeasurableSet.univ, himage, Measure.restrict_apply hK,
      inter_eq_right.mpr ball_subset_closedBall]
    exact measure_ball_lt_top⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let m (i j : Fin N) : C(K, ℝ) :=
    ⟨fun x => LinearMap.toMatrix b b (D x : E N →ₗ[ℝ] E N) i j, by
      simp only [LinearMap.toMatrix_apply]
      exact (b.coord i).toContinuousLinearMap.continuous.comp
        ((continuousOn_iff_continuous_domRestrict.mp hD).clm_apply continuous_const)⟩
  let M : Matrix (Fin N) (Fin N) C(K, ℝ)[X] := fun i j =>
    Polynomial.C (if i = j then 1 else 0) + Polynomial.X * Polynomial.C (m i j)
  let p := M.det
  let P : ℝ[X] := ∑ n ∈ p.support, Polynomial.monomial n (∫ x, p.coeff n x ∂μ)
  refine ⟨P, fun a => ?_⟩
  have hEval (x : K) :
      p.eval₂ (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom a =
        (ContinuousLinearMap.id ℝ (E N) + a • D x).det := by
    let ev := Polynomial.eval₂RingHom (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom a
    change ev M.det = _
    rw [ev.map_det, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    change (Polynomial.C (if i = j then 1 else 0) + Polynomial.X * Polynomial.C (m i j)).eval₂
      (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom a = _
    simp [m, Matrix.one_apply, Matrix.smul_apply, apply_ite]
    exact mul_comm _ _
  have hInt (n : ℕ) : Integrable (fun x : K => p.coeff n x * a ^ n) μ :=
    ((p.coeff n).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    P.eval a = ∑ n ∈ p.support, (∫ x, p.coeff n x ∂μ) * a ^ n := by
      simp [P, Polynomial.eval_finsetSum]
    _ = ∫ x, ∑ n ∈ p.support, p.coeff n x * a ^ n ∂μ := by
      rw [integral_finsetSum _ (fun n _ => hInt n)]
      simp_rw [integral_mul_const]
    _ = ∫ x : K, (ContinuousLinearMap.id ℝ (E N) + a • D x).det ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [← hEval x, Polynomial.eval₂_eq_sum, Polynomial.sum]
        rfl
    _ = _ := by
      rw [integral_subtype_comap hK (fun x => (ContinuousLinearMap.id ℝ (E N) + a • D x).det)]
      rw [Measure.restrict_restrict hK, inter_eq_right.mpr ball_subset_closedBall]

/-- Milnor's volume proof of the differentiable no-retraction theorem. -/
theorem no_c1_retraction_closedBall_to_sphere {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R)
    {r : E N → E N} {U : Set (E N)} (hU : IsOpen U) (hsub : closedBall 0 R ⊆ U)
    (hr : ContDiffOn ℝ 1 r U)
    (himage : ∀ x ∈ closedBall 0 R, ‖r x‖ = R)
    (hfix : ∀ x ∈ sphere 0 R, r x = x) : False := by
  let B := ball (0 : E N) R
  let K := closedBall (0 : E N) R
  let q (x : E N) := r x - x
  let D := fderiv ℝ q
  let g (a : ℝ) (x : E N) := x + a • q x
  let J (a : ℝ) (x : E N) := ContinuousLinearMap.id ℝ (E N) + a • D x
  have hq : ContDiffOn ℝ 1 q U := hr.sub contDiff_id.contDiffOn
  have hD : ContinuousOn D K := (hq.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E N) R).exists_bound_of_continuousOn hD
  let C := max 1 L
  let ε := 1 / (2 * C)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall {a : ℝ} (ha : a ∈ Ico 0 ε) : a * C < 1 := by
    have h := mul_lt_mul_of_pos_right ha.2 hC
    have hεC : ε * C = 1 / 2 := by dsimp [ε]; field_simp
    linarith
  have ha_one {a : ℝ} (ha : a ∈ Ico 0 ε) : a < 1 :=
    (le_mul_of_one_le_right ha.1 (le_max_left _ _)).trans_lt (hsmall ha)
  have hbound (x : E N) (hx : x ∈ K) : ‖D x‖ ≤ C := (hL x hx).trans (le_max_right _ _)
  have hg (a : ℝ) : ContDiffOn ℝ 1 (g a) U :=
    contDiff_id.contDiffOn.add (hq.const_smul a)
  have hderiv (a : ℝ) (x : E N) (hx : x ∈ K) : HasFDerivAt (g a) (J a x) x :=
    (hasFDerivAt_id x).add (((hq.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt
      one_ne_zero).hasFDerivAt.const_smul a)
  have hdet {a : ℝ} (ha : a ∈ Ico 0 ε) {x : E N} (hx : x ∈ K) : (J a x).det ≠ 0 := by
    apply det_ne_zero_of_injective
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have he : v + a • D x v = 0 := hv
    have hn : ‖v‖ ≤ (a * C) * ‖v‖ := calc
      ‖v‖ = ‖a • D x v‖ := (congrArg norm (eq_neg_of_add_eq_zero_left he)).trans (norm_neg _)
      _ ≤ (a * C) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((D x).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg v))) ha.1
    by_contra hvne
    exact (not_lt_of_ge hn) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hvne) (hsmall ha))
  have hdetpos {a : ℝ} (ha : a ∈ Ico 0 ε) {x : E N} (hx : x ∈ K) : 0 < (J a x).det := by
    have hc : Continuous (fun t => (J t x).det) :=
      ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hzero : (J 0 x).det = 1 := by simp [J, ContinuousLinearMap.det]
    by_contra! h
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' ha.1 hc.continuousOn
      (show (0 : ℝ) ∈ Icc (J a x).det (J 0 x).det from ⟨h, by rw [hzero]; norm_num⟩)
    exact hdet ⟨ht.1, ht.2.trans_lt ha.2⟩ hx he
  have hinj {a : ℝ} (ha : a ∈ Ico 0 ε) : InjOn (g a) K := by
    intro x hx y hy he
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hq.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt one_ne_zero)
      hbound (convex_closedBall (0 : E N) R) hx hy
    have he' : y - x = -(a • (q y - q x)) := by
      change x + a • q x = y + a • q y at he
      calc
        y - x = (y + a • q y) - (x + a • q x) - a • (q y - q x) := by
          rw [smul_sub a (q y) (q x)]
          abel
        _ = _ := by rw [he, sub_self, zero_sub]
    have hn : ‖y - x‖ ≤ (a * C) * ‖y - x‖ := calc
      ‖y - x‖ = a * ‖q y - q x‖ := by
        conv_lhs => rw [he']
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h ha.1
    by_contra hxy
    exact (not_lt_of_ge hn) (mul_lt_of_lt_one_left
      (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))) (hsmall ha))
  have hB : B.Nonempty := ⟨0, mem_ball_self hR⟩
  have hgB {a : ℝ} (ha : a ∈ Ico 0 ε) : g a '' B = B := by
    have hinto : g a '' B ⊆ B := by
      rintro _ ⟨x, hx, rfl⟩
      have hnx := mem_ball_zero_iff.mp hx
      have hcomb : g a x = (1 - a) • x + a • r x := by dsimp [g, q]; module
      rw [mem_ball_zero_iff, hcomb]
      calc
        ‖(1 - a) • x + a • r x‖ ≤ ‖(1 - a) • x‖ + ‖a • r x‖ := norm_add_le _ _
        _ = (1 - a) * ‖x‖ + a * R := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr (ha_one ha)), abs_of_nonneg ha.1,
            himage x (ball_subset_closedBall hx)]
        _ < R := by nlinarith [mul_pos (sub_pos.mpr (ha_one ha)) (sub_pos.mpr hnx)]
    have hopen : IsOpen (g a '' B) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      have hxK := ball_subset_closedBall hx
      let e := derivativeEquiv (J a x) (hdet ha hxK)
      have hs := (hg a).contDiffAt (hU.mem_nhds (hsub hxK)) |>.hasStrictFDerivAt_fderiv one_ne_zero
      have hs' : HasStrictFDerivAt (g a) (e : E N →L[ℝ] E N) x := by
        simpa only [e, derivativeEquiv_toCLM, (hderiv a x hxK).fderiv] using hs
      rw [← hs'.map_nhds_eq_of_equiv]
      exact image_mem_map (isOpen_ball.mem_nhds hx)
    have hclosed : IsClosed (g a '' K) :=
      ((isCompact_closedBall _ _).image_of_continuousOn ((hg a).continuousOn.mono hsub)).isClosed
    refine Subset.antisymm hinto ((convex_ball (0 : E N) R).isPreconnected.subset_of_closure_inter_subset
      hopen ?_ ?_)
    · obtain ⟨x, hx⟩ := hB
      have hm : g a x ∈ g a '' B := mem_image_of_mem _ hx
      exact ⟨_, hinto hm, hm⟩
    · intro y hy
      have hKimage : closure (g a '' B) ⊆ g a '' K :=
        closure_minimal (image_mono ball_subset_closedBall) hclosed
      obtain ⟨x, hx, rfl⟩ := hKimage hy.1
      have hx' : x ∈ B ∪ sphere (0 : E N) R := (ball_union_sphere (x := (0 : E N)) (ε := R)).symm ▸ hx
      rcases hx' with hx' | hx'
      · exact mem_image_of_mem _ hx'
      · have he : g a x = x := by simp [g, q, hfix x hx']
        exact (Set.disjoint_left.mp sphere_disjoint_ball hx' (he ▸ hy.2)).elim
  obtain ⟨P, hP⟩ := integral_det_polynomial D hD
  have hconst {a : ℝ} (ha : a ∈ Ico 0 ε) : P.eval a = (volume : Measure (E N)).real B := by
    rw [hP]
    have hi := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (E N))
      (f := g a) (f' := J a) isOpen_ball.measurableSet
      (fun x hx => (hderiv a x (ball_subset_closedBall hx)).hasFDerivWithinAt)
      ((hinj ha).mono ball_subset_closedBall) (fun _ => (1 : ℝ))
    rw [hgB ha] at hi
    simp only [integral_const, smul_eq_mul, mul_one] at hi
    rw [measureReal_restrict_apply_univ] at hi
    rw [hi]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun x hx =>
      (abs_of_pos (hdetpos ha (ball_subset_closedBall hx))).symm
  have hp : P = Polynomial.C ((volume : Measure (E N)).real B) :=
    P.eq_of_infinite_eval_eq _ ((Ioo_infinite hε).mono fun _ ha => by
      simpa using hconst (show _ ∈ Ico 0 ε from ⟨ha.1.le, ha.2⟩))
  have hsing (x : E N) (hx : x ∈ B) : (J 1 x).det = 0 := by
    have hEq : g 1 = r := by funext y; simp [g, q]
    have hn : (fun y => ‖r y‖ ^ 2) =ᶠ[𝓝 x] fun _ => R ^ 2 :=
      by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [himage y (ball_subset_closedBall hy)]
    have hd := ((hderiv 1 x (ball_subset_closedBall hx)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hEq.symm)).norm_sq
    have he : fderiv ℝ (fun y => ‖r y‖ ^ 2) x = 0 := by
      rw [hn.fderiv_eq]
      exact (hasFDerivAt_const (R ^ 2) x).fderiv
    rw [hd.fderiv] at he
    by_contra hnz
    let e := derivativeEquiv (J 1 x) hnz
    obtain ⟨v, hv⟩ := e.surjective (r x)
    have hv' : J 1 x v = r x := by simpa only [e, ← ContinuousLinearEquiv.coe_coe,
      derivativeEquiv_toCLM] using hv
    have he' := congrArg (fun T : E N →L[ℝ] ℝ => T v) he
    simp [hv', himage x (ball_subset_closedBall hx)] at he'
    exact hR.ne' he'
  have hp0 : P.eval 1 = 0 := by
    rw [hP]
    exact (setIntegral_congr_fun isOpen_ball.measurableSet hsing).trans (by simp)
  have hpos : 0 < (volume : Measure (E N)).real B :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ hB).ne' measure_ball_lt_top.ne
  rw [hp, Polynomial.eval_C] at hp0
  exact hpos.ne' hp0

/-- An outward-pointing residual has a zero in the open ball. -/
theorem brouwer_exists_zero_of_acute_angle {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R)
    {f : E N → E N} (hf : ContDiff ℝ 1 f)
    (hangle : ∀ x ∈ sphere (0 : E N) R, 0 < ⟪f x, x⟫_ℝ) :
    ∃ x ∈ ball (0 : E N) R, f x = 0 := by
  by_contra! h
  let a (x : E N) := ⟪x, f x⟫_ℝ
  let b (x : E N) := ‖f x‖ ^ 2
  let Δ (x : E N) := a x ^ 2 + b x * (R ^ 2 - ‖x‖ ^ 2)
  let U : Set (E N) := {x | 0 < b x} ∩ {x | 0 < Δ x}
  let τ (x : E N) := (-a x + Real.sqrt (Δ x)) / b x
  let r (x : E N) := x + τ x • f x
  have ha : ContDiff ℝ 1 a := contDiff_id.inner ℝ hf
  have hb : ContDiff ℝ 1 b := hf.norm_sq ℝ
  have hΔ : ContDiff ℝ 1 Δ :=
    (ha.pow 2).add (hb.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have hU : IsOpen U :=
    (isOpen_lt continuous_const hb.continuous).inter (isOpen_lt continuous_const hΔ.continuous)
  have hap (x : E N) (hx : x ∈ sphere 0 R) : 0 < a x := by
    simpa only [a, real_inner_comm x (f x)] using hangle x hx
  have hsub : closedBall (0 : E N) R ⊆ U := by
    intro x hx
    have hcases : x ∈ ball (0 : E N) R ∪ sphere 0 R := (ball_union_sphere (x := (0 : E N)) (ε := R)).symm ▸ hx
    rcases hcases with hx' | hx'
    · have hb' : 0 < b x := sq_pos_of_pos (norm_pos_iff.mpr (h x hx'))
      have hn := mem_ball_zero_iff.mp hx'
      have hgap : 0 < R ^ 2 - ‖x‖ ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hn (norm_nonneg _) (by decide))
      exact ⟨hb', add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hb' hgap)⟩
    · have hb' : 0 < b x := by
        have hf0 : f x ≠ 0 := fun he => by simpa [a, he] using hap x hx'
        exact sq_pos_of_pos (norm_pos_iff.mpr hf0)
      refine ⟨hb', ?_⟩
      simpa [Δ, mem_sphere_zero_iff_norm.mp hx'] using sq_pos_of_pos (hap x hx')
  have hr : ContDiffOn ℝ 1 r U := by
    have hτ : ContDiffOn ℝ 1 τ U :=
      ((ha.neg.contDiffOn).add ((hΔ.contDiffOn (s := U)).sqrt fun x hx => (hx.2 : 0 < Δ x).ne')).div
        hb.contDiffOn fun x hx => (hx.1 : 0 < b x).ne'
    exact contDiff_id.contDiffOn.add (hτ.smul hf.contDiffOn)
  refine no_c1_retraction_closedBall_to_sphere hR hU hsub hr ?_ ?_
  · intro x hx
    have hb' : 0 < b x := (hsub hx).1
    have hΔ' : 0 < Δ x := (hsub hx).2
    have ht : b x * τ x + a x = Real.sqrt (Δ x) := by
      dsimp [τ]
      rw [← mul_div_assoc, mul_comm (b x), mul_div_cancel_right₀ _ hb'.ne']
      ring
    have ht' : b x * τ x ^ 2 + 2 * a x * τ x = R ^ 2 - ‖x‖ ^ 2 := by
      have he := congrArg (fun t : ℝ => t ^ 2) ht
      rw [Real.sq_sqrt hΔ'.le] at he
      apply mul_left_cancel₀ hb'.ne'
      dsimp [Δ] at he
      linear_combination he
    have hn : ‖r x‖ ^ 2 = R ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [r, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm x (f x), real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      change ‖x‖ ^ 2 + τ x * a x + (τ x * a x + τ x ^ 2 * b x) = R ^ 2
      linear_combination ht'
    exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hn
  · intro x hx
    have hd : Δ x = a x ^ 2 := by simp [Δ, mem_sphere_zero_iff_norm.mp hx]
    have ht : τ x = 0 := by simp [τ, hd, Real.sqrt_sq (hap x hx).le]
    simp [r, ht]

theorem brouwer_exists_zero_preconditioned {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R)
    (A : E N ≃L[ℝ] E N) {f : E N → E N} (hf : ContDiff ℝ 1 f)
    (hangle : ∀ x ∈ sphere (0 : E N) R, 0 < ⟪A.symm (f x), x⟫_ℝ) :
    ∃ x ∈ ball (0 : E N) R, f x = 0 := by
  obtain ⟨x, hx, he⟩ := brouwer_exists_zero_of_acute_angle hR
    (A.symm.toContinuousLinearMap.contDiff.comp hf) hangle
  exact ⟨x, hx, A.symm.injective (he.trans A.symm.map_zero.symm)⟩

/-! ## Quadratic CCD residuals -/

def quadraticResidual {N : ℕ} (bp : E N) (C2 : E N →L[ℝ] E N →L[ℝ] E N) (t : E N) : E N :=
  bp + t + (1 / 2 : ℝ) • C2 t t

private theorem contDiff_quadraticResidual {N : ℕ} (bp : E N)
    (C2 : E N →L[ℝ] E N →L[ℝ] E N) : ContDiff ℝ 1 (quadraticResidual bp C2) := by
  unfold quadraticResidual
  exact (contDiff_const.add contDiff_id).add
    ((C2.contDiff.clm_apply contDiff_id).const_smul (1 / 2 : ℝ))

theorem radial_coercivity_of_cubic_bound {N : ℕ} {R α₃ : ℝ} (hR : 0 < R)
    (bp : E N) (C2 : E N →L[ℝ] E N →L[ℝ] E N)
    (hcubic : ∀ u : E N, |(1 / 2 : ℝ) * ⟪C2 u u, u⟫_ℝ| ≤ α₃ * ‖u‖ ^ 3)
    (hmargin : ‖bp‖ + α₃ * R ^ 2 < R) :
    ∀ t ∈ sphere (0 : E N) R, 0 < ⟪quadraticResidual bp C2 t, t⟫_ℝ := by
  intro t ht
  have hn := mem_sphere_zero_iff_norm.mp ht
  have hb := (neg_le_abs ⟪bp, t⟫_ℝ).trans (abs_real_inner_le_norm bp t)
  have hc := (neg_le_abs ((1 / 2 : ℝ) * ⟪C2 t t, t⟫_ℝ)).trans (hcubic t)
  rw [hn] at hb hc
  simp only [quadraticResidual, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  nlinarith only [hb, hc, mul_lt_mul_of_pos_right hmargin hR]

theorem ccd_exists_zero_of_cubic_bound_at_radius {N : ℕ} [NeZero N] {R α₃ : ℝ} (hR : 0 < R)
    (bp : E N) (C2 : E N →L[ℝ] E N →L[ℝ] E N)
    (hcubic : ∀ u : E N, |(1 / 2 : ℝ) * ⟪C2 u u, u⟫_ℝ| ≤ α₃ * ‖u‖ ^ 3)
    (hmargin : ‖bp‖ + α₃ * R ^ 2 < R) :
    ∃ t ∈ ball (0 : E N) R, quadraticResidual bp C2 t = 0 :=
  brouwer_exists_zero_of_acute_angle hR (contDiff_quadraticResidual bp C2)
    (radial_coercivity_of_cubic_bound hR bp C2 hcubic hmargin)

private theorem optimal_radius_margin {α β : ℝ} (hα : 0 < α) (hβ : 4 * α * β < 1) :
    β + α * (1 / (2 * α)) ^ 2 < 1 / (2 * α) := by
  have hden : 0 < 4 * α := by positivity
  have h := (lt_div_iff₀ hden).mpr (by linarith only [hβ] : β * (4 * α) < 1)
  have he : α * (1 / (2 * α)) ^ 2 = 1 / (4 * α) := by field_simp; ring
  have he' : 1 / (2 * α) = 2 * (1 / (4 * α)) := by field_simp; ring
  rw [he, he']
  linarith

theorem radial_coercivity_at_optimal_radius {N : ℕ} {α₃ : ℝ} (hα : 0 < α₃)
    (bp : E N) (C2 : E N →L[ℝ] E N →L[ℝ] E N)
    (hcubic : ∀ u : E N, |(1 / 2 : ℝ) * ⟪C2 u u, u⟫_ℝ| ≤ α₃ * ‖u‖ ^ 3)
    (hmargin : 4 * α₃ * ‖bp‖ < 1) :
    ∀ t ∈ sphere (0 : E N) (1 / (2 * α₃)), 0 < ⟪quadraticResidual bp C2 t, t⟫_ℝ :=
  radial_coercivity_of_cubic_bound (by positivity) bp C2 hcubic (optimal_radius_margin hα hmargin)

theorem ccd_exists_zero_of_cubic_bound {N : ℕ} [NeZero N] {α₃ : ℝ} (hα : 0 < α₃)
    (bp : E N) (C2 : E N →L[ℝ] E N →L[ℝ] E N)
    (hcubic : ∀ u : E N, |(1 / 2 : ℝ) * ⟪C2 u u, u⟫_ℝ| ≤ α₃ * ‖u‖ ^ 3)
    (hmargin : 4 * α₃ * ‖bp‖ < 1) :
    ∃ t ∈ ball (0 : E N) (1 / (2 * α₃)), quadraticResidual bp C2 t = 0 :=
  brouwer_exists_zero_of_acute_angle (by positivity) (contDiff_quadraticResidual bp C2)
    (radial_coercivity_at_optimal_radius hα bp C2 hcubic hmargin)

/-- Transpose the output against each input in turn and average the resulting bilinear maps. -/
def gaugeTranspose {N : ℕ} (C2 : E N →L[ℝ] E N →L[ℝ] E N) :
    E N →L[ℝ] E N →L[ℝ] E N :=
  let a := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E N) (F := E N)
  let adj : (E N →L[ℝ] E N) →L[ℝ] E N →L[ℝ] E N :=
    { toFun := a
      map_add' := a.map_add
      map_smul' := fun r L => a.map_smulₛₗ r L
      cont := a.continuous }
  (1 / 2 : ℝ) • ((adj.comp C2.flip).flip + adj.comp C2)

theorem gaugeTranspose_inner {N : ℕ} (C2 : E N →L[ℝ] E N →L[ℝ] E N) (u v w : E N) :
    ⟪gaugeTranspose C2 u v, w⟫_ℝ =
      (1 / 2 : ℝ) * (⟪C2 w v, u⟫_ℝ + ⟪C2 u w, v⟫_ℝ) := by
  change ⟪(1 / 2 : ℝ) • ((C2.flip v).adjoint u + (C2 u).adjoint v), w⟫_ℝ = _
  rw [real_inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm u, real_inner_comm v]
  rfl

def gaugeShift {N : ℕ} (C2 : E N →L[ℝ] E N →L[ℝ] E N) (θ : ℝ) :
    E N →L[ℝ] E N →L[ℝ] E N :=
  (1 - θ) • C2 + θ • gaugeTranspose C2

theorem gauge_shift_cubic_eq {N : ℕ} (C2 : E N →L[ℝ] E N →L[ℝ] E N) (θ : ℝ) (u : E N) :
    ⟪gaugeShift C2 θ u u, u⟫_ℝ = ⟪C2 u u, u⟫_ℝ := by
  change ⟪(1 - θ) • C2 u u + θ • gaugeTranspose C2 u u, u⟫_ℝ = _
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, gaugeTranspose_inner]
  ring

/-- Gauge-shifted quadratic residual existence: any bilinear norm bound on `gaugeShift C2 θ`
with `2 * M * ‖bp‖ < 1` certifies a zero of the *original* `quadraticResidual bp C2` inside
`ball 0 (1 / M)` via `brouwer_exists_zero_of_acute_angle` (no interior Jacobian invertibility needed). -/
theorem ccd_exists_zero_of_gauge_shift_bound {N : ℕ} [NeZero N] {M : ℝ} (hM : 0 < M)
    (bp : E N) (C2 : E N →L[ℝ] E N →L[ℝ] E N) (θ : ℝ)
    (hbound : ∀ u, ‖gaugeShift C2 θ u u‖ ≤ M * ‖u‖ ^ 2)
    (hmargin : 2 * M * ‖bp‖ < 1) :
    ∃ t ∈ ball (0 : E N) (1 / M), quadraticResidual bp C2 t = 0 := by
  convert ccd_exists_zero_of_cubic_bound (α₃ := M / 2) (by positivity) bp C2 ?_ (by linarith) using 2
  · field_simp
  · intro u
    rw [← gauge_shift_cubic_eq C2 θ u, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      1 / 2 * |⟪gaugeShift C2 θ u u, u⟫_ℝ| ≤
          1 / 2 * (‖gaugeShift C2 θ u u‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 1 / 2 * ((M * ‖u‖ ^ 2) * ‖u‖) := by gcongr; exact hbound u
      _ = M / 2 * ‖u‖ ^ 3 := by ring

/-- Companion comparison lemma: any quadratic operator bound `‖C2 u u‖ ≤ L * ‖u‖^2`
automatically gives the cubic radial bound `|(1/2) * ⟪C2 u u, u⟫| ≤ (L / 2) * ‖u‖^3`,
so the radial coercivity threshold `4 * α₃ * β₀ < 1` is always at least as wide as `2 * L * β₀ < 1`. -/
theorem cubic_bound_of_quadratic_norm_bound {N : ℕ} {L : ℝ}
    (C2 : E N →L[ℝ] E N →L[ℝ] E N) (hbound : ∀ u, ‖C2 u u‖ ≤ L * ‖u‖ ^ 2) (u : E N) :
    |(1 / 2 : ℝ) * ⟪C2 u u, u⟫_ℝ| ≤ (L / 2) * ‖u‖ ^ 3 := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    1 / 2 * |⟪C2 u u, u⟫_ℝ| ≤ 1 / 2 * (‖C2 u u‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    _ ≤ 1 / 2 * ((L * ‖u‖ ^ 2) * ‖u‖) := by gcongr; exact hbound u
    _ = L / 2 * ‖u‖ ^ 3 := by ring

/-- Strict separation of threshold regions: whenever the cubic radial constant satisfies `2 * α₃ < M2`,
there exist residual norms `β₀ > 0` where `2 * M2 * β₀ > 1` while `4 * α₃ * β₀ < 1`. -/
theorem brouwer_strictly_improves_kantorovich {α₃ M2 : ℝ} (hα : 0 < α₃) (h : 2 * α₃ < M2) :
    ∃ β₀ > 0, 1 < 2 * M2 * β₀ ∧ 4 * α₃ * β₀ < 1 := by
  have hM : 0 < M2 := by linarith
  have hd : 1 / (2 * M2) < 1 / (4 * α₃) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨β₀, hlo, hhi⟩ := exists_between hd
  refine ⟨β₀, (by positivity : 0 < 1 / (2 * M2)).trans hlo, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity : 0 < 2 * M2)] at hlo
    simpa [mul_comm] using hlo
  · rw [lt_div_iff₀ (by positivity : 0 < 4 * α₃)] at hhi
    simpa [mul_comm] using hhi

/-- Concrete 2D sharp-norm separation: for the orthogonal quadratic coupling
`Q((x, y)) = (-x*y, x^2)` on `ℝ²`, the radial cubic projection vanishes identically (`α₃ = 0`),
while the exact sharp bilinear norm of `C₂(u, u) = 2 Q(u)` is `L = 2`. Hence for *every*
`bp : E 2` (including `‖bp‖ ≥ 1/4`, where even the exact sharp-norm Kantorovich condition
`2 * L * ‖bp‖ < 1` fails), `brouwer_exists_zero_of_acute_angle` certifies a real zero in
`ball 0 (‖bp‖ + 1)`. -/
theorem orthogonal_quadratic_beyond_sharp_kantorovich (bp : E 2) :
    let f : E 2 → E 2 := fun t =>
      bp + t + WithLp.toLp 2 ![-(t.ofLp 0 * t.ofLp 1), (t.ofLp 0) ^ 2]
    ∃ t ∈ ball (0 : E 2) (‖bp‖ + 1), f t = 0 := by
  intro f
  have hR : 0 < ‖bp‖ + 1 := by positivity
  have hq : ContDiff ℝ 1 (fun t : E 2 =>
      WithLp.toLp 2 ![-(t.ofLp 0 * t.ofLp 1), (t.ofLp 0) ^ 2]) := by
    let e := EuclideanSpace.equiv (Fin 2) ℝ
    have hcomp : ContDiff ℝ 1 (fun t : E 2 => ![-(t.ofLp 0 * t.ofLp 1), (t.ofLp 0) ^ 2]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · change ContDiff ℝ 1 (fun t : E 2 => -(e t 0 * e t 1))
        exact (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).comp e.contDiff).mul
          ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).comp e.contDiff)).neg
      · change ContDiff ℝ 1 (fun t : E 2 => (e t 0) ^ 2)
        exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).comp e.contDiff).pow 2
    exact e.symm.contDiff.comp hcomp
  have hf : ContDiff ℝ 1 f := (contDiff_const.add contDiff_id).add hq
  apply brouwer_exists_zero_of_acute_angle hR hf
  intro x hx
  have hnx : ‖x‖ = ‖bp‖ + 1 := mem_sphere_zero_iff_norm.mp hx
  have horth : ⟪WithLp.toLp 2 ![-(x.ofLp 0 * x.ofLp 1), (x.ofLp 0) ^ 2], x⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hinner : ⟪f x, x⟫_ℝ = ⟪bp, x⟫_ℝ + ‖x‖ ^ 2 := by
    dsimp only [f]
    rw [inner_add_left, inner_add_left, horth, add_zero, real_inner_self_eq_norm_sq]
  rw [hinner, hnx]
  have hcs : -(‖bp‖ * (‖bp‖ + 1)) ≤ ⟪bp, x⟫_ℝ := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm bp x)
    rwa [hnx] at this
  nlinarith [norm_nonneg bp]

/-- Minimal-basis H₂ global real existence on `(-1, 1)` for all `Δ > 0` and all `K ∈ ℝ`
(including `|K| ≥ Δ`, where exact Kantorovich fails), proved via `brouwer_exists_zero_of_acute_angle`. -/
theorem h2_global_brouwer_existence {Δ K : ℝ} (hΔ : 0 < Δ) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, CCFoldBifurcation.h2Residual Δ K t = 0 := by
  let e : E 1 ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let f (x : E 1) := e.symm (CCFoldBifurcation.h2Residual Δ K (e x))
  have hres : ContDiff ℝ 1 (CCFoldBifurcation.h2Residual Δ K) := by
    unfold CCFoldBifurcation.h2Residual
    fun_prop
  have hf : ContDiff ℝ 1 f :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hres.comp e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
  have hangle (x : E 1) (hx : x ∈ sphere 0 1) : 0 < ⟪f x, x⟫_ℝ := by
    have hn : |e x| = 1 := by
      rw [← Real.norm_eq_abs, e.norm_map, mem_sphere_zero_iff_norm.mp hx]
    have hsq : (e x) ^ 2 = 1 := by
      rw [← sq_abs, hn, one_pow]
    rw [← e.inner_map_map]
    change 0 < ⟪e (e.symm (CCFoldBifurcation.h2Residual Δ K (e x))), e x⟫_ℝ
    rw [e.apply_symm_apply, Real.inner_apply]
    unfold CCFoldBifurcation.h2Residual
    simp only [hsq, mul_one]
    have he : (K + 2 * Δ * e x - K) * e x = 2 * Δ := by
      calc
        _ = 2 * Δ * (e x) ^ 2 := by ring
        _ = _ := by rw [hsq, mul_one]
    rw [he]
    positivity
  obtain ⟨x, hx, he⟩ := brouwer_exists_zero_of_acute_angle (R := 1) (by norm_num) hf hangle
  have hnx : |e x| < 1 := by
    rw [← Real.norm_eq_abs, e.norm_map]
    exact mem_ball_zero_iff.mp hx
  exact ⟨e x, abs_lt.mp hnx, e.symm.injective (he.trans e.symm.map_zero.symm)⟩

/-- STO-3G rectangular H₄ (`R₂ = 2.6 a₀`, `m = 10`, `best_th = 0.665` in
`data/stage3_brouwer_benchmarks.json`: `β₀ ≈ 0.382566`, `M2 ≈ 1.765423`, `M2_th ≈ 1.236837`):
with conservatively downward-rounded lower bounds `(β_lo, M2_lo)` and upward-rounded upper bounds
`(β_hi, M_th_hi)`, the mode-1 flattened spectral-norm Kantorovich test fails (`1 < 2 * M2_lo * ‖bp‖`),
whereas `ccd_exists_zero_of_gauge_shift_bound` certifies a real CCD solution in `ball 0 (1 / M_th_hi)`. -/
theorem h4_rect_R26_beyond_flattened_kantorovich
    (bp : E 10) (C2 : E 10 →L[ℝ] E 10 →L[ℝ] E 10) (θ : ℝ)
    (hbp_lo : (38256 / 100000 : ℝ) ≤ ‖bp‖)
    (hbp_hi : ‖bp‖ ≤ (38257 / 100000 : ℝ))
    (hbound : ∀ u, ‖gaugeShift C2 θ u u‖ ≤ (12369 / 10000 : ℝ) * ‖u‖ ^ 2) :
    1 < 2 * (17654 / 10000 : ℝ) * ‖bp‖ ∧
      ∃ t ∈ ball (0 : E 10) (1 / (12369 / 10000 : ℝ)), quadraticResidual bp C2 t = 0 := by
  refine ⟨by nlinarith, ?_⟩
  exact ccd_exists_zero_of_gauge_shift_bound (M := 12369 / 10000) (by norm_num) bp C2 θ hbound
    (by nlinarith)

/-- STO-3G N₂ CAS(6e,6o) (`R = 2.14 a₀`, `m = 51`, `best_th = 0.265` in
`data/stage3_brouwer_benchmarks.json`: `β₀ ≈ 0.303273`, `M2 ≈ 1.732799`, `M2_th ≈ 1.450314`):
with conservatively rounded interval bounds, the mode-1 flattened spectral-norm Kantorovich test
fails (`1 < 2 * M2_lo * ‖bp‖`), whereas `ccd_exists_zero_of_gauge_shift_bound` certifies a real
CCD solution inside `ball 0 (1 / M_th_hi)`. -/
theorem n2_R214_beyond_flattened_kantorovich
    (bp : E 51) (C2 : E 51 →L[ℝ] E 51 →L[ℝ] E 51) (θ : ℝ)
    (hbp_lo : (30327 / 100000 : ℝ) ≤ ‖bp‖)
    (hbp_hi : ‖bp‖ ≤ (30328 / 100000 : ℝ))
    (hbound : ∀ u, ‖gaugeShift C2 θ u u‖ ≤ (14504 / 10000 : ℝ) * ‖u‖ ^ 2) :
    1 < 2 * (17327 / 10000 : ℝ) * ‖bp‖ ∧
      ∃ t ∈ ball (0 : E 51) (1 / (14504 / 10000 : ℝ)), quadraticResidual bp C2 t = 0 := by
  refine ⟨by nlinarith, ?_⟩
  exact ccd_exists_zero_of_gauge_shift_bound (M := 14504 / 10000) (by norm_num) bp C2 θ hbound
    (by nlinarith)

/-- STO-3G N₂ CAS(6e,6o) (`R = 2.16 a₀`, `m = 51`, `best_th = 0.285` in
`data/stage3_brouwer_benchmarks.json`: `β₀ ≈ 0.309396`, `M2 ≈ 1.833619`, `M2_th ≈ 1.512613`):
with conservatively rounded interval bounds, the mode-1 flattened spectral-norm Kantorovich test
fails (`1 < 2 * M2_lo * ‖bp‖`), whereas `ccd_exists_zero_of_gauge_shift_bound` certifies a real
CCD solution inside `ball 0 (1 / M_th_hi)`. -/
theorem n2_R216_beyond_flattened_kantorovich
    (bp : E 51) (C2 : E 51 →L[ℝ] E 51 →L[ℝ] E 51) (θ : ℝ)
    (hbp_lo : (30939 / 100000 : ℝ) ≤ ‖bp‖)
    (hbp_hi : ‖bp‖ ≤ (30940 / 100000 : ℝ))
    (hbound : ∀ u, ‖gaugeShift C2 θ u u‖ ≤ (15127 / 10000 : ℝ) * ‖u‖ ^ 2) :
    1 < 2 * (18336 / 10000 : ℝ) * ‖bp‖ ∧
      ∃ t ∈ ball (0 : E 51) (1 / (15127 / 10000 : ℝ)), quadraticResidual bp C2 t = 0 := by
  refine ⟨by nlinarith, ?_⟩
  exact ccd_exists_zero_of_gauge_shift_bound (M := 15127 / 10000) (by norm_num) bp C2 θ hbound
    (by nlinarith)

/-! ## Finite coverings of regular homotopy zeros -/

def homotopyZeroSet {N : ℕ} (F : ℝ × E N → E N) (R s : ℝ) : Set (E N) :=
  {x ∈ ball 0 R | F (s, x) = 0}

def sliceDerivative {N : ℕ} (F : ℝ × E N → E N) (p : ℝ × E N) : E N →L[ℝ] E N :=
  fderiv ℝ (fun y => F (p.1, y)) p.2

private theorem sliceDerivative_eq {N : ℕ} {F : ℝ × E N → E N} (hF : ContDiff ℝ 1 F)
    (p : ℝ × E N) :
    sliceDerivative F p = (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (E N)) := by
  have hd : HasFDerivAt (fun x : E N => (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ (E N)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact ((hF.differentiable one_ne_zero p).hasFDerivAt.comp p.2 hd).fderiv

private theorem continuous_sliceDet {N : ℕ} {F : ℝ × E N → E N} (hF : ContDiff ℝ 1 F) :
    Continuous fun p => (sliceDerivative F p).det := by
  simp only [sliceDerivative_eq hF]
  exact ContinuousLinearMap.continuous_det.comp
    ((hF.continuous_fderiv one_ne_zero).clm_comp continuous_const)

private abbrev Parameter := Icc (0 : ℝ) 1

private def zeroFamily {N : ℕ} (F : ℝ × E N → E N) (W : Set (ℝ × E N)) :
    Set (ℝ × E N) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p ∈ W ∧ F p = 0}

private def zeroProjection {N : ℕ} (F : ℝ × E N → E N) (W : Set (ℝ × E N))
    (p : zeroFamily F W) : Parameter := ⟨p.1.1, p.2.1⟩

private theorem zeroProjection_continuous {N : ℕ} (F : ℝ × E N → E N)
    (W : Set (ℝ × E N)) : Continuous (zeroProjection F W) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

private theorem zeroProjection_localHomeomorph {N : ℕ} {F : ℝ × E N → E N}
    (hF : ContDiff ℝ 1 F) {W : Set (ℝ × E N)} (hW : IsOpen W)
    (hreg : ∀ p ∈ zeroFamily F W, (sliceDerivative F p).det ≠ 0) :
    IsLocalHomeomorph (zeroProjection F W) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  let H (p : ℝ × E N) := (p.1, F p)
  have hH : ContDiff ℝ 1 H := contDiff_fst.prodMk hF
  let L := (ContinuousLinearMap.fst ℝ ℝ (E N)).prod (fderiv ℝ F z.1)
  have hL : HasFDerivAt H L z.1 :=
    (ContinuousLinearMap.fst ℝ ℝ (E N)).hasFDerivAt.prodMk
      (hF.differentiable one_ne_zero z.1).hasFDerivAt
  have hLin : Injective L := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have hv₁ : v.1 = 0 := congrArg Prod.fst hv
    have hv₂ : fderiv ℝ F z.1 v = 0 := congrArg Prod.snd hv
    have hv' : (0, v.2) = v := Prod.ext hv₁.symm rfl
    have hker : sliceDerivative F z.1 v.2 = 0 := by
      rw [sliceDerivative_eq hF]
      change fderiv ℝ F z.1 (0, v.2) = 0
      rwa [hv']
    let e' := derivativeEquiv (sliceDerivative F z.1) (hreg z.1 z.2)
    have he' : e' v.2 = e' 0 := by
      rw [map_zero]
      simpa only [e', ← ContinuousLinearEquiv.coe_coe, derivativeEquiv_toCLM] using hker
    exact Prod.ext hv₁ (e'.injective he')
  let eL := derivativeEquiv L (det_ne_zero_of_injective hLin)
  have hs : HasStrictFDerivAt H (eL : (ℝ × E N) →L[ℝ] (ℝ × E N)) z.1 := by
    simpa only [eL, derivativeEquiv_toCLM, hL.fderiv] using hH.contDiffAt.hasStrictFDerivAt_fderiv
      (x := z.1) one_ne_zero
  let e := (hs.toOpenPartialHomeomorph H).restrOpen W hW
  have he (p : ℝ × E N) : e p = H p := rfl
  have heW : e.source ⊆ W := inter_subset_right
  have hz : z.1 ∈ e.source := ⟨hs.mem_toOpenPartialHomeomorph_source, z.2.2.1⟩
  let U : Set (zeroFamily F W) := Subtype.val ⁻¹' e.source
  let j (s : Parameter) : ℝ × E N := (s.1, 0)
  have hj : Continuous j := continuous_subtype_val.prodMk continuous_const
  let V : Set Parameter := j ⁻¹' e.target
  have hU : IsOpen U := e.open_source.preimage continuous_subtype_val
  have hV : IsOpen V := e.open_target.preimage hj
  have hforward (p : U) : zeroProjection F W p.1 ∈ V := by
    have hmap := e.map_source p.2
    rw [he] at hmap
    change (p.1.1.1, F p.1.1) ∈ e.target at hmap
    change (p.1.1.1, 0) ∈ e.target
    simpa only [p.1.2.2.2] using hmap
  have hback (s : V) : e.symm (j s.1) ∈ zeroFamily F W := by
    have her := e.right_inv s.2
    rw [he] at her
    exact ⟨(congrArg Prod.fst her).symm ▸ s.1.2, heW (e.map_target s.2), congrArg Prod.snd her⟩
  let chart : U ≃ₜ V :=
    { toFun := fun p => ⟨zeroProjection F W p.1, hforward p⟩
      invFun := fun s => ⟨⟨e.symm (j s.1), hback s⟩, e.map_target s.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        change e.symm (j (zeroProjection F W p.1)) = p.1.1
        have heq : j (zeroProjection F W p.1) = e p.1.1 :=
          Prod.ext rfl p.1.2.2.2.symm
        rw [heq, e.left_inv p.2]
      right_inv := fun s => by
        apply Subtype.ext
        apply Subtype.ext
        have her := e.right_inv s.2
        rw [he] at her
        exact congrArg Prod.fst her
      continuous_toFun := ((zeroProjection_continuous F W).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        exact (e.continuousOn_symm.comp_continuous (hj.comp continuous_subtype_val)
          (fun s : V => s.2)).subtype_mk _ |>.subtype_mk _ }
  exact ⟨U, hU.mem_nhds hz, hV.isOpenEmbedding_subtypeVal.comp chart.isOpenEmbedding⟩

private theorem covering_fibers {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    {p : X → Y} (hp : IsCoveringMap p) :
    (∀ y : Y, (p ⁻¹' {y}).Finite) ∧ ∀ y z : Y, (p ⁻¹' {y}).ncard = (p ⁻¹' {z}).ncard := by
  have hfinite (y : Y) : (p ⁻¹' {y}).Finite := by
    let _ : DiscreteTopology (p ⁻¹' {y}) := (hp y).discreteTopology_fiber
    let _ : CompactSpace (p ⁻¹' {y}) :=
      isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hp.continuous).isCompact
    exact finite_coe_iff.mp finite_of_compact_of_discrete
  refine ⟨hfinite, ?_⟩
  have hl : IsLocallyConstant (fun y : Y => (p ⁻¹' {y}).ncard) :=
    (IsLocallyConstant.iff_exists_open _).2 fun y => by
      obtain ⟨hd, U, hyU, hU, hpU, H, hH⟩ := hp y
      refine ⟨U, hU, hyU, fun z hz => ?_⟩
      have hz' : IsEvenlyCovered p z (p ⁻¹' {y}) := ⟨hd, U, hz, hU, hpU, H, hH⟩
      simpa using (Nat.card_congr hz'.fiberHomeomorph.toEquiv).symm
  obtain ⟨n, hn⟩ := hl.exists_eq_const
  intro y z
  exact (congrFun hn y).trans (congrFun hn z).symm

private theorem regular_zero_fibers {N : ℕ} {F : ℝ × E N → E N} (hF : ContDiff ℝ 1 F)
    {W : Set (ℝ × E N)} (hW : IsOpen W) (hcompact : IsCompact (zeroFamily F W))
    (hreg : ∀ p ∈ zeroFamily F W, (sliceDerivative F p).det ≠ 0) :
    let Z (s : ℝ) : Set (E N) := {x | (s, x) ∈ W ∧ F (s, x) = 0}
    (∀ s ∈ Icc (0 : ℝ) 1, (Z s).Finite) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (Z s).ncard = (Z 0).ncard := by
  dsimp only
  let _ : CompactSpace (zeroFamily F W) := isCompact_iff_compactSpace.mp hcompact
  let _ : PreconnectedSpace Parameter := isPreconnected_iff_preconnectedSpace.mp
    (convex_Icc (0 : ℝ) 1).isPreconnected
  have hp : IsCoveringMap (zeroProjection F W) :=
    isLocalHomeomorph_iff_isCoveringMap.mp (zeroProjection_localHomeomorph hF hW hreg)
  obtain ⟨hfin, hcard⟩ := covering_fibers hp
  let e (s : Parameter) :
      {x : E N | (s.1, x) ∈ W ∧ F (s.1, x) = 0} ≃ (zeroProjection F W ⁻¹' {s}) :=
    { toFun := fun x => ⟨⟨(s.1, x.1), s.2, x.2⟩, rfl⟩
      invFun := fun p => ⟨p.1.1.2, by
        have he : p.1.1.1 = s.1 := congrArg Subtype.val p.2
        rw [← he]
        exact p.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (congrArg Subtype.val p.2).symm rfl }
  constructor
  · intro s hs
    let _ : Finite (zeroProjection F W ⁻¹' {⟨s, hs⟩}) := (hfin ⟨s, hs⟩).to_subtype
    exact finite_coe_iff.mp (Finite.of_injective (e ⟨s, hs⟩) (e ⟨s, hs⟩).injective)
  · intro s hs
    let zero : Parameter := ⟨0, by simp⟩
    exact (Nat.card_congr (e ⟨s, hs⟩)).trans
      ((hcard ⟨s, hs⟩ zero).trans (Nat.card_congr (e zero)).symm)

private theorem compact_homotopyZeros {N : ℕ} {F : ℝ × E N → E N} {R : ℝ} (hF : Continuous F)
    (hbdy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E N) R, F (s, x) ≠ 0) :
    IsCompact (zeroFamily F {p | p.2 ∈ ball (0 : E N) R}) := by
  have he : zeroFamily F {p | p.2 ∈ ball (0 : E N) R} =
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E N) R) ∩ F ⁻¹' {0} := by
    ext p
    constructor
    · exact fun hp => ⟨⟨hp.1, ball_subset_closedBall hp.2.1⟩, hp.2.2⟩
    · intro hp
      have hx : p.2 ∈ ball (0 : E N) R ∪ sphere 0 R :=
        (ball_union_sphere (x := (0 : E N)) (ε := R)).symm ▸ hp.1.2
      exact ⟨hp.1.1, hx.resolve_right (fun h => hbdy p.1 hp.1.1 p.2 h hp.2), hp.2⟩
  rw [he]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right (isClosed_singleton.preimage hF)

private theorem homotopy_fibers {N : ℕ} {F : ℝ × E N → E N} {R : ℝ} (hF : ContDiff ℝ 1 F)
    (hbdy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E N) R, F (s, x) ≠ 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : E N) R, F (s, x) = 0 →
      (sliceDerivative F (s, x)).det ≠ 0) :
    (∀ s ∈ Icc (0 : ℝ) 1, (homotopyZeroSet F R s).Finite) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (homotopyZeroSet F R s).ncard = (homotopyZeroSet F R 0).ncard :=
  regular_zero_fibers hF (isOpen_ball.preimage continuous_snd) (compact_homotopyZeros hF.continuous hbdy)
    (fun p hp => hreg p.1 hp.1 p.2 hp.2.1 hp.2.2)

theorem homotopy_zeroSet_finite {N : ℕ} {F : ℝ × E N → E N} {R : ℝ} (hF : ContDiff ℝ 1 F)
    (hbdy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E N) R, F (s, x) ≠ 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : E N) R, F (s, x) = 0 →
      (sliceDerivative F (s, x)).det ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (homotopyZeroSet F R s).Finite :=
  (homotopy_fibers hF hbdy hreg).1 s hs

theorem homotopy_root_count_constant {N : ℕ} {F : ℝ × E N → E N} {R : ℝ} (hF : ContDiff ℝ 1 F)
    (hbdy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E N) R, F (s, x) ≠ 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : E N) R, F (s, x) = 0 →
      (sliceDerivative F (s, x)).det ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (homotopyZeroSet F R s).ncard = (homotopyZeroSet F R 0).ncard :=
  (homotopy_fibers hF hbdy hreg).2 s hs

private def positiveZeros {N : ℕ} (F : ℝ × E N → E N) (R s : ℝ) : Set (E N) :=
  {x ∈ homotopyZeroSet F R s | 0 < (sliceDerivative F (s, x)).det}

private theorem positive_root_count_constant {N : ℕ} {F : ℝ × E N → E N} {R : ℝ}
    (hF : ContDiff ℝ 1 F)
    (hbdy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E N) R, F (s, x) ≠ 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : E N) R, F (s, x) = 0 →
      (sliceDerivative F (s, x)).det ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (positiveZeros F R s).ncard = (positiveZeros F R 0).ncard := by
  let d (p : ℝ × E N) := (sliceDerivative F p).det
  let W : Set (ℝ × E N) := {p | p.2 ∈ ball (0 : E N) R ∧ 0 < d p}
  have hd : Continuous d := continuous_sliceDet hF
  have hW : IsOpen W := by
    change IsOpen (Prod.snd ⁻¹' ball (0 : E N) R ∩ {p | 0 < d p})
    exact (isOpen_ball.preimage continuous_snd).inter (isOpen_lt continuous_const hd)
  have he : zeroFamily F W = zeroFamily F {p | p.2 ∈ ball (0 : E N) R} ∩ {p | 0 ≤ d p} := by
    ext p
    constructor
    · exact fun hp => ⟨⟨hp.1, hp.2.1.1, hp.2.2⟩, hp.2.1.2.le⟩
    · intro hp
      exact ⟨hp.1.1, ⟨hp.1.2.1, lt_of_le_of_ne hp.2
        (hreg p.1 hp.1.1 p.2 hp.1.2.1 hp.1.2.2).symm⟩, hp.1.2.2⟩
  have hc : IsCompact (zeroFamily F W) := by
    rw [he]
    exact (compact_homotopyZeros hF.continuous hbdy).inter_right (isClosed_le continuous_const hd)
  have hr := (regular_zero_fibers hF hW hc
    (fun p hp => (hp.2.1.2 : 0 < d p).ne')).2 s hs
  have he' (t : ℝ) :
      {x : E N | (t, x) ∈ W ∧ F (t, x) = 0} = positiveZeros F R t := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  dsimp only at hr
  rw [he' s, he' 0] at hr
  exact hr

def homotopySignedDegree {N : ℕ} (F : ℝ × E N → E N) (R s : ℝ)
    (h : (homotopyZeroSet F R s).Finite) : ℤ :=
  ∑ x ∈ h.toFinset, if 0 < (sliceDerivative F (s, x)).det then (1 : ℤ) else -1

private theorem signedDegree_eq_counts {N : ℕ} {F : ℝ × E N → E N} {R s : ℝ}
    (h : (homotopyZeroSet F R s).Finite) :
    homotopySignedDegree F R s h =
      2 * ((positiveZeros F R s).ncard : ℤ) - ((homotopyZeroSet F R s).ncard : ℤ) := by
  classical
  let hp : (positiveZeros F R s).Finite := h.subset fun _ hx => hx.1
  have hfilter : h.toFinset.filter (fun x => 0 < (sliceDerivative F (s, x)).det) = hp.toFinset := by
    ext x
    simp [positiveZeros]
  unfold homotopySignedDegree
  simp_rw [show ∀ x : E N,
    (if 0 < (sliceDerivative F (s, x)).det then (1 : ℤ) else -1) =
      (if 0 < (sliceDerivative F (s, x)).det then (2 : ℤ) else 0) - 1 by
    intro x
    split <;> norm_num]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hfilter]
  simp [Set.ncard_eq_toFinset_card _ hp, Set.ncard_eq_toFinset_card _ h, mul_comm]

theorem homotopy_signed_degree_constant {N : ℕ} {F : ℝ × E N → E N} {R : ℝ} (hF : ContDiff ℝ 1 F)
    (hbdy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E N) R, F (s, x) ≠ 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : E N) R, F (s, x) = 0 →
      (sliceDerivative F (s, x)).det ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hₛ : (homotopyZeroSet F R s).Finite := homotopy_zeroSet_finite hF hbdy hreg hs)
    (h₀ : (homotopyZeroSet F R 0).Finite := homotopy_zeroSet_finite hF hbdy hreg (by simp)) :
    homotopySignedDegree F R s hₛ = homotopySignedDegree F R 0 h₀ := by
  rw [signedDegree_eq_counts, signedDegree_eq_counts, positive_root_count_constant hF hbdy hreg hs,
    homotopy_root_count_constant hF hbdy hreg hs]

def linearHomotopy {N : ℕ} (A : E N ≃L[ℝ] E N) (f : E N → E N) (p : ℝ × E N) : E N :=
  (1 - p.1) • A p.2 + p.1 • f p.2

private theorem linearHomotopy_boundary {N : ℕ} {R : ℝ} (hR : 0 < R)
    (A : E N ≃L[ℝ] E N) {f : E N → E N}
    (hangle : ∀ x ∈ sphere (0 : E N) R, 0 < ⟪A.symm (f x), x⟫_ℝ) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E N) R, linearHomotopy A f (s, x) ≠ 0 := by
  intro s hs x hx h
  have hn : 0 < ⟪x, x⟫_ℝ := by rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx]; positivity
  have he := congrArg (fun y : E N => ⟪A.symm y, x⟫_ℝ) h
  simp only [linearHomotopy, map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply, inner_add_left,
    real_inner_smul_left, map_zero, inner_zero_left] at he
  rcases eq_or_lt_of_le hs.1 with h₀ | h₀
  · exact hn.ne' (by simpa only [← h₀, sub_zero, one_mul, zero_mul, add_zero] using he)
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hn.le)
      (mul_pos h₀ (hangle x hx))).ne' he

private theorem linearHomotopy_slice_zero {N : ℕ} (A : E N ≃L[ℝ] E N)
    (f : E N → E N) (x : E N) : sliceDerivative (linearHomotopy A f) (0, x) = A.toContinuousLinearMap := by
  have h : (fun y => linearHomotopy A f (0, y)) = A := by funext y; simp [linearHomotopy]
  exact (congrArg (fun k => fderiv ℝ k x) h).trans A.toContinuousLinearMap.hasFDerivAt.fderiv

private theorem linearHomotopy_slice_one {N : ℕ} (A : E N ≃L[ℝ] E N)
    (f : E N → E N) (x : E N) : sliceDerivative (linearHomotopy A f) (1, x) = fderiv ℝ f x := by
  have h : (fun y => linearHomotopy A f (1, y)) = f := by funext y; simp [linearHomotopy]
  exact congrArg (fun k => fderiv ℝ k x) h

/-- Ball-scoped uniqueness and Jacobian-sign preservation under a nonsingular linear homotopy:
if `f` is `C¹` globally, satisfies acute-angle coercivity `⟪A⁻¹ f(x), x⟫ > 0` on `sphere 0 R`,
and the linear homotopy `(1 - s) A x + s f(x)` has nonsingular Jacobian at every zero in
`[0, 1] × ball 0 R`, then `f` has a unique zero in `ball 0 R` and `sgn(det Df(x)) = sgn(det A)`. -/
theorem global_uniqueness_of_nonsingular_linear_homotopy {N : ℕ} {R : ℝ} (hR : 0 < R)
    (A : E N ≃L[ℝ] E N) {f : E N → E N} (hf : ContDiff ℝ 1 f)
    (hangle : ∀ x ∈ sphere (0 : E N) R, 0 < ⟪A.symm (f x), x⟫_ℝ)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : E N) R, linearHomotopy A f (s, x) = 0 →
      (sliceDerivative (linearHomotopy A f) (s, x)).det ≠ 0) :
    ∃ x ∈ ball (0 : E N) R, f x = 0 ∧
      (∀ y ∈ ball (0 : E N) R, f y = 0 → y = x) ∧
      0 < (fderiv ℝ f x).det * (A.toContinuousLinearMap).det := by
  let F := linearHomotopy A f
  have hF : ContDiff ℝ 1 F := by
    unfold F linearHomotopy
    exact ((contDiff_const.sub contDiff_fst).smul (A.toContinuousLinearMap.contDiff.comp contDiff_snd)).add
      (contDiff_fst.smul (hf.comp contDiff_snd))
  have hbdy := linearHomotopy_boundary hR A hangle
  have hzero : homotopyZeroSet F R 0 = {0} := by
    ext y
    simp [homotopyZeroSet, F, linearHomotopy]
    rintro rfl
    simpa using hR
  have hcard := homotopy_root_count_constant hF hbdy hreg (s := 1) (by simp)
  rw [hzero, ncard_singleton] at hcard
  obtain ⟨x, hx⟩ := ncard_eq_one.mp hcard
  have hx' : x ∈ homotopyZeroSet F R 1 := hx.symm ▸ mem_singleton x
  have hxe : f x = 0 := by simpa [F, linearHomotopy] using hx'.2
  refine ⟨x, hx'.1, hxe, ?_, ?_⟩
  · intro y hy hye
    have : y ∈ homotopyZeroSet F R 1 := ⟨hy, by simpa [F, linearHomotopy] using hye⟩
    rwa [hx, mem_singleton_iff] at this
  · have hA : A.toContinuousLinearMap.det ≠ 0 := det_ne_zero_of_injective A.injective
    have hfx := hreg 1 (by simp) x hx'.1 hx'.2
    rw [linearHomotopy_slice_one] at hfx
    have hs := homotopy_signed_degree_constant hF hbdy hreg (s := 1) (by simp)
    have hs' : (if 0 < (fderiv ℝ f x).det then (1 : ℤ) else -1) =
        if 0 < A.toContinuousLinearMap.det then (1 : ℤ) else -1 := by
      have hfin₁ := homotopy_zeroSet_finite hF hbdy hreg (s := 1) (by simp)
      have hfin₀ := homotopy_zeroSet_finite hF hbdy hreg (s := 0) (by simp)
      have ht₁ : hfin₁.toFinset = {x} := by ext y; simp [hx]
      have ht₀ : hfin₀.toFinset = {0} := by ext y; simp [hzero]
      unfold homotopySignedDegree at hs
      simpa only [ht₁, ht₀, Finset.sum_singleton, F, linearHomotopy_slice_one,
        linearHomotopy_slice_zero] using hs
    by_cases ha : 0 < A.toContinuousLinearMap.det
    · have hf' : 0 < (fderiv ℝ f x).det := by
        by_contra hn
        simp [ha, hn] at hs'
      exact mul_pos hf' ha
    · have hf' : ¬ 0 < (fderiv ℝ f x).det := by
        intro hn
        simp [ha, hn] at hs'
      exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hf') hfx)
        (lt_of_le_of_ne (le_of_not_gt ha) hA)

/-- Singularity obstruction along the linear homotopy: under acute-angle coercivity on
`sphere 0 R`, if a globally `C¹` map `f` either has at least two distinct zeros in `ball 0 R`
or has a zero with `det Df(x) * det A < 0`, then the linear homotopy `(1 - s) A x + s f(x)`
must pass through a singular zero `(s, x) ∈ (0, 1] × ball 0 R` with `det D_x F(s, x) = 0`. -/
theorem singularity_hypersurface_obstruction {N : ℕ} {R : ℝ} (hR : 0 < R)
    (A : E N ≃L[ℝ] E N) {f : E N → E N} (hf : ContDiff ℝ 1 f)
    (hangle : ∀ x ∈ sphere (0 : E N) R, 0 < ⟪A.symm (f x), x⟫_ℝ)
    (h : (∃ x ∈ ball (0 : E N) R, ∃ y ∈ ball (0 : E N) R, x ≠ y ∧ f x = 0 ∧ f y = 0) ∨
      (∃ x ∈ ball (0 : E N) R, f x = 0 ∧ (fderiv ℝ f x).det * A.toContinuousLinearMap.det < 0)) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∃ x ∈ ball (0 : E N) R, linearHomotopy A f (s, x) = 0 ∧
      (sliceDerivative (linearHomotopy A f) (s, x)).det = 0 := by
  by_contra! hn
  have hreg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : E N) (hx : x ∈ ball 0 R)
      (hx₀ : linearHomotopy A f (s, x) = 0) :
      (sliceDerivative (linearHomotopy A f) (s, x)).det ≠ 0 := by
    rcases eq_or_lt_of_le hs.1 with h₀ | h₀
    · subst s
      rw [linearHomotopy_slice_zero]
      exact det_ne_zero_of_injective A.injective
    · exact hn s ⟨h₀, hs.2⟩ x hx hx₀
  obtain ⟨z, _, _, huniq, hsign⟩ :=
    global_uniqueness_of_nonsingular_linear_homotopy hR A hf hangle hreg
  rcases h with ⟨x, hx, y, hy, hxy, he, he'⟩ | ⟨x, hx, he, hneg⟩
  · exact hxy ((huniq x hx he).trans (huniq y hy he').symm)
  · exact hneg.not_gt (huniq x hx he ▸ hsign)

end W4_CoupledCluster.CCGlobalTopology
