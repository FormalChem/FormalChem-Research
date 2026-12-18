import Conjectures.LJCrystallization.Lean.LJ2DAnalyticBridgeAndUniqueness

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set LJBochnerKernel LJMod36AtomicCert LJ2DAnalyticBridgeAndUniqueness
open scoped Topology BigOperators

noncomputable section
namespace LJPeriodicUniquenessBridge

/-! Strict transfer at a deleted jet and one-sided transfer at the origin. -/

theorem deleted_jet_strict_pos {J F R : ℝ → ℝ} {m v M : ℝ}
    (hJ : J (m + v) = F (m + v) + R (m + v))
    (hf : CurvatureBound R (uIcc m (m + v)) M) (h0 : R m = 0) (h1 : deriv R m = 0)
    (_hv : v ≠ 0) (hF : M * v ^ 2 < F (m + v)) : 0 < J (m + v) := by
  linarith [(abs_le.mp (deleted_jet_abs_le hf h0 h1)).1]

theorem unbounded_tail_strict_pos {J R : ℝ → ℝ} {s m M C B : ℝ}
    (hC : 0 < C) (hJ : J s = C * sineProduct s + R s)
    (hf : CurvatureBound R (uIcc m s) M) (h0 : R m = 0) (h1 : deriv R m = 0)
    (hs : s ≠ m) (hp : B * (s - m) ^ 2 ≤ sineProduct s) (hbar : M < C * B) :
    0 < J s := by
  have hv := sub_ne_zero.mpr hs
  have hlt : M * (s - m) ^ 2 < C * sineProduct s := by
    calc
      _ < C * B * (s - m) ^ 2 := mul_lt_mul_of_pos_right hbar (sq_pos_of_ne_zero hv)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp hC.le
  simpa only [add_sub_cancel] using
    deleted_jet_strict_pos (J := J) (F := fun t => C * sineProduct t) (v := s - m)
      (by simpa only [add_sub_cancel] using hJ) (by simpa only [add_sub_cancel] using hf)
      h0 h1 hv (by simpa only [add_sub_cancel] using hlt)

theorem strict_tail_margins :
    firstTailRemainder < C_abs * 3 ∧ lastTailRemainder < C_abs * (54/1000) := by
  norm_num [firstTailRemainder, lastTailRemainder, C_abs]

/-- Only the remainder needs smoothness at the endpoints. -/
theorem origin_slope_transfer_nonneg_right {J F R : ℝ → ℝ} {δ M α : ℝ}
    (hδ1 : δ ≤ 1) (hJ : ∀ t ∈ Icc 0 δ, J t = F t + R t) (h0 : J 0 = 0)
    (h1 : deriv R 1 = 0) (hf : CurvatureBound R (Icc 0 1) M)
    (hc : ContinuousOn F (Icc 0 δ))
    (hd : ∀ t ∈ Ioo 0 δ, HasDerivAt F (deriv F t) t ∧ α ≤ deriv F t)
    (hα : 2 * M ≤ α) : ∀ s ∈ Icc 0 δ, 0 ≤ J s := by
  intro s hs
  rcases hs.1.eq_or_lt with he | hs0
  · rw [← he, h0]
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 δ := Icc_subset_Icc_right hs.2
  have hsub' : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right (hs.2.trans hδ1)
  have hR (t) (ht : t ∈ Icc 0 s) := (hf.smooth t (hsub' ht)).differentiableAt (by decide)
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (fun x => F x + R x)
    (fun x => deriv F x + deriv R x) hs0
    ((hc.mono hsub).add (fun x hx => (hR x hx).continuousAt.continuousWithinAt))
    (fun x hx => (hd x ⟨hx.1, hx.2.trans_le hs.2⟩).1.add
      (hR x (Ioo_subset_Icc_self hx)).hasDerivAt)
  have ht1 := ht.2.trans_le (hs.2.trans hδ1)
  have hD (x) (hx : x ∈ Icc t 1) : DifferentiableAt ℝ (deriv R) x :=
    ((hf.smooth x ⟨ht.1.le.trans hx.1, hx.2⟩).derivWithin (m := 1)
      (by decide)).differentiableAt (by decide)
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope (deriv R) (deriv (deriv R)) ht1
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hD x (Ioo_subset_Icc_self hx)).hasDerivAt)
  have hb := hf.bound u ⟨ht.1.le.trans hu.1.le, hu.2.le⟩
  have hupp := (abs_le.mp hb).2
  rw [hu', h1, div_le_iff₀ (sub_pos.mpr ht1)] at hupp
  rw [← hJ s hs, ← hJ 0 (hsub (left_mem_Icc.mpr hs0.le)), h0, sub_zero, sub_zero,
    eq_div_iff hs0.ne'] at h
  rw [← h]
  exact mul_nonneg (by
    linarith [(hd t ⟨ht.1, ht.2.trans_le hs.2⟩).2,
      mul_nonneg ((abs_nonneg _).trans hb) ht.1.le]) hs0.le

theorem origin_primal_strict_pos {JR F R : ℝ → ℝ} {s M : ℝ} (hs : s ∈ Ioc 0 (1/25))
    (hJ : JR s = F s + R s) (hf : CurvatureBound R (Icc 0 1) M)
    (h0 : R 1 = 0) (h1 : deriv R 1 = 0) (hF : M * (1 - s) ^ 2 < F s) : 0 < JR s := by
  have hs1 : s < 1 := by linarith [hs.2]
  have hseg : uIcc 1 (1 + (s - 1)) ⊆ Icc 0 1 := by
    rw [add_sub_cancel]
    exact uIcc_subset_Icc (right_mem_Icc.mpr zero_le_one) ⟨hs.1.le, hs1.le⟩
  have hR : CurvatureBound R (uIcc 1 (1 + (s - 1))) M :=
    ⟨fun x hx => hf.smooth x (hseg hx), fun x hx => hf.bound x (hseg hx)⟩
  simpa only [add_sub_cancel] using
    deleted_jet_strict_pos (J := JR) (F := F) (v := s - 1)
      (by simpa only [add_sub_cancel] using hJ) hR h0 h1 (sub_ne_zero.mpr hs1.ne)
      (by rw [add_sub_cancel, sub_sq_comm]; exact hF)

/-- Evaluate the positive definite kernel on the rescaled configuration. -/
theorem bochner_lj_rescaled_excess_ge {N : ℕ} (hN : 0 < N) (X : Fin N → Point2)
    (_hX : CollisionFree X) (ℓ : ℝ) (_hℓ : 0 < ℓ) (g ghat : Point2 → ℝ)
    (hint : Integrable ghat) (hpos : ∀ ξ, 0 ≤ ghat ξ)
    (hinv : ∀ u, g u = ∫ ξ, ghat ξ * Real.cos (2 * Real.pi * inner ℝ u ξ)) :
    (1 / (2 * N : ℝ)) * (∑ i, ∑ j with j ≠ i,
      (ljPotential ‖X i - X j‖ - g (ℓ⁻¹ • (X i - X j)))) ≤
      ljEnergy X / N - (-(1 / 2 : ℝ) * g 0) := by
  let Y (i : Fin N) := ℓ⁻¹ • X i
  have h := bochner_double_sum_nonneg Y g ghat hint hpos hinv
  have hrow (i : Fin N) : (∑ j, g (Y i - Y j)) =
      (∑ j with j ≠ i, g (Y i - Y j)) + g 0 := by
    simp [Finset.filter_ne']
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  simp only [Y, ← smul_sub] at h
  rw [ljEnergy_eq_half_offDiag_sum]
  simp only [Finset.sum_sub_distrib]
  field_simp [show (0 : ℝ) < N by exact_mod_cast hN]
  simp only [one_div]
  linarith

/-! Arbitrary full-rank periods and nonredundant motifs. -/

variable {M : ℕ} (C : PeriodicConfiguration M)

def periodicSite (i : Fin M) (m n : ℤ) : Point2 :=
  C.motif i + (m : ℝ) • C.periods 0 + (n : ℝ) • C.periods 1

theorem mem_sites_iff_periodicSite (x : Point2) :
    x ∈ C.sites ↔ ∃ i m n, x = periodicSite C i m n := Iff.rfl

theorem periodicSite_injective :
    Function.Injective (fun p : Fin M × ℤ × ℤ => periodicSite C p.1 p.2.1 p.2.2) := by
  rintro ⟨i, m, n⟩ ⟨j, r, s⟩ h
  change periodicSite C i m n = periodicSite C j r s at h
  unfold periodicSite at h
  have hij : i = j := by
    apply C.distinctCosets i j (r - m) (s - n)
    rw [Int.cast_sub, Int.cast_sub, sub_smul, sub_smul]
    linear_combination (norm := abel) h
  subst j
  have he (k : Fin 2) := congrArg (fun v => C.periods.equivFun v k) h
  have hm := he 0
  have hn := he 1
  simp [map_add, map_smul] at hm hn
  rw [hm, hn]

def periodicSiteEquiv : (Fin M × ℤ × ℤ) ≃ C.sites :=
  Equiv.ofBijective (fun p => ⟨periodicSite C p.1 p.2.1 p.2.2, p.1, p.2.1, p.2.2, rfl⟩)
    ⟨fun _ _ h => periodicSite_injective C (congrArg Subtype.val h), by
      rintro ⟨x, i, m, n, rfl⟩
      exact ⟨(i, m, n), rfl⟩⟩

/-- The norm of the coordinate map controls both period coefficients. -/
theorem periodic_periods_lower_bound :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ m n : ℤ, c0 * (|(m : ℝ)| + |(n : ℝ)|) ≤
      ‖(m : ℝ) • C.periods 0 + (n : ℝ) • C.periods 1‖ := by
  let L := C.periods.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(2 * ‖L‖ + 1)⁻¹, by positivity, ?_⟩
  intro m n
  let v := (m : ℝ) • C.periods 0 + (n : ℝ) • C.periods 1
  have h (k : Fin 2) : ‖C.periods.equivFun v k‖ ≤ ‖L‖ * ‖v‖ :=
    (norm_le_pi_norm _ k).trans (L.le_opNorm v)
  have hm : |(m : ℝ)| ≤ ‖L‖ * ‖v‖ := by
    simpa [v, Module.Basis.equivFun_self] using h 0
  have hn : |(n : ℝ)| ≤ ‖L‖ * ‖v‖ := by
    simpa [v, Module.Basis.equivFun_self] using h 1
  rw [inv_mul_le_iff₀ (by positivity)]
  change _ ≤ _ * ‖v‖
  linarith [norm_nonneg v]

private abbrev Offset := ℤ × ℤ

private def displacement (i j : Fin M) (d : Offset) :=
  C.motif i - periodicSite C j d.1 d.2

private theorem site_sub (i j : Fin M) (p q : Offset) :
    periodicSite C i p.1 p.2 - periodicSite C j q.1 q.2 = displacement C i j (q - p) := by
  simp only [displacement, periodicSite, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, sub_smul]
  abel

private theorem offset_norm_tendsto : Tendsto (fun d : Offset => ‖d‖) cofinite atTop := by
  rw [← cocompact_eq_cofinite, ← Metric.cobounded_eq_cocompact]
  exact tendsto_norm_cobounded_atTop

/-- For each pair of motif points, translation costs at least a fixed fraction
of the offset norm outside a finite set. -/
private theorem displacement_growth (i j : Fin M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : Offset in cofinite, c * ‖d‖ ≤ ‖displacement C i j d‖ := by
  obtain ⟨b, hb, h⟩ := periodic_periods_lower_bound C
  refine ⟨b / 2, by positivity, ?_⟩
  have ht := offset_norm_tendsto.const_mul_atTop (show 0 < b / 2 by positivity)
  filter_upwards [ht.eventually_ge_atTop ‖C.motif i - C.motif j‖] with d hd
  have hn : ‖d‖ ≤ |(d.1 : ℝ)| + |(d.2 : ℝ)| := by
    rw [Prod.norm_def, Int.norm_eq_abs, Int.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hlow := (mul_le_mul_of_nonneg_left hn hb.le).trans (h d.1 d.2)
  have he : (d.1 : ℝ) • C.periods 0 + (d.2 : ℝ) • C.periods 1 =
      C.motif i - C.motif j - displacement C i j d := by
    unfold displacement periodicSite
    abel
  rw [he] at hlow
  linarith [(hlow.trans (norm_sub_le _ _))]

private theorem sites_sub {x y : Point2} (hx : x ∈ C.sites) (hy : y ∈ C.sites) :
    ∃ i j d, x - y = displacement C i j d := by
  obtain ⟨i, m, n, rfl⟩ := (mem_sites_iff_periodicSite C x).mp hx
  obtain ⟨j, r, s, rfl⟩ := (mem_sites_iff_periodicSite C y).mp hy
  exact ⟨i, j, (r, s) - (m, n), site_sub C i j (m,n) (r,s)⟩

theorem periodic_sites_uniformly_discrete :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C.sites, ∀ y ∈ C.sites, x ≠ y → δ ≤ ‖x - y‖ := by
  have small : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i j d, displacement C i j d ≠ 0 →
      δ ≤ ‖displacement C i j d‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨c, hc, h⟩ := displacement_growth C i j
    have far : ∀ᶠ d : Offset in cofinite, 1 ≤ ‖displacement C i j d‖ :=
      ((offset_norm_tendsto.const_mul_atTop hc).eventually_ge_atTop 1).and h |>.mono
        fun d hd => hd.1.trans hd.2
    have near : ∀ᶠ δ : ℝ in 𝓝 0, ∀ d ∈ {d | ¬ 1 ≤ ‖displacement C i j d‖},
        displacement C i j d ≠ 0 → δ ≤ ‖displacement C i j d‖ := by
      refine (eventually_cofinite.mp far).eventually_all.mpr fun d _ => ?_
      by_cases he : displacement C i j d = 0
      · exact Eventually.of_forall fun _ hn => (hn he).elim
      exact (eventually_lt_nhds (norm_pos_iff.mpr he)).mono fun _ hδ _ => hδ.le
    filter_upwards [near, eventually_lt_nhds zero_lt_one] with δ hδ hδ1 d hd
    by_cases hfar : 1 ≤ ‖displacement C i j d‖
    · exact hδ1.le.trans hfar
    exact hδ d hfar hd
  obtain ⟨δ, hδ, hs⟩ := (eventually_mem_nhdsWithin.and
    (small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hne
  obtain ⟨i, j, d, hxy⟩ := sites_sub C hx hy
  have h := sub_ne_zero.mpr hne
  rw [hxy] at h ⊢
  exact hs i j _ h

private theorem inv_pow_summable (i j : Fin M) (k : ℕ) (hk : 2 < k) :
    Summable (fun d : Offset => ‖displacement C i j d‖⁻¹ ^ k) := by
  obtain ⟨c, hc, h⟩ := displacement_growth C i j
  have hs := (EisensteinSeries.summable_one_div_norm_rpow
    (show (2 : ℝ) < k by exact_mod_cast hk)).comp_injective (finTwoArrowEquiv ℤ).symm.injective
  have he (d : Offset) : ‖(finTwoArrowEquiv ℤ).symm d‖ = ‖d‖ := by
    simp [EisensteinSeries.norm_eq_max_natAbs, Prod.norm_def, Int.norm_eq_abs]
  apply (hs.mul_left (c⁻¹ ^ k)).of_norm_bounded_eventually
  filter_upwards [h, eventually_cofinite_ne (0 : Offset)] with d hd hne
  have hp := norm_pos_iff.mpr hne
  change ‖‖displacement C i j d‖⁻¹ ^ k‖ ≤ c⁻¹ ^ k * ‖(finTwoArrowEquiv ℤ).symm d‖ ^ (-(k : ℝ))
  rw [Real.norm_of_nonneg (by positivity), he, Real.rpow_neg hp.le, Real.rpow_natCast,
    ← inv_pow, ← mul_pow, ← mul_inv]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (mul_pos hc hp) hd) _

private theorem pair_summable (i : Fin M) :
    Summable (fun a : Fin M × Offset => ljPotential ‖displacement C i a.1 a.2‖) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun j => ?_, (hasSum_fintype _).summable⟩
  exact ((inv_pow_summable C i j 12 (by decide)).sub
    ((inv_pow_summable C i j 6 (by decide)).mul_left 2)).norm

private theorem localEnergy_eq_tsum (i : Fin M) :
    localEnergy C.sites (C.motif i) =
      ∑' a : Fin M × Offset, ljPotential ‖displacement C i a.1 a.2‖ := by
  rw [localEnergy, ← (periodicSiteEquiv C).tsum_eq]
  apply tsum_congr
  intro a
  rw [norm_sub_rev]
  rfl

/-! The square box in period coordinates and the density of translated pairs. -/

private def square (K : ℕ) : Finset Offset :=
  Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K

private theorem card_square (K : ℕ) : (square K).card = (2 * K + 1) ^ 2 := by
  have h : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  rw [square, Finset.card_product, h, sq]

private def indices (M K : ℕ) : Finset (Fin M × Offset) :=
  Finset.univ ×ˢ square K

private def boxEquiv (M K : ℕ) : Fin (M * (2 * K + 1) ^ 2) ≃ ↥(indices M K) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, indices, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, card_square])).symm

def periodicBox (K : ℕ) (i : Fin (M * (2 * K + 1) ^ 2)) : Point2 :=
  let a := (boxEquiv M K i).val
  periodicSite C a.1 a.2.1 a.2.2

theorem periodicBox_collisionFree (K : ℕ) : CollisionFree (periodicBox C K) := by
  intro i j hne he
  exact hne ((boxEquiv M K).injective (Subtype.ext
    (periodicSite_injective C (a₁ := (boxEquiv M K i).val) (a₂ := (boxEquiv M K j).val) he)))

private def overlap (K : ℕ) (d : Offset) := (square K).filter (fun p => p + d ∈ square K)

private def margin (d : Offset) := max d.1.natAbs d.2.natAbs

private theorem inset_card_le (d : Offset) {K : ℕ} (hK : margin d ≤ K) :
    (2 * (K - margin d) + 1) ^ 2 ≤ (overlap K d).card := by
  rw [← card_square]
  apply Finset.card_le_card
  rintro ⟨x, y⟩ h
  simp only [overlap, square, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Prod.fst_add, Prod.snd_add, margin] at hK h ⊢
  omega

private def density (K : ℕ) (d : Offset) : ℝ :=
  ((overlap K d).card : ℝ) / (2 * (K : ℝ) + 1) ^ 2

private theorem density_bounds (K : ℕ) (d : Offset) : density K d ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold density; positivity, ?_⟩
  rw [density, div_le_one (by positivity)]
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_square K)

private theorem density_tendsto (d : Offset) : Tendsto (density · d) atTop (𝓝 1) := by
  have ht : Tendsto (fun K : ℕ => 2 * (K : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hzero : Tendsto (fun K : ℕ => 2 * (margin d : ℝ) / (2 * K + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hone : Tendsto (fun K : ℕ => (1 - 2 * (margin d : ℝ) / (2 * K + 1)) ^ 2)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hone tendsto_const_nhds _
    (Eventually.of_forall fun K => (density_bounds K d).2)
  filter_upwards [eventually_ge_atTop (margin d)] with K hK
  have he : 1 - 2 * (margin d : ℝ) / (2 * K + 1) =
      (2 * ((K - margin d : ℕ) : ℝ) + 1) / (2 * K + 1) := by
    rw [Nat.cast_sub hK]
    field_simp
    ring
  rw [he, div_pow, density]
  exact div_le_div_of_nonneg_right (by exact_mod_cast inset_card_le d hK) (by positivity)

/-- Average over all copies of a fixed starting motif point. -/
private def boxRow (K : ℕ) (F : Fin M × Offset → ℝ) :=
  (∑ p ∈ square K, ∑ b ∈ indices M K, F (b.1, b.2 - p)) / (2 * (K : ℝ) + 1) ^ 2

private theorem translated_hasSum (K : ℕ) (p : Offset) (F : Fin M × Offset → ℝ) :
    HasSum (fun a : Fin M × Offset => if p + a.2 ∈ square K then F a else 0)
      (∑ b ∈ indices M K, F (b.1, b.2 - p)) := by
  rw [← ((Equiv.refl (Fin M)).prodCongr (Equiv.subRight p)).hasSum_iff]
  change HasSum (fun b : Fin M × Offset =>
    if p + (b.2 - p) ∈ square K then F (b.1, b.2 - p) else 0) _
  simp only [add_sub_cancel]
  have h (b : Fin M × Offset) : b ∈ indices M K ↔ b.2 ∈ square K := by simp [indices]
  have he : (∑ b ∈ indices M K, if b.2 ∈ square K then F (b.1, b.2 - p) else 0) =
      ∑ b ∈ indices M K, F (b.1, b.2 - p) :=
    Finset.sum_congr rfl fun b hb => ite_eq_left ((h b).mp hb)
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun b hb => ite_eq_right (mt (h b).mpr hb)

/-- This identity has finite support for each K, even for a nonsummable kernel. -/
private theorem boxRow_hasSum (K : ℕ) (F : Fin M × Offset → ℝ) :
    HasSum (fun a => density K a.2 * F a) (boxRow K F) := by
  have h := hasSum_sum (s := square K) (fun p _ => translated_hasSum K p F)
  unfold boxRow
  convert h.div_const ((2 * (K : ℝ) + 1) ^ 2) using 1
  funext a
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, density, overlap]
  ring

private theorem sum_periodicBox (K : ℕ) (F : Point2 → ℝ) :
    (∑ i, F (periodicBox C K i)) =
      ∑ a ∈ indices M K, F (periodicSite C a.1 a.2.1 a.2.2) := by
  let G (a : Fin M × Offset) := F (periodicSite C a.1 a.2.1 a.2.2)
  exact ((boxEquiv M K).sum_comp (fun a => G a.val)).trans (Finset.sum_coe_sort _ G)

/-- Ordered off-diagonal sum, normalized by twice the particle count. -/
private theorem box_sum (K : ℕ) (F : Point2 → ℝ) (h0 : F 0 = 0) :
    (1 / (2 * ((M * (2 * K + 1) ^ 2 : ℕ) : ℝ))) *
        (∑ i, ∑ j with j ≠ i, F (periodicBox C K i - periodicBox C K j)) =
      (∑ i, boxRow K (fun a => F (displacement C i a.1 a.2))) / (2 * M) := by
  have hoff (i) : (∑ j with j ≠ i, F (periodicBox C K i - periodicBox C K j)) =
      ∑ j, F (periodicBox C K i - periodicBox C K j) := by
    refine Finset.sum_filter_of_ne ?_
    rintro j _ h rfl
    exact h (by rw [sub_self, h0])
  simp_rw [hoff]
  rw [sum_periodicBox C K (fun x => ∑ j, F (x - periodicBox C K j))]
  have hr (x : Point2) := sum_periodicBox C K (fun y => F (x - y))
  simp_rw [hr]
  rw [indices, Finset.sum_product]
  simp only [site_sub, boxRow, indices, ← Finset.sum_div]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem boxRow_tendsto (i : Fin M) :
    Tendsto (fun K => boxRow K (fun a => ljPotential ‖displacement C i a.1 a.2‖))
      atTop (𝓝 (localEnergy C.sites (C.motif i))) := by
  let F (a : Fin M × Offset) := ljPotential ‖displacement C i a.1 a.2‖
  have h := tendsto_tsum_of_dominated_convergence (pair_summable C i).norm
    (f := fun K a => density K a.2 * F a) (g := F)
    (fun a => by simpa using (density_tendsto a.2).mul_const (F a))
    (Eventually.of_forall fun K a => by
      rw [norm_mul, Real.norm_of_nonneg (density_bounds K a.2).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (density_bounds K a.2).2)
  rw [localEnergy_eq_tsum C i]
  simp_rw [(boxRow_hasSum _ F).tsum_eq] at h
  exact h

private theorem box_energy_eq (K : ℕ) :
    ljEnergy (periodicBox C K) / (M * (2 * K + 1) ^ 2 : ℝ) =
      (∑ i, boxRow K (fun a => ljPotential ‖displacement C i a.1 a.2‖)) / (2 * M) := by
  rw [ljEnergy_eq_half_offDiag_sum, ← box_sum C K (fun x => ljPotential ‖x‖)
    (by simp [ljPotential])]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem periodic_box_energy_tendsto :
    Tendsto (fun K : ℕ => ljEnergy (periodicBox C K) / (M * (2 * K + 1) ^ 2 : ℝ))
      atTop (𝓝 C.energy) := by
  simp_rw [box_energy_eq]
  exact (tendsto_finsetSum Finset.univ (fun i _ => boxRow_tendsto C i)).div_const _

/-! Every ordered pair occurs with positive limiting density. -/

private theorem pair_contribution_le (K : ℕ) (F : Point2 → ℝ) (hF : ∀ z, 0 ≤ F z)
    (i j : Fin M) (d : Offset) :
    density K d * F (displacement C i j d) ≤
      ∑ k, boxRow K (fun a => F (displacement C k a.1 a.2)) := by
  have h (k : Fin M) := boxRow_hasSum K (fun a => F (displacement C k a.1 a.2))
  have hn (k : Fin M) : 0 ≤ boxRow K (fun a => F (displacement C k a.1 a.2)) := by
    rw [← (h k).tsum_eq]
    exact tsum_nonneg fun a => mul_nonneg (density_bounds K a.2).1 (hF _)
  exact (le_hasSum (h i) (j, d) fun a _ => mul_nonneg (density_bounds K a.2).1 (hF _)).trans
    (Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ i))

private theorem scaled_norm (ℓ : ℝ) (hℓ : 0 < ℓ) (z : Point2) :
    ℓ * ‖ℓ⁻¹ • z‖ = ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ), ← mul_assoc,
    mul_inv_cancel₀ hℓ.ne', one_mul]

private theorem pair_excess_bound (hM : 0 < M) (ℓ : ℝ) (hℓ : 0 < ℓ) (g ghat : Point2 → ℝ)
    (hint : Integrable ghat) (hpos : ∀ ξ, 0 ≤ ghat ξ)
    (hinv : ∀ u, g u = ∫ ξ, ghat ξ * Real.cos (2 * Real.pi * inner ℝ u ξ))
    (hminor : ∀ u ≠ 0, g u ≤ ljPotential (ℓ * ‖u‖))
    {x y : Point2} (hx : x ∈ C.sites) (hy : y ∈ C.sites) (hne : x ≠ y) :
    ∃ d : Offset, ∀ K : ℕ,
      density K d * (ljPotential ‖x - y‖ - g (ℓ⁻¹ • (x - y))) / (2 * M) ≤
        ljEnergy (periodicBox C K) / (M * (2 * K + 1) ^ 2 : ℝ) - (-(1 / 2 : ℝ) * g 0) := by
  classical
  let F (z : Point2) := if z = 0 then 0 else ljPotential ‖z‖ - g (ℓ⁻¹ • z)
  have hF (z : Point2) : 0 ≤ F z := by
    by_cases hz : z = 0
    · simp [F, hz]
    have h := hminor _ (smul_ne_zero (inv_ne_zero hℓ.ne') hz)
    rw [scaled_norm ℓ hℓ] at h
    simpa [F, hz] using sub_nonneg.mpr h
  obtain ⟨i, j, d, he⟩ := sites_sub C hx hy
  refine ⟨d, fun K => ?_⟩
  have h := div_le_div_of_nonneg_right (pair_contribution_le C K F hF i j d)
    (show (0 : ℝ) ≤ 2 * M by positivity)
  rw [← he, show F (x - y) = _ from ite_eq_right (sub_ne_zero.mpr hne),
    ← box_sum C K F (by simp [F])] at h
  have hcf := periodicBox_collisionFree C K
  have heq (a) : (∑ b with b ≠ a, F (periodicBox C K a - periodicBox C K b)) =
      ∑ b with b ≠ a, (ljPotential ‖periodicBox C K a - periodicBox C K b‖ -
        g (ℓ⁻¹ • (periodicBox C K a - periodicBox C K b))) :=
    Finset.sum_congr rfl fun b hb =>
      ite_eq_right (sub_ne_zero.mpr (hcf a b (Finset.mem_filter.mp hb).2.symm))
  simp_rw [heq] at h
  apply h.trans
  have hb := bochner_lj_rescaled_excess_ge (by positivity) (periodicBox C K) hcf ℓ hℓ
    g ghat hint hpos hinv
  push_cast at hb ⊢
  exact hb

theorem shellParameter_rescaled {a ℓ : ℝ} (ha : 0 < a)
    (hℓ : ℓ = Real.sqrt (Real.sqrt 3 / 2) * a) (z : Point2) :
    shellParameter (ℓ⁻¹ • z) = ‖z‖ ^ 2 / a ^ 2 := by
  have hpos : 0 < ℓ := by rw [hℓ]; positivity
  have hsq : ℓ ^ 2 = (Real.sqrt 3 / 2) * a ^ 2 := by
    rw [hℓ, mul_pow, Real.sq_sqrt (by positivity)]
  rw [eq_div_iff (by positivity : a ^ 2 ≠ 0)]
  calc
    _ = ℓ ^ 2 * ‖ℓ⁻¹ • z‖ ^ 2 := by rw [hsq, shellParameter]; ring
    _ = _ := by rw [← mul_pow, scaled_norm ℓ hpos]

/-- A fixed ordered pair contributes its slack divided by twice the motif size
in the limit. Equality of the energies therefore forces equality for every pair. -/
theorem periodic_zero_excess_forces_mod36_shells
    (ℓ : ℝ) (hℓ : ℓ = Real.sqrt (Real.sqrt 3 / 2) * a_star Z_A2_6 Z_A2_12)
    (g ghat : Point2 → ℝ) (hint : Integrable ghat) (hpos : ∀ ξ, 0 ≤ ghat ξ)
    (hinv : ∀ u, g u = ∫ ξ, ghat ξ * Real.cos (2 * Real.pi * inner ℝ u ξ))
    (hgap : -(1 / 2 : ℝ) * g 0 = e_tri Z_A2_6 Z_A2_12)
    (hminor : ∀ u ≠ 0, g u ≤ ljPotential (ℓ * ‖u‖))
    (hstrict : ∀ u ≠ 0, g u = ljPotential (ℓ * ‖u‖) →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℤ) % 36 ∈ mod36Residues ∧ shellParameter u = (q : ℝ))
    {M : ℕ} (hM : 0 < M) (C : PeriodicConfiguration M)
    (henergy : C.energy = e_tri Z_A2_6 Z_A2_12) :
    ∀ x ∈ C.sites, ∀ y ∈ C.sites, x ≠ y →
      g (ℓ⁻¹ • (x - y)) = ljPotential ‖x - y‖ ∧
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℤ) % 36 ∈ mod36Residues ∧
        ‖x - y‖ ^ 2 = (q : ℝ) * (a_star Z_A2_6 Z_A2_12) ^ 2 := by
  intro x hx y hy hne
  have ha : 0 < a_star Z_A2_6 Z_A2_12 :=
    Real.rpow_pos_of_pos (div_pos Z_A2_12_pos Z_A2_6_pos) _
  have hℓpos : 0 < ℓ := by rw [hℓ]; positivity
  obtain ⟨d, hd⟩ := pair_excess_bound C hM ℓ hℓpos g ghat hint hpos hinv hminor hx hy hne
  have hl := ((density_tendsto d).mul_const
    (ljPotential ‖x - y‖ - g (ℓ⁻¹ • (x - y)))).div_const (2 * M : ℝ)
  have hu := (periodic_box_energy_tendsto C).sub_const (-(1 / 2 : ℝ) * g 0)
  have h := le_of_tendsto_of_tendsto hl hu (Eventually.of_forall hd)
  rw [one_mul, henergy, hgap, sub_self, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M),
    zero_mul, sub_nonpos] at h
  have hn := smul_ne_zero (inv_ne_zero hℓpos.ne') (sub_ne_zero.mpr hne)
  have hm := hminor _ hn
  rw [scaled_norm ℓ hℓpos] at hm
  have he := le_antisymm hm h
  refine ⟨he, ?_⟩
  obtain ⟨q, hq, hr, hs⟩ := hstrict _ hn (by rw [scaled_norm ℓ hℓpos, he])
  rw [shellParameter_rescaled ha hℓ, div_eq_iff (by positivity)] at hs
  exact ⟨q, hq, hr, hs⟩

/-- The strict certificate supplies all pair distances required by the geometric theorem. -/
theorem lj2d_periodic_uniqueness_of_strict_certificate
    (ℓ : ℝ) (hℓ : ℓ = Real.sqrt (Real.sqrt 3 / 2) * a_star Z_A2_6 Z_A2_12)
    (g ghat : Point2 → ℝ) (hint : Integrable ghat) (hpos : ∀ ξ, 0 ≤ ghat ξ)
    (hinv : ∀ u, g u = ∫ ξ, ghat ξ * Real.cos (2 * Real.pi * inner ℝ u ξ))
    (hgap : -(1 / 2 : ℝ) * g 0 = e_tri Z_A2_6 Z_A2_12)
    (hminor : ∀ u ≠ 0, g u ≤ ljPotential (ℓ * ‖u‖))
    (hstrict : ∀ u ≠ 0, g u = ljPotential (ℓ * ‖u‖) →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℤ) % 36 ∈ mod36Residues ∧ shellParameter u = (q : ℝ))
    (ha : 98/100 ≤ a_star Z_A2_6 Z_A2_12)
    {M : ℕ} (hM : 0 < M) (C : PeriodicConfiguration M)
    (henergy : C.energy = e_tri Z_A2_6 Z_A2_12) :
    ∃ T : Point2 → Point2, Isometry T ∧ C.sites = T '' a2Set (a_star Z_A2_6 Z_A2_12) := by
  apply a2_periodic_global_uniqueness ha hM C henergy
  intro x hx y hy hne
  exact (periodic_zero_excess_forces_mod36_shells ℓ hℓ g ghat hint hpos hinv hgap hminor hstrict
    hM C henergy x hx y hy hne).2

end LJPeriodicUniquenessBridge
