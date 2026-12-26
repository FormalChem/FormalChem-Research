module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fredholm–analytic inversion engine for quantitative Hohenberg–Kohn theory

Abstract Banach-space engines for the density-to-potential map: compact perturbations of an
equivalence are equivalences when injective, and the analytic inverse function theorem supplies
a local real-analytic inverse with explicit Lipschitz constants. Continuum PDE hypotheses
(unique continuation, compactness of the response remainder, invertibility of the leading
multiplication operator) enter as explicit fields of `ResponseAt`.
-/

@[expose] public section

noncomputable section

open Set Filter Function Metric
open scoped Topology NNReal

namespace FormalChemResearch.CoulombHKVRep.Analysis.Fredholm

section Banach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A compact perturbation of an equivalence that is injective is itself an equivalence. -/
theorem fredholm_compact_perturb_equiv (M : E ≃L[ℝ] E) (K : E →L[ℝ] E)
    (hk : IsCompactOperator K) (hi : Injective (M.toContinuousLinearMap + K)) :
    Bijective (M.toContinuousLinearMap + K) ∧
    ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = M.toContinuousLinearMap + K := by
  let B := -(M.symm.toContinuousLinearMap.comp K)
  have hb : IsCompactOperator B := (hk.clm_comp M.symm.toContinuousLinearMap).neg
  have factor (x : E) : M ((1 - B : E →L[ℝ] E) x) = (M.toContinuousLinearMap + K) x := by
    simp [B]
  have hn : ¬ Module.End.HasEigenvalue B.toLinearMap 1 := by
    intro he
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hfix : B x = x := by simpa using hx.apply_eq_smul
    apply hx.2
    apply hi
    rw [← factor]
    simp [hfix]
  have hr := (hb.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0)).resolve_left hn
  rw [spectrum.mem_resolventSet_iff] at hr
  have hunit : IsUnit (1 - B) := by simpa using hr
  have hsur : Surjective (M.toContinuousLinearMap + K) := by
    intro y
    obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2 (M.symm y)
    exact ⟨x, by rw [← factor, hx, M.apply_symm_apply]⟩
  exact ⟨⟨hi, hsur⟩, ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hsur), rfl⟩

/-- Analytic response and the compact-perturbation factorization at the reference potential.
The fields `compact`, `factor`, and `injective` are the continuum inputs of the response
decomposition; `analytic` and `deriv` are the analytic dependence of the density map. -/
structure ResponseAt (D : E → F) (v : E) (T : F ≃L[ℝ] E) where
  /-- Fréchet derivative of the density map at the reference potential. -/
  χ : E →L[ℝ] F
  /-- Leading invertible multiplication part of the kinetic-scaled response. -/
  M : E ≃L[ℝ] E
  /-- Compact remainder of the kinetic-scaled response. -/
  K : E →L[ℝ] E
  /-- Real-analyticity of the density map at the reference potential. -/
  analytic : AnalyticAt ℝ D v
  /-- The derivative at the reference potential. -/
  deriv : HasFDerivAt D χ v
  /-- Compactness of the response remainder. -/
  compact : IsCompactOperator K
  /-- Compact-perturbation factorization of the scaled derivative. -/
  factor : -(T.toContinuousLinearMap.comp χ) = M.toContinuousLinearMap + K
  /-- Injectivity of the scaled derivative (unique continuation input). -/
  injective : Injective (-(T.toContinuousLinearMap.comp χ))

variable {D : E → F} {v : E} {T : F ≃L[ℝ] E}

/-- The response derivative is a continuous linear equivalence. -/
theorem response_is_equiv (h : ResponseAt D v T) :
    ∃ e : E ≃L[ℝ] F, e.toContinuousLinearMap = h.χ := by
  obtain ⟨_, A, hA⟩ := fredholm_compact_perturb_equiv h.M h.K h.compact (h.factor ▸ h.injective)
  rw [← h.factor] at hA
  refine ⟨(A.trans (ContinuousLinearEquiv.neg ℝ)).trans T.symm, ?_⟩
  ext x
  have hx := DFunLike.congr_fun hA x
  change A x = -(T (h.χ x)) at hx
  change T.symm (-(A x)) = h.χ x
  simp [hx]

omit [CompleteSpace E] in
/-- Local Lipschitz bound for the analytic inverse on an open neighborhood. -/
theorem banach_local_quantitative_hk_lipschitz (g : OpenPartialHomeomorph E F) {ρ₀ : F}
    (hρ : ρ₀ ∈ g.target) (ha : AnalyticAt ℝ g.symm ρ₀) (T : F ≃L[ℝ] E)
    (ε : ℝ) (hε : 0 < ε) :
    let Ainv := (fderiv ℝ (g.symm : F → E) ρ₀).comp T.symm.toContinuousLinearMap
    ∃ O : Set F, IsOpen O ∧ ρ₀ ∈ O ∧ O ⊆ g.target ∧ 0 < ‖Ainv‖ + ε ∧
      ∀ x ∈ O, ∀ y ∈ O, ‖g.symm x - g.symm y‖ ≤ (‖Ainv‖ + ε) * ‖T (x - y)‖ := by
  dsimp only
  let A := (fderiv ℝ (g.symm : F → E) ρ₀).comp T.symm.toContinuousLinearMap
  have hs : HasStrictFDerivAt (g.symm ∘ T.symm) A (T ρ₀) := by
    have hg : HasStrictFDerivAt (g.symm : F → E) (fderiv ℝ (g.symm : F → E) ρ₀) (T.symm (T ρ₀)) := by
      simpa using ha.hasStrictFDerivAt
    exact hg.comp (T ρ₀) T.symm.toContinuousLinearMap.hasStrictFDerivAt
  let C : ℝ≥0 := ⟨‖A‖ + ε, by positivity⟩
  obtain ⟨s, hs₀, hl⟩ := hs.exists_lipschitzOnWith_of_nnNorm_lt C
    (show ‖A‖ < ‖A‖ + ε by linarith)
  obtain ⟨o, hos, ho, hmem⟩ := _root_.mem_nhds_iff.mp hs₀
  refine ⟨g.target ∩ T ⁻¹' o, g.open_target.inter (ho.preimage T.continuous),
    ⟨hρ, hmem⟩, inter_subset_left, by positivity, ?_⟩
  intro x hx y hy
  have hb := lipschitzOnWith_iff_norm_sub_le.mp hl (hos hx.2) (hos hy.2)
  change ‖g.symm (T.symm (T x)) - g.symm (T.symm (T y))‖ ≤ (‖A‖ + ε) * ‖T x - T y‖ at hb
  simpa only [T.symm_apply_apply, map_sub] using hb

/-- The analytic inverse function theorem yields a local real-analytic inverse with sharp
Lipschitz constant for the response. -/
theorem banach_local_quantitative_hk_analytic (h : ResponseAt D v T) :
    ∃ g : OpenPartialHomeomorph E F, (g : E → F) = D ∧ v ∈ g.source ∧
      D v ∈ g.target ∧ AnalyticAt ℝ g.symm (D v) ∧
      (∀ ρ ∈ g.target, g.symm ρ ∈ g.source ∧ D (g.symm ρ) = ρ ∧
        ∀ u ∈ g.source, D u = ρ → u = g.symm ρ) ∧
      ∃ O : Set F, IsOpen O ∧ D v ∈ O ∧ O ⊆ g.target ∧ ∃ L > 0,
        ∀ x ∈ O, ∀ y ∈ O, ‖g.symm x - g.symm y‖ ≤ L * ‖T (x - y)‖ := by
  obtain ⟨e, he⟩ := response_is_equiv h
  have hd : fderiv ℝ D v = e.toContinuousLinearMap := h.deriv.fderiv.trans he.symm
  have hs := h.analytic.hasStrictFDerivAt
  rw [hd] at hs
  let g := hs.toOpenPartialHomeomorph D
  have hv : v ∈ g.source := hs.mem_toOpenPartialHomeomorph_source
  have ha : AnalyticAt ℝ g.symm (D v) := g.analyticAt_symm' hv h.analytic hd
  obtain ⟨O, ho, hρ, hsub, hpos, hl⟩ :=
    banach_local_quantitative_hk_lipschitz g (g.map_source hv) ha T 1 zero_lt_one
  refine ⟨g, rfl, hv, g.map_source hv, ha, ?_, O, ho, hρ, hsub, _, hpos, hl⟩
  intro ρ hρ
  refine ⟨g.map_target hρ, g.right_inv hρ, ?_⟩
  intro u hu heq
  exact (g.left_inv hu).symm.trans (congrArg g.symm heq)

/-- Analyticity and differentiability of the exchange–correlation potential at a simultaneous
non-degenerate reference. -/
theorem vxc_analytic_and_fderiv {Dlam Dks : E → F} {v₀ vs₀ : E} {ρ₀ : F}
    {Tlam Tks : F ≃L[ℝ] E} (hl : ResponseAt Dlam v₀ Tlam) (hs : ResponseAt Dks vs₀ Tks)
    (el : Dlam v₀ = ρ₀) (es : Dks vs₀ = ρ₀) (H : F →L[ℝ] E) :
    ∃ gl gs : OpenPartialHomeomorph E F, (gl : E → F) = Dlam ∧ (gs : E → F) = Dks ∧
      v₀ ∈ gl.source ∧ vs₀ ∈ gs.source ∧
      ∃ O : Set F, IsOpen O ∧ ρ₀ ∈ O ∧ O ⊆ gl.target ∩ gs.target ∧
        ∀ ρ ∈ O, AnalyticAt ℝ (fun r ↦ gs.symm r - gl.symm r - H r) ρ ∧
          DifferentiableAt ℝ (fun r ↦ gs.symm r - gl.symm r - H r) ρ := by
  obtain ⟨gl, hgl, hvl, hρl, hal, _⟩ := banach_local_quantitative_hk_analytic hl
  obtain ⟨gs, hgs, hvs, hρs, has, _⟩ := banach_local_quantitative_hk_analytic hs
  rw [el] at hρl hal
  rw [es] at hρs has
  let X := fun r ↦ gs.symm r - gl.symm r - H r
  have ha : AnalyticAt ℝ X ρ₀ := (has.sub hal).sub (H.analyticAt _)
  refine ⟨gl, gs, hgl, hgs, hvl, hvs, (gl.target ∩ gs.target) ∩ {r | AnalyticAt ℝ X r},
    (gl.open_target.inter gs.open_target).inter (isOpen_analyticAt ℝ X), ⟨⟨hρl, hρs⟩, ha⟩,
    inter_subset_left, ?_⟩
  intro ρ hρ
  exact ⟨hρ.2, (show AnalyticAt ℝ X ρ from hρ.2).differentiableAt⟩

end Banach

section Metric

variable {E F : Type*} [MetricSpace E] [MetricSpace F] {K : Set E} {D : E → F}

/-- A single inverse Lipschitz constant for all pairs in the compact stratum. -/
theorem global_quantitative_hk_on_compact (hk : IsCompact K) (hd : Continuous D)
    (hi : InjOn D K) (hloc : ∀ v ∈ K, ∃ r > 0, ∃ c > 0,
      ∀ x ∈ ball v r, ∀ y ∈ ball v r, c * dist x y ≤ dist (D x) (D y)) :
    ∃ L > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ L * dist (D x) (D y) := by
  let good (L : ℝ) : Set (E × E) :=
    {p | dist p.1 p.2 ≤ L * dist (D p.1) (D p.2)}
  have mono : Monotone (fun L ↦ interior (good L)) := by
    intro a b hab
    apply interior_mono
    intro p hp
    exact hp.trans (mul_le_mul_of_nonneg_right hab dist_nonneg)
  have cover : K ×ˢ K ⊆ ⋃ L, interior (good L) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply mem_iUnion.mpr
    by_cases he : x = y
    · subst y
      obtain ⟨r, hr, c, hc, h⟩ := hloc x hx
      refine ⟨c⁻¹, mem_interior_iff_mem_nhds.mpr ?_⟩
      apply mem_of_superset (prod_mem_nhds (ball_mem_nhds x hr) (ball_mem_nhds x hr))
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change dist a b ≤ c⁻¹ * dist (D a) (D b)
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using h a ha b hb)
    · have hpos : 0 < dist (D x) (D y) := dist_pos.mpr (hi.ne hx hy he)
      let L := dist x y / dist (D x) (D y) + 1
      have strict : dist x y < L * dist (D x) (D y) := by
        dsimp [L]
        rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
        linarith
      have ho : IsOpen {p : E × E | dist p.1 p.2 < L * dist (D p.1) (D p.2)} :=
        isOpen_lt (continuous_fst.dist continuous_snd)
          (continuous_const.mul ((hd.comp continuous_fst).dist (hd.comp continuous_snd)))
      exact ⟨L, mem_interior_iff_mem_nhds.mpr <| mem_of_superset (ho.mem_nhds strict)
        (fun p hp ↦ (show dist p.1 p.2 ≤ L * dist (D p.1) (D p.2) from le_of_lt hp))⟩
  obtain ⟨L, hb⟩ := (hk.prod hk).elim_directed_cover _ (fun _ ↦ isOpen_interior) cover mono.directed_le
  refine ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx y hy ↦ ?_⟩
  change (x, y) ∈ good (max L 1)
  exact interior_subset (mono (le_max_left L 1) (hb (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩)))

/-- Injectivity on a compact stratum extends to an open tubular neighborhood. -/
theorem tubular_injectivity_on_compact {U : Set E} (hk : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hd : ContinuousOn D U) (hi : InjOn D K)
    (hloc : ∀ v ∈ K, ∃ N ∈ 𝓝 v, InjOn D N) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ InjOn D V := by
  obtain ⟨o, ho, hKo, hinj⟩ := hi.exists_isOpen_superset hk
    (fun x hx ↦ (hd x (hKU hx)).continuousAt (hU.mem_nhds (hKU hx))) hloc
  exact ⟨o ∩ U, ho.inter hU, subset_inter hKo hKU, inter_subset_right, hinj.mono inter_subset_left⟩

end Metric

section Immersion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A normalized sequence with vanishing response would have a convergent subsequence by
compactness of the remainder and invertibility of the leading part. -/
theorem peetre_bounded_below (S : E →L[ℝ] F) (hi : Injective S)
    (L : F →L[ℝ] E) (M : E ≃L[ℝ] E) (K : E →L[ℝ] E) (hk : IsCompactOperator K)
    (hf : L.comp S = M.toContinuousLinearMap + K) :
    ∃ c > 0, ∀ u : E, c * ‖u‖ ≤ ‖S u‖ := by
  by_contra! bad
  have small (ε : ℝ) (hε : 0 < ε) : ∃ u : E, ‖u‖ = 1 ∧ ‖S u‖ < ε := by
    obtain ⟨x, hx⟩ := bad ε hε
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    have hp := norm_pos_iff.mpr hn
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · simp [norm_smul, hp.ne']
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
      exact (div_lt_iff₀ hp).mpr hx
  choose u hu hSu using fun n : ℕ ↦ small (1 / ((n : ℝ) + 1)) (by positivity)
  have hzero : Tendsto (fun n ↦ S (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hSu n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C, hC, hKC⟩ := hk.image_closedBall_subset_compact (1 : ℝ)
  have hmem (n : ℕ) : K (u n) ∈ C := hKC ⟨u n, by simp [mem_closedBall, hu], rfl⟩
  obtain ⟨z, _, φ, hφ, hconv⟩ := hC.tendsto_subseq hmem
  have hSφ := hzero.comp hφ.tendsto_atTop
  have hL : Tendsto (fun n ↦ L (S (u (φ n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (L.continuous.tendsto 0).comp hSφ
  have hm (n : ℕ) : L (S (u (φ n))) - K (u (φ n)) = M (u (φ n)) := by
    have hf' := DFunLike.congr_fun hf (u (φ n))
    change L (S (u (φ n))) = M (u (φ n)) + K (u (φ n)) at hf'
    rw [hf', add_sub_cancel_right]
  have hM : Tendsto (fun n ↦ M (u (φ n))) atTop (𝓝 (-z)) := by
    simpa only [Function.comp_apply, hm, zero_sub] using hL.sub hconv
  have huφ : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 (M.symm (-z))) := by
    simpa only [Function.comp_def, M.symm_apply_apply] using (M.symm.continuous.tendsto _).comp hM
  have hlim : M.symm (-z) = 0 := hi (by
    simpa only [Function.comp_def, map_zero] using tendsto_nhds_unique ((S.continuous.tendsto _).comp huφ) hSφ)
  have hnorm : ‖M.symm (-z)‖ = 1 :=
    tendsto_nhds_unique huφ.norm (by simpa only [hu] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))))
  simp [hlim] at hnorm

/-- A local Peetre lower bound for the derivative gives a local bi-Lipschitz immersion. -/
theorem banach_c1_immersion_local_bilipschitz {D : E → F} {D' : E → E →L[ℝ] F}
    (hd : ∀ᶠ u in 𝓝 (0 : E), HasFDerivAt D (D' u) u) (hcont : ContinuousAt D' 0)
    {c : ℝ} (hc : 0 < c) (hbelow : ∀ u, c * ‖u‖ ≤ ‖D' 0 u‖) :
    ∃ δ > 0, ∀ x ∈ ball (0 : E) δ, ∀ y ∈ ball (0 : E) δ,
      c / 2 * ‖x - y‖ ≤ ‖D x - D y‖ := by
  have hs := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hd hcont
  let η : ℝ≥0 := ⟨c / 2, by positivity⟩
  obtain ⟨s, h₀, happ⟩ := hs.approximates_deriv_on_nhds (c := η) (Or.inr (half_pos hc))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp h₀
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  have he : ‖D x - D y - D' 0 (x - y)‖ ≤ c / 2 * ‖x - y‖ := happ x (hb hx) y (hb hy)
  linarith [hbelow (x - y), norm_le_norm_add_norm_sub (D x - D y) (D' 0 (x - y))]

end Immersion

end FormalChemResearch.CoulombHKVRep.Analysis.Fredholm
