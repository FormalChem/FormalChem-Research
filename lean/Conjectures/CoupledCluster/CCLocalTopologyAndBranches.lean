import Conjectures.CoupledCluster.CCFullCCSDTopology
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Local degree arguments and parameter-dependent coupled-cluster roots -/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Function
open scoped Topology InnerProductSpace

namespace W4_CoupledCluster.CCLocalTopologyAndBranches

open CCMajorant CCFoldBifurcation CCGlobalTopology CCFullCCSDTopology

section Cutoff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth defining function for the open set has a positive minimum on a nonempty
compact subset. A scalar bump below that minimum cuts off the map near the complement. -/
private theorem compact_cutoff {K W : Set E} {g : E → F} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) (hg : ContDiffOn ℝ 1 g W) :
    ∃ G : E → F, ContDiff ℝ 1 G ∧ ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ EqOn G g V := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, contDiff_const, ∅, isOpen_empty, Subset.rfl, empty_subset _, eqOn_empty _ _⟩
  obtain ⟨ρ, hsupp, hρ, hbounds⟩ := hW.exists_contDiff_support_eq (n := 1)
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hρ.continuous.continuousOn
  have hpos : 0 < ρ z := (hbounds (mem_range_self z)).1.lt_of_ne
    (Ne.symm (mem_support.mp (hsupp.symm ▸ hKW hz)))
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ z / 4, ρ z / 2, by linarith, by linarith⟩
  let V := ρ ⁻¹' Ioi (ρ z / 2)
  have zeroOutside (x) (hx : x ∉ W) : ρ x = 0 := notMem_support.mp (hsupp ▸ hx)
  have inner (x) (hx : x ∈ V) : χ (ρ x) = 0 := by
    apply χ.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hbounds (mem_range_self x)).1]
    exact (show ρ z / 2 < ρ x from hx).le
  refine ⟨fun x => (1 - χ (ρ x)) • g x, contDiff_iff_contDiffAt.mpr fun x => ?_, V,
    isOpen_Ioi.preimage hρ.continuous, fun x hx => (half_lt_self hpos).trans_le (isMinOn_iff.mp hmin x hx),
    ?_, fun x hx => by simp [inner x hx]⟩
  · by_cases hx : x ∈ W
    · exact (contDiffAt_const.sub (χ.contDiffAt.comp x hρ.contDiffAt)).smul
        (hg.contDiffAt (hW.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      have hm : ρ x ∈ ball 0 χ.rIn := by
        rw [zeroOutside x hx]
        exact mem_ball_self χ.rIn_pos
      filter_upwards [hρ.continuous.continuousAt (isOpen_ball.mem_nhds hm)] with y hy
      simp [χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  · intro x hx
    by_contra hn
    exact (half_pos hpos).asymm ((show ρ z / 2 < ρ x from hx).trans_eq (zeroOutside x hn))

/-- Agreement extends beyond the original sphere, so the ordinary derivatives agree there too. -/
theorem exists_global_contDiff_eqOn_closedBall {R : ℝ} (hR : 0 < R) {U : Set E}
    (hU : IsOpen U) (hB : closedBall (0 : E) R ⊆ U) {g : E → F} (hg : ContDiffOn ℝ 1 g U) :
    ∃ G : E → F, ContDiff ℝ 1 G ∧ ∃ R' > R, closedBall (0 : E) R' ⊆ U ∧
      EqOn G g (closedBall 0 R') ∧ EqOn (fderiv ℝ G) (fderiv ℝ g) (closedBall 0 R) := by
  obtain ⟨G, hG, V, hV, hBV, hVU, he⟩ := compact_cutoff (isCompact_closedBall _ _) hU hB hg
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open hV hBV
  rw [cthickening_closedBall hδ.le hR.le] at hδV
  exact ⟨G, hG, δ + R, by linarith, hδV.trans hVU, he.mono hδV,
    fun x hx => (he.eventuallyEq_of_mem (hV.mem_nhds (hBV hx))).fderiv_eq⟩

theorem exists_global_contDiff_eqOn_homotopy {R : ℝ} {W : Set (ℝ × E)} (hW : IsOpen W)
    (hB : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R ⊆ W) {H : ℝ × E → F}
    (hH : ContDiffOn ℝ 1 H W) :
    ∃ G : ℝ × E → F, ContDiff ℝ 1 G ∧ ∃ V, IsOpen V ∧
      Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R ⊆ V ∧ V ⊆ W ∧ EqOn G H V :=
  compact_cutoff (isCompact_Icc.prod (isCompact_closedBall _ _)) hW hB hH

end Cutoff

section Coupled

variable {n m : ℕ}

private abbrev Amp (k : ℕ) := EuclideanSpace ℝ (Fin k)

theorem local_brouwer_exists_zero_preconditioned [NeZero n] {R : ℝ} (hR : 0 < R)
    (A : Amp n ≃L[ℝ] Amp n) {U : Set (Amp n)} (hU : IsOpen U)
    (hB : closedBall (0 : Amp n) R ⊆ U) {g : Amp n → Amp n} (hg : ContDiffOn ℝ 1 g U)
    (hangle : ∀ x ∈ sphere (0 : Amp n) R, 0 < ⟪A.symm (g x), x⟫_ℝ) :
    ∃ x ∈ ball (0 : Amp n) R, g x = 0 := by
  obtain ⟨G, hG, R', hR', _, he, _⟩ := exists_global_contDiff_eqOn_closedBall hR hU hB hg
  have agree := he.mono (closedBall_subset_closedBall hR'.le)
  obtain ⟨x, hx, hz⟩ := brouwer_exists_zero_preconditioned hR A hG
    (fun z h => (agree (sphere_subset_closedBall h)).symm ▸ hangle z h)
  exact ⟨x, hx, (agree (ball_subset_closedBall hx)).symm.trans hz⟩

/-- Finiteness, root count and signed degree for a homotopy given only on an open tube. -/
theorem local_homotopy_root_count_and_degree {R : ℝ} {W : Set (ℝ × Amp n)}
    {H : ℝ × Amp n → Amp n} (hW : IsOpen W)
    (hB : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Amp n) R ⊆ W) (hH : ContDiffOn ℝ 1 H W)
    (hbdy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : Amp n) R, H (s, x) ≠ 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : Amp n) R, H (s, x) = 0 →
      (sliceDerivative H (s, x)).det ≠ 0) :
    ∃ fin : ∀ s ∈ Icc (0 : ℝ) 1, (homotopyZeroSet H R s).Finite,
      ∀ s (hs : s ∈ Icc (0 : ℝ) 1), (homotopyZeroSet H R s).ncard = (homotopyZeroSet H R 0).ncard ∧
        homotopySignedDegree H R s (fin s hs) = homotopySignedDegree H R 0 (fin 0 (by simp)) := by
  obtain ⟨G, hG, V, hV, hBV, _, he⟩ := exists_global_contDiff_eqOn_homotopy hW hB hH
  have eqv (s) (hs : s ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ closedBall 0 R) : G (s, x) = H (s, x) :=
    he (hBV ⟨hs, hx⟩)
  have eqD (s) (hs : s ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ ball 0 R) :
      sliceDerivative G (s, x) = sliceDerivative H (s, x) :=
    ((he.eventuallyEq_of_mem (hV.mem_nhds (hBV (a := (s, x)) ⟨hs, ball_subset_closedBall hx⟩))).comp_tendsto
      (continuousAt_const.prodMk (continuousAt_id (x := x))).tendsto).fderiv_eq
  have boundary (s) (hs : s ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ sphere 0 R) : G (s, x) ≠ 0 := by
    rw [eqv s hs x (sphere_subset_closedBall hx)]
    exact hbdy s hs x hx
  have regular (s) (hs : s ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ ball 0 R) (hz : G (s, x) = 0) :
      (sliceDerivative G (s, x)).det ≠ 0 := by
    rw [eqD s hs x hx]
    exact hreg s hs x hx ((eqv s hs x (ball_subset_closedBall hx)).symm.trans hz)
  have sets (s) (hs : s ∈ Icc (0 : ℝ) 1) : homotopyZeroSet G R s = homotopyZeroSet H R s := by
    ext x
    exact and_congr_right fun hx => by rw [eqv s hs x (ball_subset_closedBall hx)]
  let finG := fun s hs => homotopy_zeroSet_finite hG boundary regular (s := s) hs
  have finH (s) (hs : s ∈ Icc (0 : ℝ) 1) : (homotopyZeroSet H R s).Finite := sets s hs ▸ finG s hs
  have degree (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      homotopySignedDegree G R s (finG s hs) = homotopySignedDegree H R s (finH s hs) := by
    unfold homotopySignedDegree
    apply Finset.sum_congr ((finG s hs).toFinset_inj.mpr (sets s hs))
    intro x hx
    rw [eqD s hs x (((finH s hs).mem_toFinset.mp hx).1)]
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := by simp
  refine ⟨finH, fun s hs => ⟨?_, ?_⟩⟩
  · rw [← sets s hs, ← sets 0 h₀]
    exact homotopy_root_count_constant hG boundary regular hs
  · rw [← degree s hs, ← degree 0 h₀]
    exact homotopy_signed_degree_constant hG boundary regular hs

/-- Root enclosure, isolation and doubles Jacobian on the selected neighborhood. -/
structure DressedDoublesOn (U : Set (Amp n)) (f₂ : Amp n × Amp m → Amp m)
    (b : Amp n → Amp m) (r R : ℝ) : Prop where
  lt_radius : r < R
  mem : ∀ x ∈ U, b x ∈ closedBall 0 r
  zero : ∀ x ∈ U, f₂ (x, b x) = 0
  unique : ∀ x ∈ U, ∀ y ∈ closedBall 0 R, f₂ (x, y) = 0 → y = b x
  regular : ∀ x ∈ U, (doublesPartial f₂ (x, b x)).det ≠ 0

variable {U : Set (Amp n)} {W : Set (Amp n × Amp m)}
    {f₁ : Amp n × Amp m → Amp n} {f₂ : Amp n × Amp m → Amp m} {b : Amp n → Amp m}
    {R₁ r₂ R₂ : ℝ}

theorem DressedDoublesOn.contDiffOn (d : DressedDoublesOn U f₂ b r₂ R₂)
    (hU : IsOpen U) (hW : IsOpen W) (hUW : U ×ˢ closedBall (0 : Amp m) R₂ ⊆ W)
    (h₂ : ContDiffOn ℝ 1 f₂ W) : ContDiffOn ℝ 1 b U := by
  intro x hx
  have hK : ({x} : Set _) ×ˢ closedBall 0 R₂ ⊆ W :=
    (prod_mono (singleton_subset_iff.mpr hx) Subset.rfl).trans hUW
  obtain ⟨G, hG, V, hV, hKV, _, he⟩ :=
    compact_cutoff (isCompact_singleton.prod (isCompact_closedBall _ _)) hW hK h₂
  obtain ⟨P, Q, hP, _, hxP, hBQ, hPQ⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) hV hKV
  have onTube (z) (hz : z ∈ P) (y) (hy : y ∈ closedBall 0 R₂) : (z, y) ∈ V :=
    hPQ ⟨hz, hBQ hy⟩
  have hloc : ContDiffOn ℝ 1 b (P ∩ U) := by
    apply dressed_ccd_unique_branch_contDiffOn (hP.inter hU) hG
      (fun z hz => closedBall_subset_ball d.lt_radius (d.mem z hz.2))
    · intro z hz
      exact (he (onTube z hz.1 (b z) (closedBall_subset_closedBall d.lt_radius.le (d.mem z hz.2)))).trans
        (d.zero z hz.2)
    · intro z hz y hy hzero
      exact d.unique z hz.2 y hy ((he (onTube z hz.1 y hy)).symm.trans hzero)
    · intro z hz
      have hgraph := onTube z hz.1 (b z) (closedBall_subset_closedBall d.lt_radius.le (d.mem z hz.2))
      have heq := (he.eventuallyEq_of_mem (hV.mem_nhds hgraph)).comp_tendsto
        (continuousAt_const.prodMk (continuousAt_id (x := b z))).tendsto
      have hD : doublesPartial G (z, b z) = doublesPartial f₂ (z, b z) := heq.fderiv_eq
      rw [hD]
      exact d.regular z hz.2
  exact (hloc.contDiffAt ((hP.inter hU).mem_nhds ⟨hxP (mem_singleton x), hx⟩)).contDiffWithinAt

private theorem dressed_reduced_contDiffOn (d : DressedDoublesOn U f₂ b r₂ R₂)
    (hU : IsOpen U) (hW : IsOpen W) (hUW : U ×ˢ closedBall (0 : Amp m) R₂ ⊆ W)
    (h₁ : ContDiffOn ℝ 1 f₁ W) (h₂ : ContDiffOn ℝ 1 f₂ W) :
    ContDiffOn ℝ 1 (fun z => f₁ (z, b z)) U :=
  h₁.comp (contDiffOn_id.prodMk (d.contDiffOn hU hW hUW h₂))
    fun z hz => hUW ⟨hz, closedBall_subset_closedBall d.lt_radius.le (d.mem z hz)⟩

theorem coupled_ccsd_local_nested_brouwer_existence [NeZero n] (hR : 0 < R₁)
    (A : Amp n ≃L[ℝ] Amp n) (hU : IsOpen U) (hB : closedBall (0 : Amp n) R₁ ⊆ U)
    (hW : IsOpen W) (hUW : U ×ˢ closedBall (0 : Amp m) R₂ ⊆ W)
    (h₁ : ContDiffOn ℝ 1 f₁ W) (h₂ : ContDiffOn ℝ 1 f₂ W)
    (d : DressedDoublesOn U f₂ b r₂ R₂)
    (hangle : ∀ x ∈ sphere (0 : Amp n) R₁, 0 < ⟪A.symm (f₁ (x, b x)), x⟫_ℝ) :
    ∃ x ∈ ball (0 : Amp n) R₁, ∃ y ∈ closedBall (0 : Amp m) r₂, y = b x ∧
      f₁ (x, y) = 0 ∧ f₂ (x, y) = 0 := by
  obtain ⟨x, hx, hz⟩ := local_brouwer_exists_zero_preconditioned hR A hU hB
    (dressed_reduced_contDiffOn d hU hW hUW h₁ h₂) hangle
  have hxU := hB (ball_subset_closedBall hx)
  exact ⟨x, hx, b x, d.mem x hxU, rfl, hz, d.zero x hxU⟩

/-- Nonsingularity is tested only at zeros of the full homotopy on the certified graph. -/
theorem coupled_ccsd_local_homotopy_uniqueness (hR : 0 < R₁) (A : Amp n ≃L[ℝ] Amp n)
    (hU : IsOpen U) (hB : closedBall (0 : Amp n) R₁ ⊆ U)
    (hW : IsOpen W) (hUW : U ×ˢ closedBall (0 : Amp m) R₂ ⊆ W)
    (h₁ : ContDiffOn ℝ 1 f₁ W) (h₂ : ContDiffOn ℝ 1 f₂ W)
    (d : DressedDoublesOn U f₂ b r₂ R₂)
    (hangle : ∀ x ∈ sphere (0 : Amp n) R₁, 0 < ⟪A.symm (f₁ (x, b x)), x⟫_ℝ)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Amp n) R₁,
      coupledHomotopy A f₁ f₂ s (x, b x) = 0 →
        (fderiv ℝ (coupledHomotopy A f₁ f₂ s) (x, b x)).det ≠ 0) :
    ∃! p : Amp n × Amp m, p.1 ∈ closedBall 0 R₁ ∧ p.2 ∈ closedBall 0 R₂ ∧
      f₁ p = 0 ∧ f₂ p = 0 := by
  let g := fun z => f₁ (z, b z)
  have hb := d.contDiffOn hU hW hUW h₂
  obtain ⟨G, hG, R', hR', _, he, _⟩ := exists_global_contDiff_eqOn_closedBall hR hU hB
    (dressed_reduced_contDiffOn d hU hW hUW h₁ h₂)
  have agree : EqOn G g (closedBall 0 R₁) := he.mono (closedBall_subset_closedBall hR'.le)
  have angleG : ∀ z ∈ sphere 0 R₁, 0 < ⟪A.symm (G z), z⟫_ℝ :=
    fun z hz => (agree (sphere_subset_closedBall hz)).symm ▸ hangle z hz
  obtain ⟨x, hx, hzero, huniq, _⟩ :=
    global_uniqueness_of_nonsingular_linear_homotopy hR A hG angleG (by
      intro s hs z hz hzero
      have hzB := ball_subset_closedBall hz
      have hzU := hB hzB
      have hp : (z, b z) ∈ W := hUW ⟨hzU, closedBall_subset_closedBall d.lt_radius.le (d.mem z hzU)⟩
      have e : (fun y => linearHomotopy A G (s, y)) =ᶠ[𝓝 z]
          (fun y => linearHomotopy A g (s, y)) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy
        simp only [linearHomotopy, agree (ball_subset_closedBall hy)]
      have hd₁ := h₁.contDiffAt (hW.mem_nhds hp)
      have hd₂ := h₂.contDiffAt (hW.mem_nhds hp)
      have hsingles : ContDiffAt ℝ 1 (homotopySingles A f₁ s) (z, b z) :=
        ((A.toContinuousLinearMap.contDiff.comp contDiff_fst).contDiffAt.const_smul (1 - s)).add
          (hd₁.const_smul s)
      have hf := ccsd_fold_iff_reduced_schur_singular (hsingles.differentiableAt one_ne_zero)
        (hd₂.differentiableAt one_ne_zero) ((hb.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero)
        (by filter_upwards [hU.mem_nhds hzU] with t ht using d.zero t ht) (d.regular z hzU)
      change (fderiv ℝ (fun y => linearHomotopy A G (s, y)) z).det ≠ 0
      rw [e.fderiv_eq]
      exact hf.not.mp (hreg s hs z hzB (Prod.ext (e.self_of_nhds.symm.trans hzero) (d.zero z hzU))))
  have hxB := ball_subset_closedBall hx
  have hxU := hB hxB
  refine ⟨(x, b x), ⟨hxB, closedBall_subset_closedBall d.lt_radius.le (d.mem x hxU),
    (agree hxB).symm.trans hzero, d.zero x hxU⟩, ?_⟩
  rintro ⟨z, y⟩ ⟨hz, hy, hf, hd⟩
  obtain rfl := d.unique z (hB hz) y hy hd
  have hz' : z ∈ ball 0 R₁ := by
    rcases (mem_closedBall.mp hz).lt_or_eq with h | h
    · exact h
    · have ha := hangle z (mem_sphere.mpr h)
      simp [hf] at ha
  exact congrArg (fun t => (t, b t)) (huniq z hz' ((agree hz).trans hf))

end Coupled

section Branches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Enclosure and isolation use different radii. All claims are restricted to the parameter set. -/
structure CertifiedRootBranch (F : ℝ → E → E) (U : Set ℝ) (c : E) (r R : ℝ)
    (u : ℝ → E) : Prop where
  lt_radius : r < R
  smooth : ContDiffOn ℝ 1 u U
  mem : ∀ s ∈ U, u s ∈ closedBall c r
  zero : ∀ s ∈ U, F s (u s) = 0
  unique : ∀ s ∈ U, ∀ y ∈ closedBall c R, F s y = 0 → y = u s

theorem CertifiedRootBranch.eqOn {F : ℝ → E → E} {U I : Set ℝ} {c : E} {r R : ℝ}
    {u v : ℝ → E} (h : CertifiedRootBranch F U c r R u) (hI : I ⊆ U)
    (hv : ∀ s ∈ I, v s ∈ closedBall c R ∧ F s (v s) = 0) : EqOn v u I :=
  fun s hs => h.unique s (hI hs) _ (hv s hs).1 (hv s hs).2

/-- The implicit derivative as a linear map on the parameter line. -/
def implicitBranchDerivative (F : ℝ → E → E) (s : ℝ) (y : E) : ℝ →L[ℝ] E :=
  let D := fderiv ℝ (uncurry F) (s, y)
  (-((D.comp (.inr ℝ ℝ E)).inverse.comp (D.comp (.inl ℝ ℝ E))))

/-- Evaluation on the unit tangent gives the usual scalar-parameter sensitivity formula. -/
theorem hasDerivAt_implicit_branch {F : ℝ → E → E} {u : ℝ → E} {s : ℝ}
    (hF : DifferentiableAt ℝ (uncurry F) (s, u s))
    (hu : HasFDerivAt u (implicitBranchDerivative F s (u s)) s) :
    HasDerivAt u (-((fderiv ℝ (F s) (u s)).inverse (deriv (fun z => F z (u s)) s))) s := by
  let D := fderiv ℝ (uncurry F) (s, u s)
  have hx : fderiv ℝ (F s) (u s) = D.comp (.inr ℝ ℝ E) :=
    (hF.hasFDerivAt.comp (u s) ((hasFDerivAt_const s (u s)).prodMk (hasFDerivAt_id _))).fderiv
  have graph := (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) (u s) s)
  have hs := hF.hasFDerivAt.comp s graph
  change HasFDerivAt (fun z => F z (u s)) (D.comp (.inl ℝ ℝ E)) s at hs
  rw [hx, hs.hasDerivAt.deriv]
  exact hu.hasDerivAt

/-- The smoothness and the derivative live on the open parameter set, including both sides
of each endpoint of a closed subinterval. -/
theorem global_C1_branch_of_isolated_roots [CompleteSpace E] {F : ℝ → E → E}
    {U : Set ℝ} {W : Set (ℝ × E)} {c : E} {r R : ℝ} (hr : r < R)
    (hU : IsOpen U) (hW : IsOpen W) (hUW : U ×ˢ closedBall c R ⊆ W)
    (hF : ContDiffOn ℝ 1 (uncurry F) W)
    (roots : ∀ s ∈ U, ∃ y ∈ closedBall c r, F s y = 0 ∧
      (fderiv ℝ (F s) y).IsInvertible ∧ ∀ z ∈ closedBall c R, F s z = 0 → z = y) :
    ∃ u : ℝ → E, CertifiedRootBranch F U c r R u ∧
      ∀ s ∈ U, HasFDerivAt u (implicitBranchDerivative F s (u s)) s := by
  classical
  let u := fun s => if h : s ∈ U then (roots s h).choose else c
  have spec (s : ℝ) (hs : s ∈ U) : u s ∈ closedBall c r ∧ F s (u s) = 0 ∧
      (fderiv ℝ (F s) (u s)).IsInvertible ∧ ∀ z ∈ closedBall c R, F s z = 0 → z = u s := by
    simpa only [u, dite_eq_left hs] using (roots s hs).choose_spec
  have localData (s : ℝ) (hs : s ∈ U) :
      ContDiffAt ℝ 1 u s ∧ HasFDerivAt u (implicitBranchDerivative F s (u s)) s := by
    obtain ⟨hy, hzero, hinv, _⟩ := spec s hs
    have hc : ContDiffAt ℝ 1 (uncurry F) (s, u s) := hF.contDiffAt (hW.mem_nhds (hUW ⟨hs, closedBall_subset_closedBall hr.le hy⟩))
    have slice : fderiv ℝ (F s) (u s) =
        (fderiv ℝ (uncurry F) (s, u s)).comp (.inr ℝ ℝ E) :=
      ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp (u s)
        ((hasFDerivAt_const s (u s)).prodMk (hasFDerivAt_id _))).fderiv
    rw [slice] at hinv
    let ψ := hc.implicitFunction one_ne_zero hinv
    have hψ : ContDiffAt ℝ 1 ψ s := hc.contDiffAt_implicitFunction one_ne_zero hinv
    have hbase : ψ s = u s := hc.implicitFunction_apply_self one_ne_zero hinv
    have hin : ∀ᶠ t in 𝓝 s, ψ t ∈ ball c R :=
      hψ.continuousAt (isOpen_ball.mem_nhds (hbase ▸ closedBall_subset_ball hr hy))
    have he : u =ᶠ[𝓝 s] ψ := by
      filter_upwards [hU.mem_nhds hs, hin, hc.eventually_apply_implicitFunction one_ne_zero hinv]
        with t ht htB hroot
      exact ((spec t ht).2.2.2 _ (ball_subset_closedBall htB) (hroot.trans hzero)).symm
    exact ⟨hψ.congr_of_eventuallyEq he,
      (hc.hasStrictFDerivAt_implicitFunction one_ne_zero hinv).hasFDerivAt.congr_of_eventuallyEq he⟩
  exact ⟨u, ⟨hr, fun s hs => (localData s hs).1.contDiffWithinAt, fun s hs => (spec s hs).1,
    fun s hs => (spec s hs).2.1, fun s hs => (spec s hs).2.2.2⟩, fun s hs => (localData s hs).2⟩

/-- Uniform bounds enclose the lower majorant root and stay strictly below the upper one.
The majorant and its two roots may vary with the parameter. -/
def UniformMajorantOn {P : Type*} [CompleteSpace E] (F : P → E → E) (U : Set P)
    (c : E) (r R : ℝ) : Prop :=
  ∀ s ∈ U, ∃ S : RecenteredCCStep ℝ (F s) c, ∃ lo hi,
    S.model.m.AnnulusRoots lo hi ∧ lo ≤ r ∧ R < hi

/-- Scalar witness radii give the uniform certificate directly from a preconditioned residual. -/
theorem UniformMajorantOn.of_preconditioned {P : Type*} [CompleteSpace E] {F : P → E → E} {U : Set P}
    {c : E} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (model : ∀ s ∈ U, ∃ M : PreconditionedCCMap ℝ E,
      (∀ x, M.residual x = F s (c + x)) ∧
        M.m.phi r < 0 ∧ M.m.psiDeriv r < 1 ∧ M.m.phi R < 0) :
    UniformMajorantOn F U c r R := by
  intro s hs
  obtain ⟨M, hshift, hl, hd, hR⟩ := model s hs
  obtain ⟨_, lo, hi, hA, hlo, hhi⟩ := M.m.annulus_bounds_of_witnesses hr hrR hl hd hR
  exact ⟨⟨M, hshift⟩, lo, hi, hA, hlo.le, hhi⟩

theorem UniformMajorantOn.isolated_root {P : Type*} [CompleteSpace E] {F : P → E → E}
    {U : Set P} {c : E} {r R : ℝ} (hM : UniformMajorantOn F U c r R) (s : P) (hs : s ∈ U) :
    ∃ y ∈ closedBall c r, F s y = 0 ∧ (fderiv ℝ (F s) y).IsInvertible ∧
      ∀ z ∈ closedBall c R, F s z = 0 → z = y := by
  obtain ⟨S, lo, hi, hA, hlo, hhi⟩ := hM s hs
  obtain ⟨y, hy, hzero, _, hfar, hinv⟩ := recentered_existence_uniqueness_and_annulus S hA
  refine ⟨y, closedBall_subset_closedBall hlo hy, hzero, hinv, ?_⟩
  intro z hz hzero'
  by_contra hne
  exact (hhi.trans_le (hfar z hzero' hne)).not_ge (mem_closedBall_iff_norm.mp hz)

/-- A uniform doubles majorant constructs the branch data for the coupled theorems. -/
theorem exists_dressedDoublesOn_of_majorant {n m : ℕ} {U : Set (Amp n)}
    {f₂ : Amp n × Amp m → Amp m} {r R : ℝ} (hr : r < R)
    (hM : UniformMajorantOn (fun x y => f₂ (x, y)) U 0 r R) :
    ∃ b : Amp n → Amp m, DressedDoublesOn U f₂ b r R := by
  classical
  let b := fun x => if h : x ∈ U then (hM.isolated_root x h).choose else 0
  have spec (x) (hx : x ∈ U) : b x ∈ closedBall 0 r ∧ f₂ (x, b x) = 0 ∧
      (doublesPartial f₂ (x, b x)).IsInvertible ∧ ∀ y ∈ closedBall 0 R, f₂ (x, y) = 0 → y = b x := by
    simpa only [b, dite_eq_left hx, doublesPartial] using (hM.isolated_root x hx).choose_spec
  refine ⟨b, hr, fun x hx => (spec x hx).1, fun x hx => (spec x hx).2.1,
    fun x hx => (spec x hx).2.2.2, ?_⟩
  intro x hx
  obtain ⟨e, he⟩ := (spec x hx).2.2.1
  rw [← he]
  exact mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp (not_not_intro (LinearMap.ker_eq_bot.mpr e.injective))

private theorem uniform_majorant_branch [CompleteSpace E] {F : ℝ → E → E} {U : Set ℝ}
    {W : Set (ℝ × E)} {c : E} {r R : ℝ} (hr : r < R) (hU : IsOpen U) (hW : IsOpen W)
    (hUW : U ×ˢ closedBall c R ⊆ W) (hF : ContDiffOn ℝ 1 (uncurry F) W)
    (hM : UniformMajorantOn F U c r R) :
    ∃ u : ℝ → E, CertifiedRootBranch F U c r R u ∧
      ∀ s ∈ U, HasFDerivAt u (implicitBranchDerivative F s (u s)) s :=
  global_C1_branch_of_isolated_roots hr hU hW hUW hF hM.isolated_root

theorem global_C1_branch_of_uniform_majorant [CompleteSpace E] {F : ℝ → E → E}
    {U : Set ℝ} {W : Set (ℝ × E)} {a b r R : ℝ} {c : E} (hI : Icc a b ⊆ U)
    (hr : r < R) (hU : IsOpen U) (hW : IsOpen W) (hUW : U ×ˢ closedBall c R ⊆ W)
    (hF : ContDiffOn ℝ 1 (uncurry F) W) (hM : UniformMajorantOn F U c r R) :
    ∃ u : ℝ → E, CertifiedRootBranch F U c r R u ∧ ContDiffOn ℝ 1 u (Icc a b) ∧
      ContinuousOn u (Icc a b) ∧ (∀ s ∈ U, HasFDerivAt u (implicitBranchDerivative F s (u s)) s) ∧
      ∀ v : ℝ → E, (∀ s ∈ Icc a b, v s ∈ closedBall c R ∧ F s (v s) = 0) → EqOn v u (Icc a b) := by
  obtain ⟨u, hu, hd⟩ := uniform_majorant_branch hr hU hW hUW hF hM
  exact ⟨u, hu, hu.smooth.mono hI, hu.smooth.continuousOn.mono hI, hd, fun _ => hu.eqOn hI⟩

/-- One solution in all the local enclosures, isolated in each larger ball. -/
structure CoveredRootBranch {ι : Type*} (F : ℝ → E → E) (V : ι → Set ℝ) (c : ι → E)
    (r R : ι → ℝ) (t : ℝ → E) : Prop where
  smooth : ContDiffOn ℝ 1 t (⋃ k, V k)
  onChart : ∀ k, CertifiedRootBranch F (V k) (c k) (r k) (R k) t

theorem CoveredRootBranch.eqOn {ι : Type*} {F : ℝ → E → E} {V : ι → Set ℝ} {c : ι → E}
    {r R : ι → ℝ} {t v : ℝ → E} {I : Set ℝ} (h : CoveredRootBranch F V c r R t)
    (hv : ∀ s ∈ I, F s (v s) = 0 ∧ ∃ k, s ∈ V k ∧ v s ∈ closedBall (c k) (R k)) :
    EqOn v t I := by
  intro s hs
  obtain ⟨hz, k, hk, hB⟩ := hv s hs
  exact (h.onChart k).unique s hk _ hB hz

/-- All actual intersections are checked, including intersections of nonconsecutive patches. -/
theorem global_C1_branch_of_finite_uniform_cover {N : ℕ} {F : ℝ → E → E}
    {V : Fin N → Set ℝ} {c : Fin N → E} {r R : Fin N → ℝ} {u : Fin N → ℝ → E}
    {a b : ℝ} (hI : Icc a b ⊆ ⋃ k, V k) (hV : ∀ k, IsOpen (V k))
    (hu : ∀ k, CertifiedRootBranch F (V k) (c k) (r k) (R k) (u k))
    (hover : ∀ i j, i < j → ∀ s ∈ V i ∩ V j, u i s ∈ closedBall (c j) (R j)) :
    ∃ t : ℝ → E, CoveredRootBranch F V c r R t ∧ ContDiffOn ℝ 1 t (Icc a b) ∧
      (∀ k, EqOn t (u k) (V k)) ∧ ∀ s ∈ Icc a b, F s (t s) = 0 := by
  classical
  have forward (i j) (hij : i < j) (s) (hi : s ∈ V i) (hj : s ∈ V j) :
      u i s = u j s := (hu j).unique s hj _ (hover i j hij s ⟨hi, hj⟩) ((hu i).zero s hi)
  have compat (i j) (s) (hi : s ∈ V i) (hj : s ∈ V j) : u i s = u j s := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact forward i j h s hi hj
    · rfl
    · exact (forward j i h s hj hi).symm
  let t := fun s => if h : ∃ k, s ∈ V k then u h.choose s else 0
  have agree (k) : EqOn t (u k) (V k) := by
    intro s hs
    have h : ∃ j, s ∈ V j := ⟨k, hs⟩
    simpa only [t, dite_eq_left h] using compat h.choose k s h.choose_spec hs
  have charts (k) : CertifiedRootBranch F (V k) (c k) (r k) (R k) t :=
    ⟨(hu k).lt_radius, (hu k).smooth.congr (agree k), fun s hs => (agree k hs).symm ▸ (hu k).mem s hs,
      fun s hs => (agree k hs).symm ▸ (hu k).zero s hs,
      fun s hs z hz he => ((hu k).unique s hs z hz he).trans (agree k hs).symm⟩
  have ht : ContDiffOn ℝ 1 t (⋃ k, V k) := by
    intro s hs
    obtain ⟨k, hk⟩ := mem_iUnion.mp hs
    exact ((charts k).smooth.contDiffAt ((hV k).mem_nhds hk)).contDiffWithinAt
  refine ⟨t, ⟨ht, charts⟩, ht.mono hI, agree, ?_⟩
  intro s hs
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hI hs)
  exact (charts k).zero s hk

/-- Closed partition cells suffice for coverage. Openness of the patches supplies neighborhoods
of each shared endpoint, even when some cells have length zero. -/
theorem partition_subset_iUnion {N : ℕ} (p : Fin (N + 2) → ℝ) {V : Fin (N + 1) → Set ℝ}
    (hpart : ∀ i, Icc (p i.castSucc) (p i.succ) ⊆ V i) :
    Icc (p 0) (p (Fin.last (N + 1))) ⊆ ⋃ i, V i := by
  have upto (i : Fin (N + 1)) : Icc (p 0) (p i.succ) ⊆ ⋃ j, V j := by
    induction i using Fin.induction with
    | zero => exact (hpart 0).trans (subset_iUnion _ _)
    | succ k ih =>
      intro s hs
      by_cases h : s ≤ p k.castSucc.succ
      · exact ih ⟨hs.1, h⟩
      · exact mem_iUnion.mpr ⟨k.succ, hpart k.succ ⟨(lt_of_not_ge h).le, hs.2⟩⟩
  exact upto (Fin.last N)

/-- At each parameter, the indices of the patches containing it form an interval of indices.
For example, this holds for open intervals with nondecreasing left and right endpoints. -/
def ConsecutivePatches {N : ℕ} (V : Fin N → Set ℝ) : Prop :=
  ∀ s i j k, s ∈ V i → s ∈ V k → i ≤ j → j ≤ k → s ∈ V j

private theorem overlap_of_adjacent {N : ℕ} {F : ℝ → E → E} {V : Fin (N + 1) → Set ℝ}
    {c : Fin (N + 1) → E} {r R : Fin (N + 1) → ℝ} {u : Fin (N + 1) → ℝ → E}
    (chain : ConsecutivePatches V)
    (hu : ∀ k, CertifiedRootBranch F (V k) (c k) (r k) (R k) (u k))
    (adj : ∀ i : Fin N, ∀ s ∈ V i.castSucc ∩ V i.succ,
      u i.castSucc s ∈ closedBall (c i.succ) (R i.succ)) :
    ∀ i j, i < j → ∀ s ∈ V i ∩ V j, u i s ∈ closedBall (c j) (R j) := by
  have comparable (j : Fin (N + 1)) : ∀ i ≤ j, ∀ s ∈ V i ∩ V j, u i s = u j s := by
    induction j using Fin.induction with
    | zero =>
      intro i hi s _
      obtain rfl := le_antisymm hi (Fin.zero_le i)
      rfl
    | succ k ih =>
      intro i hij s hs
      rcases hij.lt_or_eq with h | rfl
      · have hik := Fin.le_castSucc_iff.mpr h
        have hk := chain s i k.castSucc k.succ hs.1 hs.2 hik (Fin.castSucc_le_succ k)
        exact (ih i hik s ⟨hs.1, hk⟩).trans
          ((hu k.succ).unique s hs.2 _ (adj k s ⟨hk, hs.2⟩) ((hu k.castSucc).zero s hk))
      · rfl
  intro i j hij s hs
  rw [comparable j i hij.le s hs]
  exact closedBall_subset_closedBall (hu j).lt_radius.le ((hu j).mem s hs.2)

theorem global_C1_branch_of_adjacent_partition {N : ℕ} {F : ℝ → E → E}
    (p : Fin (N + 2) → ℝ) {V : Fin (N + 1) → Set ℝ} {c : Fin (N + 1) → E}
    {r R : Fin (N + 1) → ℝ} {u : Fin (N + 1) → ℝ → E}
    (hpart : ∀ k, Icc (p k.castSucc) (p k.succ) ⊆ V k) (hV : ∀ k, IsOpen (V k))
    (chain : ConsecutivePatches V)
    (hu : ∀ k, CertifiedRootBranch F (V k) (c k) (r k) (R k) (u k))
    (adj : ∀ i : Fin N, ∀ s ∈ V i.castSucc ∩ V i.succ,
      u i.castSucc s ∈ closedBall (c i.succ) (R i.succ)) :
    ∃ t : ℝ → E, CoveredRootBranch F V c r R t ∧
      ContDiffOn ℝ 1 t (Icc (p 0) (p (Fin.last (N + 1)))) ∧
      (∀ k, EqOn t (u k) (V k)) ∧ ∀ s ∈ Icc (p 0) (p (Fin.last (N + 1))), F s (t s) = 0 :=
  global_C1_branch_of_finite_uniform_cover (partition_subset_iUnion p hpart) hV hu
    (overlap_of_adjacent chain hu adj)

omit [NormedSpace ℝ E] in
theorem certified_overlap_of_dist {c d x : E} {r R : ℝ} (h : dist c d + r ≤ R)
    (hx : x ∈ closedBall c r) : x ∈ closedBall d R :=
  closedBall_subset_closedBall' (by simpa [add_comm] using h) hx

/-- Ordered partitions have a common positive padding whose intervals lie in the given open
patches. This also applies when the original open patches have extra connected components. -/
theorem exists_consecutive_partition_refinement {N : ℕ} (p : Fin (N + 2) → ℝ) (hp : Monotone p)
    {V : Fin (N + 1) → Set ℝ} (hpart : ∀ k, Icc (p k.castSucc) (p k.succ) ⊆ V k)
    (hV : ∀ k, IsOpen (V k)) :
    ∃ O : Fin (N + 1) → Set ℝ, (∀ k, IsOpen (O k)) ∧ ConsecutivePatches O ∧
      (∀ k, Icc (p k.castSucc) (p k.succ) ⊆ O k) ∧ ∀ k, O k ⊆ V k := by
  choose ε hε hsub using fun k =>
    isCompact_Icc.exists_thickening_subset_open (hV k) (hpart k)
  obtain ⟨j, hj⟩ := Finite.exists_min ε
  let O := fun k : Fin (N + 1) => Ioo (p k.castSucc - ε j) (p k.succ + ε j)
  refine ⟨O, fun _ => isOpen_Ioo, ?_, ?_, ?_⟩
  · intro s i k l hi hl hik hkl
    exact ⟨lt_of_le_of_lt (sub_le_sub_right (hp (Fin.castSucc_le_castSucc_iff.mpr hkl)) _) hl.1,
      lt_of_lt_of_le hi.2 (add_le_add_left (hp (Fin.succ_le_succ_iff.mpr hik)) _)⟩
  · intro k s hs
    exact ⟨(sub_lt_self _ (hε j)).trans_le hs.1, hs.2.trans_lt (lt_add_of_pos_right _ (hε j))⟩
  · intro k s hs
    have hab := hp (Fin.castSucc_le_succ k)
    apply hsub k
    apply mem_thickening_iff.mpr
    rcases lt_or_ge s (p k.castSucc) with h | h
    · refine ⟨_, left_mem_Icc.mpr hab, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h)]
      linarith [hs.1, hj k]
    · rcases le_or_gt s (p k.succ) with h' | h'
      · exact ⟨s, ⟨h, h'⟩, (dist_self s).trans_lt (hε k)⟩
      · refine ⟨_, right_mem_Icc.mpr hab, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h')]
        linarith [hs.2, hj k]

/-- Adjacent overlap certificates on arbitrary open patches always glue on a neighborhood
of the whole closed interval, with equality on a neighborhood of every partition cell. -/
theorem global_C1_branch_of_local_partition {N : ℕ} {F : ℝ → E → E}
    (p : Fin (N + 2) → ℝ) (hp : Monotone p) {V : Fin (N + 1) → Set ℝ}
    {c : Fin (N + 1) → E} {r R : Fin (N + 1) → ℝ} {u : Fin (N + 1) → ℝ → E}
    (hpart : ∀ k, Icc (p k.castSucc) (p k.succ) ⊆ V k) (hV : ∀ k, IsOpen (V k))
    (hu : ∀ k, CertifiedRootBranch F (V k) (c k) (r k) (R k) (u k))
    (adj : ∀ i : Fin N, ∀ s ∈ V i.castSucc ∩ V i.succ,
      u i.castSucc s ∈ closedBall (c i.succ) (R i.succ)) :
    ∃ (O : Fin (N + 1) → Set ℝ) (t : ℝ → E), (∀ k, IsOpen (O k)) ∧
      (∀ k, Icc (p k.castSucc) (p k.succ) ⊆ O k) ∧ (∀ k, O k ⊆ V k) ∧
      CoveredRootBranch F O c r R t ∧ ContDiffOn ℝ 1 t (Icc (p 0) (p (Fin.last (N + 1)))) ∧
      (∀ k, EqOn t (u k) (O k)) ∧ ∀ s ∈ Icc (p 0) (p (Fin.last (N + 1))), F s (t s) = 0 := by
  obtain ⟨O, hO, chain, hcells, hsub⟩ := exists_consecutive_partition_refinement p hp hpart hV
  have localCert k : CertifiedRootBranch F (O k) (c k) (r k) (R k) (u k) :=
    ⟨(hu k).lt_radius, (hu k).smooth.mono (hsub k), fun s hs => (hu k).mem s (hsub k hs),
      fun s hs => (hu k).zero s (hsub k hs), fun s hs => (hu k).unique s (hsub k hs)⟩
  obtain ⟨t, ht⟩ := global_C1_branch_of_adjacent_partition p hcells hO chain localCert
    fun i s hs => adj i s ⟨hsub _ hs.1, hsub _ hs.2⟩
  exact ⟨O, t, hO, hcells, hsub, ht⟩

/-- Finite-cover entry point for shifted preconditioned residuals. The caller supplies only the
majorant data on each patch, joint regularity and adjacent center distances. -/
theorem global_C1_branch_of_preconditioned_cover [CompleteSpace E] {N : ℕ} {F : ℝ → E → E}
    (p : Fin (N + 2) → ℝ) {V : Fin (N + 1) → Set ℝ} {c : Fin (N + 1) → E}
    {r R : Fin (N + 1) → ℝ} {W : Fin (N + 1) → Set (ℝ × E)}
    (hpart : ∀ k, Icc (p k.castSucc) (p k.succ) ⊆ V k) (hV : ∀ k, IsOpen (V k))
    (chain : ConsecutivePatches V) (hr : ∀ k, r k < R k) (hW : ∀ k, IsOpen (W k))
    (hVW : ∀ k, V k ×ˢ closedBall (c k) (R k) ⊆ W k)
    (hF : ∀ k, ContDiffOn ℝ 1 (uncurry F) (W k))
    (hM : ∀ k, UniformMajorantOn F (V k) (c k) (r k) (R k))
    (hdist : ∀ k : Fin N, dist (c k.castSucc) (c k.succ) + r k.castSucc ≤ R k.succ) :
    ∃ t : ℝ → E, CoveredRootBranch F V c r R t ∧
      ContDiffOn ℝ 1 t (Icc (p 0) (p (Fin.last (N + 1)))) ∧
      (∀ s ∈ ⋃ k, V k, HasFDerivAt t (implicitBranchDerivative F s (t s)) s) ∧
      ∀ s ∈ Icc (p 0) (p (Fin.last (N + 1))), F s (t s) = 0 := by
  choose u hu hd using fun k => uniform_majorant_branch (hr k) (hV k) (hW k) (hVW k) (hF k) (hM k)
  obtain ⟨t, ht, hI, he, hz⟩ := global_C1_branch_of_adjacent_partition p hpart hV chain
    hu (fun i s hs => certified_overlap_of_dist (hdist i) ((hu _).mem s hs.1))
  refine ⟨t, ht, hI, ?_, hz⟩
  intro s hs
  obtain ⟨k, hk⟩ := mem_iUnion.mp hs
  rw [he k hk]
  exact (hd k s hk).congr_of_eventuallyEq ((he k).eventuallyEq_of_mem ((hV k).mem_nhds hk))

end Branches

end W4_CoupledCluster.CCLocalTopologyAndBranches
