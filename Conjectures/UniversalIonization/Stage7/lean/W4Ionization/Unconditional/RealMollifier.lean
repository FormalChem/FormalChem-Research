import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.WeightedVariance
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.BindingBase
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.RadialBounds.TruncationRadius

noncomputable section

open OAI.CoulombAtom MeasureTheory Filter Metric
open scoped Topology ContDiff InnerProductSpace Convolution

namespace W4Ionization.Unconditional

variable {N : ℕ}

def mollifierRadius (m : ℕ) : ℝ := 2 / ((m : ℝ) + 1)

private lemma rOut_eq (N m : ℕ) :
    (shrinkingBump (E := Configuration N) m).rOut = mollifierRadius m := by
  simp [shrinkingBump, mollifierRadius, div_eq_mul_inv]

private lemma card_perm_pos (N : ℕ) : 0 < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

/-- The average over all particle permutations preserves the physical support radius. -/
def fermionKernel (m : ℕ) (x : Configuration N) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin N), (shrinkingBump m).normed volume (permuteConfiguration π x)

theorem fermionKernel_smooth (N m : ℕ) :
    ContDiff ℝ ∞ (fermionKernel (N := N) m) := by
  apply contDiff_const.mul
  exact ContDiff.sum fun π _ =>
    (shrinkingBump m).contDiff_normed.comp (permuteConfiguration π).contDiff

theorem fermionKernel_nonneg (m : ℕ) (x : Configuration N) : 0 ≤ fermionKernel m x :=
  mul_nonneg (inv_nonneg.mpr (card_perm_pos N).le)
    (Finset.sum_nonneg fun _ _ => (shrinkingBump m).nonneg_normed _)

set_option maxHeartbeats 500000 in
theorem fermionKernel_integral (N m : ℕ) :
    (∫ x : Configuration N, fermionKernel m x) = 1 := by
  let f := (shrinkingBump (E := Configuration N) m).normed volume
  have hi : Integrable f := (shrinkingBump (E := Configuration N) m).integrable_normed
  have h (π : Equiv.Perm (Fin N)) : (∫ x, f (permuteConfiguration π x)) = 1 :=
    ((permuteConfiguration_preserving π).integral_comp
      (permuteConfiguration π).toHomeomorph.measurableEmbedding f).trans
        (shrinkingBump (E := Configuration N) m).integral_normed
  unfold fermionKernel
  have hiπ (π : Equiv.Perm (Fin N)) : Integrable (fun x => f (permuteConfiguration π x)) :=
    (permuteConfiguration_preserving π).integrable_comp_of_integrable hi
  rw [integral_const_mul]
  have hs := integral_finsetSum Finset.univ (f := fun π x => f (permuteConfiguration π x))
    (fun π _ => hiπ π)
  rw [hs]
  simp only [h, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, inv_mul_cancel₀ (card_perm_pos N).ne']

theorem fermionKernel_permute (m : ℕ) (σ : Equiv.Perm (Fin N)) (x : Configuration N) :
    fermionKernel m (permuteConfiguration σ x) = fermionKernel m x := by
  unfold fermionKernel
  congr 1
  simpa only [permuteConfiguration_apply, show ∀ π, Equiv.mulLeft σ π = σ * π from fun _ => rfl,
    Equiv.Perm.coe_mul, Function.comp_assoc] using Equiv.sum_comp (Equiv.mulLeft σ)
    (fun π => (shrinkingBump m).normed volume (permuteConfiguration π x))

theorem fermionKernel_support (m : ℕ) {x : Configuration N} (hx : fermionKernel m x ≠ 0) :
    ‖x‖ < mollifierRadius m := by
  by_contra! h
  apply hx
  unfold fermionKernel
  rw [Finset.sum_eq_zero, mul_zero]
  intro π _
  by_contra hn
  change permuteConfiguration π x ∈ Function.support
    ((shrinkingBump m).normed volume) at hn
  rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right, rOut_eq] at hn
  apply h.not_gt
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) hn
  intro i
  simpa only [permuteConfiguration_apply, Function.comp_apply, Equiv.apply_symm_apply] using
    norm_le_pi_norm (permuteConfiguration π x) (π.symm i)

theorem fermionKernel_compact (N m : ℕ) :
    HasCompactSupport (fermionKernel (N := N) m) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (mollifierRadius m))
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact (fermionKernel_support m hx).le

private lemma neg_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] : (volume : Measure E).IsNegInvariant := inferInstance

local instance : (volume : Measure (Configuration N)).IsNegInvariant := neg_invariant

def mollify (m : ℕ) (f : Configuration N → ℂ) :=
  fermionKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

def mollifyFermion (m : ℕ) (u : FormVector N) : FormVector N where
  value s := mollify m (u.value s)
  gradient s i a := mollify m (u.gradient s i a)

theorem mollify_contraction (m : ℕ) {f : Configuration N → ℂ} (hf : MemLp f 2) :
    MemLp (mollify m f) 2 ∧ (∫ x, ‖mollify m f x‖ ^ 2) ≤ ∫ x, ‖f x‖ ^ 2 :=
  convolution_l2_contraction (fermionKernel_smooth N m).continuous
    (fermionKernel_compact N m) (fermionKernel_nonneg m) (fermionKernel_integral N m) hf

variable {u : FormVector N}

theorem mollifyFermion_smooth (m : ℕ) (hu : SobolevFermion u) (s : Spins N) :
    ContDiff ℝ ∞ ((mollifyFermion m u).value s) :=
  (fermionKernel_compact N m).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (fermionKernel_smooth N m) ((hu.1 s).locallyIntegrable (by norm_num))

theorem mollifyFermion_derivative (m : ℕ) (hu : SobolevFermion u)
    (s : Spins N) (i : Fin N) (a : Fin 3) (x : Configuration N) :
    fderiv ℝ ((mollifyFermion m u).value s) x (direction i a) =
      (mollifyFermion m u).gradient s i a x :=
  mollified_weak_derivative (fermionKernel_smooth N m) (fermionKernel_compact N m)
    ((hu.1 s).locallyIntegrable (by norm_num)) (direction i a) (hu.2.2.1 s i a) x

theorem mollifyFermion_antisymmetric (m : ℕ) (hu : SobolevFermion u)
    (π : Equiv.Perm (Fin N)) (s : Spins N) (x : Configuration N) :
    (mollifyFermion m u).value (s ∘ π) (x ∘ π) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * (mollifyFermion m u).value s x := by
  simp only [mollifyFermion, mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  rw [← (permuteConfiguration_preserving π).integral_comp
    (permuteConfiguration π).toHomeomorph.measurableEmbedding
    (fun y => fermionKernel m (x ∘ π - y) • u.value (s ∘ π) y), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu.2.2.2 π s] with y hy
  rw [← permuteConfiguration_apply π x, ← map_sub, fermionKernel_permute,
    permuteConfiguration_apply, hy, mul_smul_comm]

/-- The old spin component only has to vanish almost everywhere. -/
theorem mollify_zero_of_ae (m : ℕ) {f : Configuration N → ℂ} {x : Configuration N}
    (hf : ∀ᵐ y, ‖x - y‖ < mollifierRadius m → f y = 0) :
    mollify m f x = 0 := by
  rw [mollify, convolution_eq_swap]
  apply integral_eq_zero_of_ae
  filter_upwards [hf] with y hy
  simp only [ContinuousLinearMap.lsmul_apply, Pi.zero_apply]
  by_cases hk : fermionKernel m (x - y) = 0
  · rw [hk, zero_smul]
  · rw [hy (fermionKernel_support m hk), smul_zero]

theorem mollifyFermion_exterior {m : ℕ} {b ε : ℝ}
    (hm : mollifierRadius m < ε)
    (hs : ∀ s, ∀ᵐ x, (∃ i, ‖x i‖ ≤ b) → u.value s x = 0)
    (s : Spins N) (x : Configuration N) (hx : ∃ i, ‖x i‖ ≤ b - ε) :
    (mollifyFermion m u).value s x = 0 := by
  obtain ⟨i, hi⟩ := hx
  apply mollify_zero_of_ae
  filter_upwards [hs s] with y hy hxy
  apply hy
  refine ⟨i, ?_⟩
  have hp : ‖x i - y i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
  linarith [norm_sub_norm_le (y i) (x i), norm_sub_rev (x i) (y i)]

def SupportedInBox (u : FormVector N) (R : ℝ) : Prop :=
  ∀ s, ∀ᵐ x, (∃ i, R < ‖x i‖) → u.value s x = 0

theorem mollifyFermion_support (m : ℕ) {R : ℝ} (hs : SupportedInBox u R)
    (s : Spins N) (x : Configuration N) (i : Fin N)
    (hx : R + mollifierRadius m ≤ ‖x i‖) : (mollifyFermion m u).value s x = 0 := by
  apply mollify_zero_of_ae
  filter_upwards [hs s] with y hy hxy
  apply hy
  refine ⟨i, ?_⟩
  have hp : ‖x i - y i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
  linarith [norm_sub_norm_le (x i) (y i)]

theorem mollifyFermion_gradient_support (m : ℕ) (hu : SobolevFermion u) {R : ℝ}
    (hs : SupportedInBox u R) (s : Spins N) (x : Configuration N) (i j : Fin N) (a : Fin 3)
    (hx : R + mollifierRadius m < ‖x i‖) :
    (mollifyFermion m u).gradient s j a x = 0 := by
  have he : (mollifyFermion m u).value s =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [((continuous_apply i).norm.tendsto x).eventually
      (eventually_gt_nhds hx)] with y hy
    exact mollifyFermion_support m hs s y i hy.le
  rw [← mollifyFermion_derivative m hu, he.fderiv_eq]
  simp

theorem mollifyFermion_compact (m : ℕ) {R : ℝ} (hs : SupportedInBox u R)
    (s : Spins N) : HasCompactSupport ((mollifyFermion m u).value s) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (max 0 (R + mollifierRadius m)))
  intro x hx
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
  intro i
  exact (le_of_not_ge fun h => hx (mollifyFermion_support m hs s x i h)).trans (le_max_right _ _)

theorem mollifyFermion_sobolev (m : ℕ) (hu : SobolevFermion u) {R : ℝ}
    (hs : SupportedInBox u R) : SobolevFermion (mollifyFermion m u) := by
  refine ⟨fun s => (mollify_contraction m (hu.1 s)).1,
    fun s i a => (mollify_contraction m (hu.2.1 s i a)).1, ?_,
    fun π s => Eventually.of_forall (mollifyFermion_antisymmetric m hu π s)⟩
  intro s i a φ hφ hcφ
  simpa only [mollifyFermion_derivative m hu] using
    smooth_weak_gradient (mollifyFermion_smooth m hu s) (mollifyFermion_compact m hs s)
      hφ hcφ (direction i a)

private lemma fermionKernel_bound (m : ℕ) (x : Configuration N) :
    fermionKernel m x ≤ (2 : ℝ) ^ Module.finrank ℝ (Configuration N) /
      volume.real (closedBall (0 : Configuration N) (shrinkingBump (E := Configuration N) m).rOut) := by
  let C := (2 : ℝ) ^ Module.finrank ℝ (Configuration N) /
    volume.real (closedBall (0 : Configuration N) (shrinkingBump (E := Configuration N) m).rOut)
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin N), C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ =>
        (shrinkingBump m).normed_le_div_measure_closedBall_rOut volume 2 (le_refl _)
          (permuteConfiguration π x)) (inv_nonneg.mpr (card_perm_pos N).le)
    _ = C := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (card_perm_pos N).ne']

theorem mollify_ae_tendsto {f : Configuration N → ℂ} (hf : MemLp f 2) :
    ∀ᵐ x, Tendsto (fun m => mollify m f x) atTop (𝓝 (f x)) := by
  have hi := hf.locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hi] with x hx
  simp only [mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  have ht : Tendsto (fun m => (shrinkingBump (E := Configuration N) m).rOut)
      atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨shrinkingBump_tendsto, Eventually.of_forall fun m => (shrinkingBump (E := Configuration N) m).rOut_pos⟩
  apply tendsto_integral_smul_of_tendsto_average_norm_sub
    (2 ^ Module.finrank ℝ (Configuration N))
    ((hx.comp (Besicovitch.tendsto_filterAt volume x)).comp ht)
  · exact Eventually.of_forall fun _ => hi.integrableOn_isCompact (isCompact_closedBall _ _)
  · apply tendsto_const_nhds.congr
    intro m
    rw [← integral_neg_eq_self]
    simp only [sub_neg_eq_add, integral_add_left_eq_self, fermionKernel_integral]
  · filter_upwards with m y hy
    rw [mem_closedBall, dist_eq_norm_sub', rOut_eq]
    exact (fermionKernel_support m hy).le
  · filter_upwards with m y
    rw [abs_of_nonneg (fermionKernel_nonneg m _), Measure.addHaar_real_closedBall_center]
    exact fermionKernel_bound m _

section L2
variable {E : Type*} [MeasureSpace E] {f : E → ℂ} {v : ℕ → E → ℂ}

def StrongL2 (v : ℕ → E → ℂ) (f : E → ℂ) : Prop :=
  Tendsto (fun n => ∫ x, ‖v n x - f x‖ ^ 2) atTop (𝓝 0)

/-- Fatou on twice the midpoint rules out a subsequence separated from the limit. -/
theorem strongL2_of_ae_contraction (hf : MemLp f 2)
    (hv : ∀ n, MemLp (v n) 2 ∧ (∫ x, ‖v n x‖ ^ 2) ≤ ∫ x, ‖f x‖ ^ 2)
    (ht : ∀ᵐ x, Tendsto (fun n => v n x) atTop (𝓝 (f x))) : StrongL2 v f := by
  have hpar (n : ℕ) : (∫ x, ‖v n x + f x‖ ^ 2) + (∫ x, ‖v n x - f x‖ ^ 2) =
      2 * ((∫ x, ‖v n x‖ ^ 2) + (∫ x, ‖f x‖ ^ 2)) := by
    have hplus : Integrable (fun x => ‖v n x + f x‖ ^ 2) := ((hv n).1.add hf).norm.integrable_sq
    have hminus : Integrable (fun x => ‖v n x - f x‖ ^ 2) := ((hv n).1.sub hf).norm.integrable_sq
    rw [← integral_add hplus hminus,
      ← integral_add (hv n).1.norm.integrable_sq hf.norm.integrable_sq, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      parallelogram_law_with_norm ℂ (v n x) (f x))
  refine tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun n =>
    he.trans_le (integral_nonneg fun _ => sq_nonneg _), ?_⟩
  intro ε he
  by_contra h
  simp only [not_eventually, not_lt] at h
  choose k hk hbad using frequently_atTop.mp h
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hb (n : ℕ) : (∫ x, ‖v (k n) x + f x‖ ^ 2) ≤ 4 * (∫ x, ‖f x‖ ^ 2) - ε := by
    linarith [hpar (k n), hbad n, (hv (k n)).2]
  have hl := integral_le_of_nonneg_ae_limit
    (u := fun n x => ‖v (k n) x + f x‖ ^ 2) (f := fun x => ‖f x + f x‖ ^ 2)
    (fun n => ((hv (k n)).1.add hf).norm.integrable_sq) (hf.add hf).norm.integrable_sq
    (fun _ => Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => sq_nonneg _)
    (ht.mono fun x hx => ((hx.comp hkt).add_const (f x)).norm.pow 2)
    ((integral_nonneg fun _ => sq_nonneg _).trans (hb 0)) hb
  have heq : (∫ x, ‖f x + f x‖ ^ 2) = 4 * (∫ x, ‖f x‖ ^ 2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hh := parallelogram_law_with_norm ℂ (f x) (f x)
    rw [sub_self, norm_zero] at hh
    linarith
  linarith

private lemma toLp_sq (hf : MemLp f 2) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [lp_norm_sq]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem StrongL2.toLp_tendsto (h : StrongL2 v f) (hv : ∀ n, MemLp (v n) 2)
    (hf : MemLp f 2) :
    Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hf.toLp f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh : Tendsto (fun n => ‖(hv n).toLp (v n) - hf.toLp f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [← MemLp.toLp_sub, toLp_sq, Pi.sub_apply]
    exact h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt

theorem StrongL2.integral_sq (h : StrongL2 v f) (hv : ∀ n, MemLp (v n) 2)
    (hf : MemLp f 2) :
    Tendsto (fun n => ∫ x, ‖v n x‖ ^ 2) atTop (𝓝 (∫ x, ‖f x‖ ^ 2)) := by
  simpa only [toLp_sq] using (h.toLp_tendsto hv hf).norm.pow 2

end L2

theorem mollify_strongL2 {f : Configuration N → ℂ} (hf : MemLp f 2) :
    StrongL2 (fun m => mollify m f) f :=
  strongL2_of_ae_contraction hf (fun m => mollify_contraction m hf) (mollify_ae_tendsto hf)

def StrongH1 (v : ℕ → FormVector N) (u : FormVector N) : Prop :=
  (∀ s, StrongL2 (fun n => (v n).value s) (u.value s)) ∧
  (∀ s i a, StrongL2 (fun n => (v n).gradient s i a) (u.gradient s i a))

theorem mollifyFermion_strongH1 (hu : SobolevFermion u) :
    StrongH1 (fun m => mollifyFermion m u) u :=
  ⟨fun s => mollify_strongL2 (hu.1 s), fun s i a => mollify_strongL2 (hu.2.1 s i a)⟩

section Hardy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma weak_sub {f g F G : E → ℂ} {v : E} (hf : MemLp f 2) (hg : MemLp g 2)
    (hF : MemLp F 2) (hG : MemLp G 2)
    (hw : IsWeakDerivative v f g) (hW : IsWeakDerivative v F G) :
    IsWeakDerivative v (fun x => f x - F x) (fun x => g x - G x) := by
  intro φ hφ hc
  have hi := test_deriv_memLp hφ hc v
  have hj := test_memLp hφ hc
  simp only [sub_mul]
  have h1 := integral_sub (hf.integrable_mul hi) (hF.integrable_mul hi)
  have h2 := integral_sub (hg.integrable_mul hj) (hG.integrable_mul hj)
  simp only [Pi.mul_apply] at h1 h2
  rw [h1, h2, hw φ hφ hc, hW φ hφ hc]
  ring

private lemma root_mem (P : E →L[ℝ] Space) (v : Fin 3 → E)
    (hP : ∀ a, P (v a) = EuclideanSpace.single a 1)
    {f : E → ℂ} {g : Fin 3 → E → ℂ} (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2)
    (hw : ∀ a, IsWeakDerivative (v a) f (g a)) :
    MemLp (fun x => f x / (Real.sqrt ‖P x‖ : ℂ)) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.div₀
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp P.continuous.norm)
      ).aestronglyMeasurable)).mpr
  change Integrable (fun x => ‖f x / (Real.sqrt ‖P x‖ : ℂ)‖ ^ 2)
  simp_rw [div_sqrt_norm_sq]
  exact linear_coulomb_integrable P v hP hf hg hw

private lemma hardy_to_root (r a : ℝ) (hr : 0 ≤ r) :
    a ^ 2 / r ≤ a ^ 2 + a ^ 2 / (4 * r ^ 2) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]
    simpa using sq_nonneg a
  field_simp
  nlinarith [sq_nonneg (a * (2 * r - 1))]

/-- Only the three derivatives transverse to the singular set are needed. -/
theorem strongL2_coulomb (P : E →L[ℝ] Space) (v : Fin 3 → E)
    (hP : ∀ a, P (v a) = EuclideanSpace.single a 1)
    {f : E → ℂ} {g : Fin 3 → E → ℂ} {F : ℕ → E → ℂ} {G : ℕ → Fin 3 → E → ℂ}
    (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2)
    (hw : ∀ a, IsWeakDerivative (v a) f (g a))
    (hF : ∀ n, MemLp (F n) 2) (hG : ∀ n a, MemLp (G n a) 2)
    (hW : ∀ n a, IsWeakDerivative (v a) (F n) (G n a))
    (ht : StrongL2 F f) (hd : ∀ a, StrongL2 (fun n => G n a) (g a)) :
    Tendsto (fun n => ∫ x, ‖F n x‖ ^ 2 / ‖P x‖) atTop (𝓝 (∫ x, ‖f x‖ ^ 2 / ‖P x‖)) := by
  have hroot : StrongL2 (fun n x => F n x / (Real.sqrt ‖P x‖ : ℂ))
      (fun x => f x / (Real.sqrt ‖P x‖ : ℂ)) := by
    have hlim : Tendsto (fun n => (∫ x, ‖F n x - f x‖ ^ 2) +
        ∑ a, ∫ x, ‖G n a x - g a x‖ ^ 2) atTop (𝓝 0) := by
      have hs : Tendsto (fun n => ∑ a, ∫ x, ‖G n a x - g a x‖ ^ 2) atTop
          (𝓝 (∑ _ : Fin 3, (0 : ℝ))) := tendsto_finsetSum _ fun a _ => hd a
      simp only [Finset.sum_const_zero] at hs
      unfold StrongL2 at ht
      simpa only [zero_add] using ht.add hs
    apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) _ hlim
    intro n
    have hdf : MemLp (fun x => F n x - f x) 2 := (hF n).sub hf
    have hdg (a) : MemLp (fun x => G n a x - g a x) 2 := (hG n a).sub (hg a)
    have hdw (a) := weak_sub (hF n) (hG n a) hf (hg a) (hW n a) (hw a)
    obtain ⟨hi, hb⟩ := linear_hardy_bound P v hP hdf hdg hdw
    refine le_trans ?_ (add_le_add (le_refl _) hb)
    rw [← integral_add hdf.norm.integrable_sq hi]
    simp only [← sub_div, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (norm_nonneg _)]
    exact integral_mono (linear_coulomb_integrable P v hP hdf hdg hdw)
      (hdf.norm.integrable_sq.add hi) fun x => hardy_to_root _ _ (norm_nonneg _)
  simpa only [div_sqrt_norm_sq] using hroot.integral_sq
    (fun n => root_mem P v hP (hF n) (hG n) (hW n)) (root_mem P v hP hf hg hw)

end Hardy

section Continuity

variable {v : ℕ → FormVector N}

theorem StrongH1.nuclear (h : StrongH1 v u) (hv : ∀ n, SobolevFermion (v n))
    (hu : SobolevFermion u) (s : Spins N) (i : Fin N) :
    Tendsto (fun n => ∫ x, ‖(v n).value s x‖ ^ 2 / ‖x i‖) atTop
      (𝓝 (∫ x, ‖u.value s x‖ ^ 2 / ‖x i‖)) :=
  strongL2_coulomb (electronProjection i) (direction i)
    (by intro a; simp [electronProjection, direction]) (hu.1 s) (hu.2.1 s i)
    (hu.2.2.1 s i) (fun n => (hv n).1 s) (fun n => (hv n).2.1 s i)
    (fun n => (hv n).2.2.1 s i) (h.1 s) (h.2 s i)

theorem StrongH1.pair (h : StrongH1 v u) (hv : ∀ n, SobolevFermion (v n))
    (hu : SobolevFermion u) (s : Spins N) (i j : Fin N) (hij : i ≠ j) :
    Tendsto (fun n => ∫ x, ‖(v n).value s x‖ ^ 2 / ‖x i - x j‖) atTop
      (𝓝 (∫ x, ‖u.value s x‖ ^ 2 / ‖x i - x j‖)) :=
  strongL2_coulomb (electronProjection i - electronProjection j) (direction i)
    (by intro a; simp [electronProjection, direction, hij.symm]) (hu.1 s) (hu.2.1 s i)
    (hu.2.2.1 s i) (fun n => (hv n).1 s) (fun n => (hv n).2.1 s i)
    (fun n => (hv n).2.2.1 s i) (h.1 s) (h.2 s i)

theorem StrongH1.mass (h : StrongH1 v u) (hv : ∀ n, SobolevFermion (v n))
    (hu : SobolevFermion u) : Tendsto (fun n => formMass (v n)) atTop (𝓝 (formMass u)) := by
  unfold formMass
  exact tendsto_finsetSum _ fun s _ => (h.1 s).integral_sq (fun n => (hv n).1 s) (hu.1 s)

theorem StrongH1.energy (h : StrongH1 v u) (hv : ∀ n, SobolevFermion (v n))
    (hu : SobolevFermion u) (Z : ℝ) :
    Tendsto (fun n => formEnergy Z (v n)) atTop (𝓝 (formEnergy Z u)) := by
  unfold formEnergy
  apply Tendsto.add
  · apply Tendsto.sub
    · apply Tendsto.const_mul
      apply tendsto_finsetSum; intro s _
      apply tendsto_finsetSum; intro i _
      apply tendsto_finsetSum; intro a _
      exact (h.2 s i a).integral_sq (fun n => (hv n).2.1 s i a) (hu.2.1 s i a)
    · apply Tendsto.const_mul
      apply tendsto_finsetSum; intro s _
      apply tendsto_finsetSum; intro i _
      exact h.nuclear hv hu s i
  · apply tendsto_finsetSum; intro s _
    apply tendsto_finsetSum; intro i _
    apply tendsto_finsetSum; intro j _
    by_cases hij : i < j
    · simp only [ite_eq_left hij]
      exact h.pair hv hu s i j hij.ne
    · simp only [ite_eq_right hij]
      exact tendsto_const_nhds

end Continuity

section Weighted

variable {E : Type*} [TopologicalSpace E] [MeasureSpace E] [BorelSpace E]
  {f g : E → ℂ} {F G : ℕ → E → ℂ}

private lemma compact_weight_mem {K : Set E} (hK : IsCompact K) {w : E → ℝ}
    (hw : Continuous w) (hf : MemLp f 2) (hs : ∀ᵐ x, x ∉ K → f x = 0) :
    MemLp (fun x => w x • f x) 2 := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  apply (hf.norm.const_mul C).mono' (hw.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  filter_upwards [hs] with x hx
  by_cases h : x ∈ K
  · change ‖w x • f x‖ ≤ C * ‖f x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x h) (norm_nonneg _)
  · simp [hx h]

theorem StrongL2.compact_weight (h : StrongL2 F f)
    (hF : ∀ n, MemLp (F n) 2) (hf : MemLp f 2)
    {K : Set E} (hK : IsCompact K) (hS : ∀ n, ∀ᵐ x, x ∉ K → F n x = 0)
    (hs : ∀ᵐ x, x ∉ K → f x = 0) {w : E → ℝ} (hw : Continuous w) :
    StrongL2 (fun n x => w x • F n x) (fun x => w x • f x) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  unfold StrongL2 at *
  have ht := h.const_mul (C ^ 2)
  rw [mul_zero] at ht
  apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) _ ht
  intro n
  have hdf : MemLp (fun x => F n x - f x) 2 := (hF n).sub hf
  have hds : ∀ᵐ x, x ∉ K → F n x - f x = 0 := by
    filter_upwards [hS n, hs] with x h1 h2 hx
    rw [h1 hx, h2 hx, sub_zero]
  simp only [← smul_sub]
  rw [← integral_const_mul]
  apply integral_mono_ae (compact_weight_mem hK hw hdf hds).norm.integrable_sq
    (hdf.norm.integrable_sq.const_mul _)
  filter_upwards [hds] with x hx
  by_cases hxK : x ∈ K
  · rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC x hxK) 2)
      (sq_nonneg _)
  · simp [hx hxK]

omit [TopologicalSpace E] [BorelSpace E] in
private lemma toLp_inner (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

theorem StrongL2.weighted_pairing (h : StrongL2 F f) (h' : StrongL2 G g)
    (hF : ∀ n, MemLp (F n) 2) (hf : MemLp f 2)
    (hG : ∀ n, MemLp (G n) 2) (hg : MemLp g 2)
    {K : Set E} (hK : IsCompact K) (hS : ∀ n, ∀ᵐ x, x ∉ K → F n x = 0)
    (hs : ∀ᵐ x, x ∉ K → f x = 0) {w : E → ℝ} (hw : Continuous w) :
    Tendsto (fun n => ∫ x, w x * ⟪F n x, G n x⟫_ℝ) atTop
      (𝓝 (∫ x, w x * ⟪f x, g x⟫_ℝ)) := by
  have ht := (h.compact_weight hF hf hK hS hs hw).toLp_tendsto
    (fun n => compact_weight_mem hK hw (hF n) (hS n)) (compact_weight_mem hK hw hf hs)
  simpa only [toLp_inner, real_inner_smul_left] using
    ht.inner (𝕜 := ℝ) (h'.toLp_tendsto hG hg)

theorem StrongL2.weighted_sq (h : StrongL2 F f)
    (hF : ∀ n, MemLp (F n) 2) (hf : MemLp f 2)
    {K : Set E} (hK : IsCompact K) (hS : ∀ n, ∀ᵐ x, x ∉ K → F n x = 0)
    (hs : ∀ᵐ x, x ∉ K → f x = 0) {w : E → ℝ} (hw : Continuous w) :
    Tendsto (fun n => ∫ x, w x * ‖F n x‖ ^ 2) atTop
      (𝓝 (∫ x, w x * ‖f x‖ ^ 2)) := by
  simpa only [real_inner_self_eq_norm_sq] using
    h.weighted_pairing h hF hf hF hf hK hS hs hw

private lemma weighted_integrable {K : Set E} (hK : IsCompact K) {w : E → ℝ}
    (hw : Continuous w) (hf : MemLp f 2) (hg : MemLp g 2) (hs : ∀ᵐ x, x ∉ K → f x = 0) :
    Integrable (fun x => w x * ⟪f x, g x⟫_ℝ) := by
  have hm := compact_weight_mem hK hw hf hs
  apply (L2.integrable_inner (𝕜 := ℝ) (hm.toLp _) (hg.toLp _)).congr
  filter_upwards [hm.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, real_inner_smul_left]

theorem StrongL2.weighted_kinetic (h : StrongL2 F f) (h' : StrongL2 G g)
    (hF : ∀ n, MemLp (F n) 2) (hf : MemLp f 2)
    (hG : ∀ n, MemLp (G n) 2) (hg : MemLp g 2)
    {K : Set E} (hK : IsCompact K) (hS : ∀ n, ∀ᵐ x, x ∉ K → F n x = 0 ∧ G n x = 0)
    (hs : ∀ᵐ x, x ∉ K → f x = 0 ∧ g x = 0) {w c : E → ℝ} (hw : Continuous w)
    (hc : Continuous c) :
    Tendsto (fun n => ∫ x, w x * ‖G n x‖ ^ 2 + c x * (⟪F n x, G n x⟫_ℂ).re)
      atTop (𝓝 (∫ x, w x * ‖g x‖ ^ 2 + c x * (⟪f x, g x⟫_ℂ).re)) := by
  have h1 := h'.weighted_sq hG hg hK (fun n => (hS n).mono fun _ hx hy => (hx hy).2)
    (hs.mono fun _ hx hy => (hx hy).2) hw
  have h2 := h.weighted_pairing h' hF hf hG hg hK
    (fun n => (hS n).mono fun _ hx hy => (hx hy).1) (hs.mono fun _ hx hy => (hx hy).1) hc
  have he (p q : E → ℂ) (hp : MemLp p 2) (hq : MemLp q 2)
      (hz : ∀ᵐ x, x ∉ K → p x = 0 ∧ q x = 0) :
      (∫ x, w x * ‖q x‖ ^ 2 + c x * (⟪p x, q x⟫_ℂ).re) =
      (∫ x, w x * ‖q x‖ ^ 2) + ∫ x, c x * ⟪p x, q x⟫_ℝ := by
    have hi := weighted_integrable hK hw hq hq (hz.mono fun _ hx hy => (hx hy).2)
    simp only [real_inner_self_eq_norm_sq] at hi
    have hre (u v : ℂ) : (⟪u, v⟫_ℂ).re = ⟪u, v⟫_ℝ := rfl
    simp_rw [hre]
    exact integral_add hi (weighted_integrable hK hc hp hq (hz.mono fun _ hx hy => (hx hy).1))
  simp_rw [he f g hf hg hs, fun n => he (F n) (G n) (hF n) (hG n) (hS n)]
  exact h1.add h2

end Weighted

/-- Continuity of the expanded one-particle screened form. Taking the identity
projection gives the three-dimensional version. A particle projection gives
the same result before integrating out the other coordinates. -/
theorem weighted_screened_form_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (P : E →L[ℝ] Space) (v : Fin 3 → E) (hP : ∀ a, P (v a) = EuclideanSpace.single a 1)
    (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) {R : ℝ}
    {f : E → ℂ} {g : Fin 3 → E → ℂ} {F : ℕ → E → ℂ} {G : ℕ → Fin 3 → E → ℂ}
    (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2)
    (hw : ∀ a, IsWeakDerivative (v a) f (g a))
    (hF : ∀ n, MemLp (F n) 2) (hG : ∀ n a, MemLp (G n a) 2)
    (hW : ∀ n a, IsWeakDerivative (v a) (F n) (G n a))
    (hs : ∀ᵐ x, x ∉ closedBall (0 : E) R → f x = 0 ∧ ∀ a, g a x = 0)
    (hT : ∀ n, ∀ᵐ x, x ∉ closedBall (0 : E) R → F n x = 0 ∧ ∀ a, G n a x = 0)
    (ht : StrongL2 F f) (hd : ∀ a, StrongL2 (fun n => G n a) (g a)) :
    let q := fun (u : E → ℂ) (d : Fin 3 → E → ℂ) =>
      (1/2 : ℝ) * (∑ a, ∫ x, (β + ‖P x‖ ^ 2) * ‖d a x‖ ^ 2 +
        2 * P x a * (⟪u x, d a x⟫_ℂ).re) -
      Z * β * (∫ x, ‖u x‖ ^ 2 / ‖P x‖) + (∫ x, S ‖P x‖ * ‖u x‖ ^ 2)
    Tendsto (fun n => q (F n) (G n)) atTop (𝓝 (q f g)) := by
  have hk := isCompact_closedBall (0 : E) R
  have hs' := hs.mono fun _ hx h => (hx h).1
  have hT' (n) := (hT n).mono fun _ hx h => (hx h).1
  dsimp only
  apply Tendsto.add
  · apply Tendsto.sub
    · apply Tendsto.const_mul
      apply tendsto_finsetSum; intro a _
      exact ht.weighted_kinetic (hd a) hF hf (fun n => hG n a) (hg a) hk
        (fun n => (hT n).mono fun _ hx h => ⟨(hx h).1, (hx h).2 a⟩)
        (hs.mono fun _ hx h => ⟨(hx h).1, (hx h).2 a⟩)
        (continuous_const.add (P.continuous.norm.pow 2))
        (continuous_const.mul ((EuclideanSpace.proj a).continuous.comp P.continuous))
    · exact (strongL2_coulomb P v hP hf hg hw hF hG hW ht hd).const_mul _
  · exact ht.weighted_sq hF hf hk hT' hs' (hS.comp P.continuous.norm)

/-- Spin sum in the same order as the one-body screened energy at particle `i`.
The zero support of the weak gradient outside the common ball follows from
the almost-everywhere limit of the classical gradients. -/
theorem mollifyFermion_screenedAt_tendsto (hu : SobolevFermion u) {R : ℝ}
    (hs : SupportedInBox u R) (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (i : Fin N) :
    let q := fun (v : FormVector N) =>
      (1/2 : ℝ) * (∑ s, ∑ a, ∫ x, (β + ‖x i‖ ^ 2) * ‖v.gradient s i a x‖ ^ 2 +
        2 * x i a * (⟪v.value s x, v.gradient s i a x⟫_ℂ).re) -
      Z * β * (∑ s, ∫ x, ‖v.value s x‖ ^ 2 / ‖x i‖) +
      (∑ s, ∫ x, S ‖x i‖ * ‖v.value s x‖ ^ 2)
    Tendsto (fun m => q (mollifyFermion m u)) atTop (𝓝 (q u)) := by
  let D := max 0 (R + 2)
  let K := closedBall (0 : Configuration N) D
  have hT (s : Spins N) (m : ℕ) (x : Configuration N) (hx : x ∉ K) :
      (mollifyFermion m u).value s x = 0 ∧ ∀ a, (mollifyFermion m u).gradient s i a x = 0 := by
    have h : ∃ j, D < ‖x j‖ := by
      simp only [K, mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (show 0 ≤ D from le_max_left _ _), not_forall, not_le] at hx
      exact hx
    obtain ⟨j,hj⟩ := h
    have hm : mollifierRadius m ≤ 2 :=
      div_le_self (by norm_num) (by simp)
    have hlt : R + mollifierRadius m < ‖x j‖ :=
      (add_le_add_right hm R).trans_lt ((le_max_right 0 (R+2)).trans_lt hj)
    exact ⟨mollifyFermion_support m hs s x j hlt.le,
      fun a => mollifyFermion_gradient_support m hu hs s x j i a hlt⟩
  have hz (s : Spins N) : ∀ᵐ x, x ∉ K → u.value s x = 0 ∧ ∀ a, u.gradient s i a x = 0 := by
    filter_upwards [mollify_ae_tendsto (hu.1 s),
      ae_all_iff.mpr (fun a => mollify_ae_tendsto (hu.2.1 s i a))] with x hv hg hx
    exact ⟨tendsto_nhds_unique hv (tendsto_const_nhds.congr fun m => (hT s m x hx).1.symm),
      fun a => tendsto_nhds_unique (hg a)
        (tendsto_const_nhds.congr fun m => ((hT s m x hx).2 a).symm)⟩
  have hv (m : ℕ) := mollifyFermion_sobolev m hu hs
  have ht := mollifyFermion_strongH1 hu
  dsimp only
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply tendsto_finsetSum; intro s _
  have hp := weighted_screened_form_tendsto (electronProjection i) (direction i)
    (by intro a; simp [electronProjection, direction]) Z β hS (R := D)
    (hu.1 s) (hu.2.1 s i) (hu.2.2.1 s i)
    (fun m => (hv m).1 s) (fun m => (hv m).2.1 s i) (fun m => (hv m).2.2.1 s i)
    (hz s) (fun m => Eventually.of_forall (hT s m)) (ht.1 s) (ht.2 s i)
  simpa only [Finset.mul_sum, electronProjection, ContinuousLinearMap.proj_apply] using hp

end W4Ionization.Unconditional
