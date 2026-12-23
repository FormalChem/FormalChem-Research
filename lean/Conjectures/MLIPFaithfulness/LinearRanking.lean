import Conjectures.MLIPFaithfulness.Defs
import Mathlib.Topology.MetricSpace.Bounded

namespace Conjectures.MLIPFaithfulness
noncomputable section
variable {m : ℕ}

theorem score_gap (a c x δ : Fin m → ℝ) (b d : ℝ) :
    score a b (x + δ) - score c d (x + δ) =
      score a b x - score c d x + linearScore (a - c) δ := by
  simp only [score, linearScore, Pi.add_apply, Pi.sub_apply, mul_add, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem robust_pair_iff (a c x : Fin m → ℝ) (b d : ℝ)
    {ε : Fin m → ℝ} (he : ∀ r, 0 ≤ ε r) :
    (∀ δ ∈ ErrorBox ε, score c d (x + δ) < score a b (x + δ)) ↔
      radius (a - c) ε < score a b x - score c d x := by
  constructor
  · intro h
    have h' := sub_pos.mpr (h _ (adverse_mem (a - c) he))
    rw [score_gap, adverse_eq] at h'
    linarith
  · intro h δ hδ
    apply sub_pos.mp
    rw [score_gap]
    linarith [(abs_le.mp (linear_bound (a - c) hδ)).1]

theorem robust_winner_iff {ι : Type*} (a : ι → Fin m → ℝ) (b : ι → ℝ) (x : Fin m → ℝ)
    (i : ι) {ε : Fin m → ℝ} (he : ∀ r, 0 ≤ ε r) :
    (∀ δ ∈ ErrorBox ε, ∀ j ≠ i, score (a j) (b j) (x + δ) < score (a i) (b i) (x + δ)) ↔
      ∀ j ≠ i, radius (a i - a j) ε < score (a i) (b i) x - score (a j) (b j) x := by
  simp_rw [← robust_pair_iff _ _ _ _ _ he]
  exact ⟨fun h j hj δ hd => h δ hd j hj, fun h δ hd j hj => h j hj δ hd⟩

theorem robust_region_open {ι : Type*} [Finite ι] (a : ι → Fin m → ℝ) (b : ι → ℝ)
    (i : ι) {ε : Fin m → ℝ} (he : ∀ r, 0 ≤ ε r) :
    IsOpen {x | ∀ δ ∈ ErrorBox ε, ∀ j ≠ i,
      score (a j) (b j) (x + δ) < score (a i) (b i) (x + δ)} := by
  simp_rw [robust_winner_iff a b _ i he, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  apply isOpen_lt continuous_const
  unfold score linearScore
  fun_prop

theorem radius_lt_of_overlap (a c : Fin m → ℝ) {ε : Fin m → ℝ} (he : ∀ r, 0 ≤ ε r)
    (i : Fin m) (hi : 0 < ε i) (hs : 0 < a i * c i) :
    radius (a - c) ε < radius a ε + radius c ε := by
  unfold radius
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro j _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (he j)
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [← add_mul]
    apply mul_lt_mul_of_pos_right _ hi
    rw [Pi.sub_apply]
    rcases mul_pos_iff.mp hs with h | h
    · rw [abs_of_pos h.1, abs_of_pos h.2]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_neg h.1, abs_of_neg h.2]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem radius_le_naive (a c : Fin m → ℝ) {ε : Fin m → ℝ} (he : ∀ r, 0 ≤ ε r) :
    radius (a - c) ε ≤ radius a ε + radius c ε := by
  unfold radius
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (he i)

theorem radius_strict_example :
    ∃ a ε : Fin 1 → ℝ, (∀ r, 0 ≤ ε r) ∧ radius (a - a) ε < 1/2 ∧
      (1 : ℝ)/2 < radius a ε + radius a ε := by
  refine ⟨fun _ => 1, fun _ => 1, by simp, ?_⟩
  norm_num [radius]

theorem product_ranking_iff {α γ : Type*} {A : Set α} {B : Set γ} {f : α → ℝ} {g : γ → ℝ}
    {lo hi : ℝ} (ha : IsLeast (f '' A) lo) (hb : IsGreatest (g '' B) hi) :
    (∀ a ∈ A, ∀ b ∈ B, g b < f a) ↔ sSup (g '' B) < sInf (f '' A) := by
  rw [ha.csInf_eq, hb.csSup_eq]
  constructor
  · obtain ⟨a, ha', rfl⟩ := ha.1
    obtain ⟨b, hb', rfl⟩ := hb.1
    exact fun h => h a ha' b hb'
  · exact fun h a a' b b' =>
      lt_of_le_of_lt (hb.2 ⟨b,b',rfl⟩) (h.trans_le (ha.2 ⟨a,a',rfl⟩))

theorem joint_ranking_iff {α γ : Type*} {S : Set (α × γ)} (f : α → ℝ) (g : γ → ℝ)
    {lo : ℝ} (h : IsLeast ((fun p => f p.1 - g p.2) '' S) lo) :
    (∀ p ∈ S, g p.2 < f p.1) ↔ 0 < sInf ((fun p => f p.1 - g p.2) '' S) := by
  rw [h.csInf_eq]
  obtain ⟨p,hp,rfl⟩ := h.1
  exact ⟨fun H => sub_pos.mpr (H p hp), fun H q hq =>
    sub_pos.mp (H.trans_le (h.2 ⟨q,hq,rfl⟩))⟩

theorem ranking_of_uniform_error {a b a' b' L : ℝ}
    (ha : |a' - a| ≤ L) (hb : |b' - b| ≤ L) (hg : 2*L < a-b) : b' < a' := by
  linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]

structure IsolatedPeak (F : ℝ → ℝ) (x κ ρ Δ : ℝ) : Prop where
  curvature : 0 < κ
  near : ∀ g, |g-x| ≤ ρ → F g ≤ F x - κ/2 * (g-x)^2
  far : ∀ g, ρ ≤ |g-x| → F g ≤ F x - Δ

variable {F : ℝ → ℝ} {x κ ρ Δ ε : ℝ}

theorem IsolatedPeak.level_bound (h : IsolatedPeak F x κ ρ Δ) (he : 2*ε < Δ)
    (g : ℝ) (hg : F x - 2*ε ≤ F g) : |g-x| ≤ 2*Real.sqrt (ε/κ) := by
  have hr : |g-x| ≤ ρ := le_of_not_gt fun h' => by linarith [h.far g h'.le]
  have hs : ((g-x)/2)^2 ≤ ε/κ := by
    apply (le_div_iff₀ h.curvature).mpr
    linarith [h.near g hr]
  have ht := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  linarith

theorem IsolatedPeak.window (h : IsolatedPeak F x κ ρ Δ) (he : 2*ε < Δ)
    {e : ℝ → ℝ} (herr : ∀ g, |e g| ≤ ε) {g : ℝ} (hg : F x + e x ≤ F g + e g) :
    |g-x| ≤ 2*Real.sqrt (ε/κ) := by
  exact h.level_bound he g (by linarith [(abs_le.mp (herr x)).1, (abs_le.mp (herr g)).2])

theorem IsolatedPeak.diameter (h : IsolatedPeak F x κ ρ Δ) (he : 2*ε < Δ) :
    Metric.diam {g | F x - 2*ε ≤ F g} ≤ 4*Real.sqrt (ε/κ) := by
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro a ha b hb
  rw [Real.dist_eq]
  linarith [abs_sub_le a x b, abs_sub_comm x b, h.level_bound he a ha, h.level_bound he b hb]

/-- A bounded continuous perturbation of a parabola attains the endpoint. -/
theorem window_sharp (C : ℝ) (hc : C < 2) :
    ∃ F e : ℝ → ℝ, IsolatedPeak F 0 1 3 4 ∧ 2*(1:ℝ) < 4 ∧
      (∀ g, |e g| ≤ 1) ∧ (∀ g, F g + e g ≤ F 2 + e 2) ∧
      C * Real.sqrt (1/1) < |(2:ℝ)-0| := by
  refine ⟨fun g => -g^2/2, fun g => min 1 (g^2/2-1), ⟨by norm_num, ?_, ?_⟩,
    by norm_num, ?_, ?_, ?_⟩
  · intros; linarith
  · intro g hg
    rw [sub_zero] at hg
    nlinarith [sq_abs g]
  · intro g
    exact abs_le.mpr ⟨le_min (by norm_num) (by nlinarith [sq_nonneg g]), min_le_left _ _⟩
  · intro g
    norm_num
    linarith [min_le_right (1:ℝ) (g^2/2-1)]
  · norm_num; exact hc

/-- Both endpoints of the same quadratic level set attain the diameter bound. -/
theorem diameter_sharp :
    ∃ F : ℝ → ℝ, IsolatedPeak F 0 1 3 4 ∧ 2*(1:ℝ) < 4 ∧
      Metric.diam {g | F 0 - 2*1 ≤ F g} = 4*Real.sqrt (1/1) := by
  let F := fun g : ℝ => -g^2/2
  have h : IsolatedPeak F 0 1 3 4 := by
    refine ⟨by norm_num, ?_, ?_⟩
    · unfold F; intros; linarith
    · intro g hg
      rw [sub_zero] at hg
      unfold F
      nlinarith [sq_abs g]
  have he : 2*(1:ℝ) < 4 := by norm_num
  refine ⟨F, h, he, le_antisymm (h.diameter he) ?_⟩
  have hb : Bornology.IsBounded {g | F 0 - 2*1 ≤ F g} := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨2*Real.sqrt (1/1), ?_⟩
    intro g hg
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact h.level_bound he g hg
  have hd := Metric.dist_le_diam_of_mem hb (x := (-2 : ℝ)) (y := 2)
    (by norm_num [F]) (by norm_num [F])
  norm_num [Real.dist_eq] at hd ⊢
  exact hd

end
end Conjectures.MLIPFaithfulness
