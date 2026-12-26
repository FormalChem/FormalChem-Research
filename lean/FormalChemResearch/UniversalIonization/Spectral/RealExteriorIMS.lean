module

public import FormalChemResearch.UniversalIonization.Spectral.RealEigenstate
public import FormalChemResearch.UniversalIonization.HeliumDianion.He4Geometry

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter
open scoped Topology InnerProductSpace

noncomputable section
variable {n : ℕ}
attribute [local irreducible] fermionGraph fermionGraphValue graphComponent graphFormVector
  coulombFormOperator formEnergy FermionMultiplier.apply FermionLipschitzMultiplier.apply

def minRadius (x : Configuration (n+1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => ‖x i‖

theorem minRadius_le (x : Configuration (n+1)) (i : Fin (n+1)) : minRadius x ≤ ‖x i‖ :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem minRadius_attained (x : Configuration (n+1)) : ∃ i, minRadius x = ‖x i‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => ‖x i‖)
  exact ⟨i, hi⟩

theorem minRadius_nonneg (x : Configuration (n+1)) : 0 ≤ minRadius x :=
  Finset.le_inf' _ _ fun _ _ => norm_nonneg _

theorem minRadius_lipschitz : LipschitzWith 1 (minRadius (n := n)) := by
  apply LipschitzWith.of_le_add
  intro x y
  obtain ⟨i, hi⟩ := minRadius_attained y
  rw [hi]
  exact (minRadius_le x i).trans (by
    linarith [norm_sub_norm_le (x i) (y i),
      show ‖x i - y i‖ ≤ dist x y by rw [← dist_eq_norm]; exact dist_le_pi_dist x y i])

theorem minRadius_permute (x : Configuration (n+1)) (π : Equiv.Perm (Fin (n+1))) :
    minRadius (x ∘ π) = minRadius x := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    simpa using minRadius_le (x ∘ π) (π.symm i)
  · exact Finset.le_inf' _ _ fun i _ => minRadius_le x (π i)

def g_L (b L : ℝ) (x : Configuration (n+1)) : ℝ := min (max 0 (minRadius x - b)) L

theorem g_L_lipschitz (b L : ℝ) : LipschitzWith 1 (g_L (n := n) b L) := by
  have h : LipschitzWith 1 (fun x : Configuration (n+1) => minRadius x - b) := by
    apply LipschitzWith.of_le_add
    intro x y
    have hh := minRadius_lipschitz.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hh
    linarith [le_abs_self (minRadius x - minRadius y)]
  exact (h.const_max 0).min_const L

def exteriorMultiplier (n : ℕ) (b L : ℝ) (hL : 0 < L) :
    FermionLipschitzMultiplier (n+1) where
  value := g_L b L
  constant := 1
  lipschitz := g_L_lipschitz b L
  bound := ⟨L, fun x => by
    unfold g_L
    rw [abs_of_nonneg (le_min (le_max_left _ _) hL.le)]
    exact min_le_right _ _⟩
  symmetric π x := by simp only [g_L, minRadius_permute]

private theorem ae_space_radius_ne (r : ℝ) : ∀ᵐ y : Space, ‖y‖ ≠ r := by
  rw [ae_iff]
  simpa only [not_not, Metric.sphere, dist_zero_right] using
    (Measure.addHaar_sphere (volume : Measure Space) 0 r)

theorem ae_radius_ne (i : Fin (n+1)) (r : ℝ) :
    ∀ᵐ x : Configuration (n+1), ‖x i‖ ≠ r :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => (volume : Measure Space)) i).ae
    (ae_space_radius_ne r)

theorem ae_pair_radius_ne (i j : Fin (n+1)) (h : i ≠ j) :
    ∀ᵐ x : Configuration (n+1), ‖x i‖ ≠ ‖x j‖ := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
  have hp : ∀ᵐ z : Space × Configuration n, ‖z.2 l‖ ≠ ‖z.1‖ := by
    apply Measure.ae_prod_iff_ae_ae (by
      exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl) |>.mpr
    exact Eventually.of_forall fun y =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space)) l).ae
        (ae_space_radius_ne ‖y‖)
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space) j).quasiMeasurePreserving.ae hp

private theorem radius_derivative (x : Configuration (n+1)) (i j : Fin (n+1))
    (a : Fin 3) (b : ℝ) (hx : x i ≠ 0) :
    lineDeriv ℝ (fun y : Configuration (n+1) => ‖y i‖ - b) x (direction j a) =
      if i = j then x i a / ‖x i‖ else 0 := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) i x).norm_sq.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).sub_const b)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
  by_cases hij : i = j
  · subst j
    simp [direction, EuclideanSpace.inner_single_right]
    ring
  · simp [direction, hij]

private theorem minRadius_local (x : Configuration (n+1)) (i : Fin (n+1))
    (hi : minRadius x = ‖x i‖)
    (hx : ∀ j, i ≠ j → ‖x i‖ ≠ ‖x j‖) :
    minRadius =ᶠ[𝓝 x] fun y => ‖y i‖ := by
  have ht : ∀ᶠ y : Configuration (n+1) in 𝓝 x, ∀ j, ‖y i‖ ≤ ‖y j‖ := by
    refine eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · subst j; exact Eventually.of_forall fun _ => le_rfl
    have hlt := (hi.ge.trans (minRadius_le x j)).lt_of_ne (hx j hij)
    exact (Filter.Tendsto.eventually_lt ((continuous_apply i).norm.tendsto x)
      ((continuous_apply j).norm.tendsto x) hlt).mono fun _ h => h.le
  exact ht.mono fun y hy => le_antisymm (minRadius_le y i) (Finset.le_inf' _ _ fun j _ => hy j)


theorem g_L_gradient_bound (b : ℝ) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x : Configuration (n+1),
      ∑ j, ∑ a, (lineDeriv ℝ (g_L b L) x (direction j a)) ^ 2 ≤
        if b ≤ minRadius x then 1 else 0 := by
  have hp : ∀ᵐ x : Configuration (n+1), ∀ i j, i ≠ j → ‖x i‖ ≠ ‖x j‖ := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact (ae_pair_radius_ne i j h).mono fun _ hx _ => hx
  filter_upwards [hp, ae_all_iff.mpr (fun i : Fin (n+1) => ae_radius_ne i b),
    ae_all_iff.mpr (fun i : Fin (n+1) => ae_radius_ne i (b+L)),
    ae_all_iff.mpr (fun i : Fin (n+1) => configuration_nuclear_ne i)] with x hx hb ht hn
  obtain ⟨i, hi⟩ := minRadius_attained x
  have hc := minRadius_lipschitz.continuous.tendsto x
  rcases lt_or_gt_of_ne (show minRadius x ≠ b by rw [hi]; exact hb i) with h|h
  · have he : g_L b L =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hc.eventually (eventually_lt_nhds h)] with y hy
      simp only [g_L, max_eq_left (sub_nonpos.mpr hy.le), min_eq_left hL.le]
    simp_rw [he.lineDeriv_eq (𝕜 := ℝ)]
    simp only [lineDeriv, deriv_const, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, ite_eq_right (not_le.mpr h), le_refl]
  rw [ite_eq_left h.le]
  rcases lt_or_gt_of_ne (show minRadius x ≠ b+L by rw [hi]; exact ht i) with hl|hl
  · have he : g_L b L =ᶠ[𝓝 x] fun y => ‖y i‖ - b := by
      filter_upwards [hc.eventually (eventually_gt_nhds h),
        hc.eventually (eventually_lt_nhds hl), minRadius_local x i hi (hx i)] with y hy hz he
      rw [g_L, max_eq_right (sub_nonneg.mpr hy.le), min_eq_left (by linarith), he]
    simp_rw [he.lineDeriv_eq (𝕜 := ℝ), radius_derivative x i _ _ b (hn i)]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn i))), le_refl]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · have he : g_L b L =ᶠ[𝓝 x] fun _ => L := by
      filter_upwards [hc.eventually (eventually_gt_nhds hl)] with y hy
      exact min_eq_right (le_max_of_le_right (by linarith))
    simp_rw [he.lineDeriv_eq (𝕜 := ℝ)]
    simp [lineDeriv]

def exteriorIndicator (b : ℝ) (x : Configuration (n+1)) : ℝ :=
  if b ≤ minRadius x then 1 else 0

private theorem exterior_integrable (b : ℝ) (F : fermionGraph (n+1)) (s : Spins (n+1)) :
    Integrable (fun x => exteriorIndicator b x * ‖graphComponent s none F x‖ ^ 2) := by
  apply (graph_sq_integrable F s).bdd_mul (c := 1)
  · exact (Measurable.ite (measurableSet_le measurable_const
      minRadius_lipschitz.continuous.measurable) measurable_const measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by unfold exteriorIndicator; split <;> simp


private theorem ims_error_le (F : fermionGraph (n+1)) (b : ℝ) {L : ℝ} (hL : 0 < L) :
    (∑ s, ∑ j, ∑ a, ∫ x, (lineDeriv ℝ (g_L b L) x (direction j a)) ^ 2 *
      ‖graphComponent s none F x‖ ^ 2) ≤ weightedMass F (exteriorIndicator b) := by
  apply Finset.sum_le_sum
  intro s _
  let w := fun (j : Fin (n+1)) (a : Fin 3) (x : Configuration (n+1)) =>
    (lineDeriv ℝ (g_L b L) x (direction j a)) ^ 2 * ‖graphComponent s none F x‖ ^ 2
  have hi (j : Fin (n+1)) (a : Fin 3) : Integrable (w j a) := by
    apply (graph_sq_integrable F s).bdd_mul (c := ‖direction j a‖ ^ 2)
    · exact (aestronglyMeasurable_lineDeriv (g_L_lipschitz b L).continuous volume).pow 2
    · refine Eventually.of_forall fun x => ?_
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa using norm_lineDeriv_le_of_lipschitz ℝ (g_L_lipschitz b L)
        (x₀ := x) (v := direction j a)
  have hj (j) := integrable_finsetSum Finset.univ (fun a _ => hi j a)
  change (∑ j, ∑ a, ∫ x, w j a x) ≤ _
  simp_rw [← integral_finsetSum _ (fun a _ => hi _ a)]
  rw [← integral_finsetSum _ (fun j _ => hj j)]
  apply integral_mono_ae (integrable_finsetSum _ fun j _ => hj j) (exterior_integrable b F s)
  filter_upwards [g_L_gradient_bound (n := n) b hL] with x hx
  simp only [w, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

def ExteriorLower (Z b Eext : ℝ) (N : ℕ) : Prop :=
  ∀ G : fermionGraph N, (∀ s, ∀ᵐ x, (∃ i, ‖x i‖ ≤ b) → graphComponent s none G x = 0) →
    Eext * ‖fermionGraphValue N G‖ ^ 2 ≤ formEnergy Z (graphFormVector G)

variable {Z b e d Eext U : ℝ} {F : fermionGraph (n+1)}

set_option maxHeartbeats 950000 in
theorem exterior_ims (hF : WeakEigen Z e F) (he : e ≤ U)
    (hgap : U + d ≤ Eext) (hext : ExteriorLower Z b Eext (n+1)) {L : ℝ} (hL : 0 < L) :
    d * weightedMass F (fun x => g_L b L x ^ 2) ≤
      1 / 2 * weightedMass F (exteriorIndicator b) := by
  let p := exteriorMultiplier n b L hL
  have hs (s : Spins (n+1)) : ∀ᵐ x, (∃ i, ‖x i‖ ≤ b) → graphComponent s none (p.apply F) x = 0 := by
    filter_upwards [p.apply_value F s] with x hx
    rintro ⟨i, hi⟩
    rw [hx]
    change (g_L b L x : ℂ) * _ = 0
    rw [g_L, max_eq_left (sub_nonpos.mpr ((minRadius_le x i).trans hi)),
      min_eq_left hL.le, Complex.ofReal_zero, zero_mul]
  have hm : weightedMass F (fun x => g_L b L x ^ 2) = ‖fermionGraphValue (n+1) (p.apply F)‖ ^ 2 := by
    rw [graphValue_norm_sq]
    apply Finset.sum_congr rfl
    intro s _
    rw [l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [p.apply_value F s] with x hx
    rw [hx, scaled_norm_sq]
    rfl
  rw [hm]
  have hims := p.form_ims Z F
  rw [hF.lipschitz_pairing p] at hims
  refine le_trans ?_ (hims.le.trans (mul_le_mul_of_nonneg_left (ims_error_le F b hL) (by norm_num)))
  have hi : d ≤ Eext - e := by linarith
  have h := mul_le_mul_of_nonneg_right hi (sq_nonneg ‖fermionGraphValue (n+1) (p.apply F)‖)
  rw [sub_mul] at h
  exact h.trans (sub_le_sub (hext _ hs) le_rfl)


def exteriorMoment (b d : ℝ) (x : Configuration (n+1)) : ℝ :=
  (max 0 (minRadius x - b)) ^ 2 - 1 / (2*d) * exteriorIndicator b x

private theorem cut_moment_bounds (hb : 0 ≤ b) (hd : 0 < d) (k : ℕ)
    (x : Configuration (n+1)) (m : ℝ) (hm : - (1 / (2*d)) ≤ m)
    (hu : m ≤ exteriorMoment b d x) :
    let t := (truncationMultiplier (n+1) k).value x ^ 2;
    let c := 1 / (2*d);
    let L := 2 * truncationRadius k;
    (-c) ≤ m*t ∧ m*t ≤ L^2 ∧
      m*t ≤ g_L b L x ^ 2 - c * exteriorIndicator b x +
        c * (if truncationRadius k < ‖x‖ then 1 else 0) := by
  intro t c L
  have hc : 0 ≤ c := by unfold c; positivity
  have ht : t ≤ 1 := cut_sq_le_one k x
  have ht0 : 0 ≤ t := sq_nonneg _
  have hw : 0 ≤ exteriorIndicator b x := by unfold exteriorIndicator; split <;> norm_num
  have hw1 : exteriorIndicator b x ≤ 1 := by unfold exteriorIndicator; split <;> norm_num
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (truncationRadius_pos k).le
  have hp : m*t ≤ g_L b L x ^ 2 - c * exteriorIndicator b x * t := by
    by_cases h : max 0 (minRadius x - b) ≤ L
    · rw [g_L, min_eq_left h]
      exact (mul_le_mul_of_nonneg_right hu ht0).trans (by
        unfold exteriorMoment
        rw [sub_mul]
        exact sub_le_sub (mul_le_of_le_one_right (sq_nonneg _) ht) le_rfl)
    · have hi : L < minRadius x - b := (lt_max_iff.mp (not_le.mp h)).resolve_left (not_lt.mpr hL)
      have he : t = 0 := by
        unfold t
        rw [truncation_value_zero k x 0 ((show L ≤ minRadius x by linarith).trans
          (minRadius_le x 0)), zero_pow (by decide : 2 ≠ 0)]
      rw [he, mul_zero, mul_zero, sub_zero]
      exact sq_nonneg _
  refine ⟨(le_mul_of_le_one_right (neg_nonpos.mpr hc) ht).trans
    (mul_le_mul_of_nonneg_right hm ht0), hp.trans ?_, hp.trans ?_⟩
  · exact (sub_le_self _ (mul_nonneg (mul_nonneg hc hw) ht0)).trans
      (pow_le_pow_left₀ (le_min (le_max_left _ _) hL) (min_le_right _ _) 2)
  · split
    · linarith [mul_nonneg (mul_nonneg hc hw) ht0, mul_le_of_le_one_right hc hw1]
    · rename_i h
      have he : t = 1 := by
        unfold t
        rw [truncation_value_one k x (fun i => (norm_le_pi_norm x i).trans (not_lt.mp h)), one_pow]
      rw [he, mul_one, mul_zero, add_zero]

private theorem g_sq_integrable (F : fermionGraph (n+1)) (s : Spins (n+1))
    (b : ℝ) {L : ℝ} (hL : 0 < L) :
    Integrable (fun x => g_L b L x ^ 2 * ‖graphComponent s none F x‖ ^ 2) := by
  apply (graph_sq_integrable F s).bdd_mul (c := L ^ 2)
  · exact ((g_L_lipschitz b L).continuous.pow 2).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min (le_max_left _ _) hL.le) (min_le_right _ _) 2


theorem cut_moment_integrable (hb : 0 ≤ b) (hd : 0 < d) (F : fermionGraph (n+1))
    (k : ℕ) (M : Configuration (n+1) → ℝ) (hm : Measurable M)
    (hl : ∀ x, -(1/(2*d)) ≤ M x) (hu : ∀ x, M x ≤ exteriorMoment b d x) (s : Spins (n+1)) :
    Integrable (fun x => M x * ‖graphComponent s none (cutState F k) x‖ ^ 2) := by
  let t := fun x => (truncationMultiplier (n+1) k).value x ^ 2
  have ht : Measurable t := ((truncationMultiplier (n+1) k).regular.continuous.pow 2).measurable
  have hi : Integrable (fun x => (M x * t x) * ‖graphComponent s none F x‖ ^ 2) := by
    apply (graph_sq_integrable F s).bdd_mul (hm.mul ht).aestronglyMeasurable
      (c := max (1/(2*d)) ((2*truncationRadius k)^2))
    refine Eventually.of_forall fun x => ?_
    have h := cut_moment_bounds hb hd k x (M x) (hl x) (hu x)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans h.1, h.2.1.trans (le_max_right _ _)⟩
  apply hi.congr
  filter_upwards [cutState_value_sq F k s] with x hx
  rw [hx, mul_assoc]

private theorem moment_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p g h t : X → ℝ} {c : ℝ} (hp : Integrable p μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (ht : Integrable t μ)
    (hl : ∀ᵐ x ∂μ, p x ≤ g x - c * h x + c * t x) :
    (∫ x, p x ∂μ) ≤ (∫ x, g x ∂μ) - c * (∫ x, h x ∂μ) + c * (∫ x, t x ∂μ) := by
  have h₁ := integral_add (hg.sub (hh.const_mul c)) (ht.const_mul c)
  simp only [Pi.sub_apply] at h₁
  have hi : Integrable (fun x => g x - c * h x + c * t x) μ :=
    (hg.sub (hh.const_mul c)).add (ht.const_mul c)
  refine (integral_mono_ae hp hi hl).trans_eq ?_
  rw [h₁, integral_sub hg (hh.const_mul c), integral_const_mul, integral_const_mul]

set_option maxHeartbeats 1300000 in
theorem cut_exterior_comparison (hF : WeakEigen Z e F) (he : e ≤ U)
    (hgap : U + d ≤ Eext) (hext : ExteriorLower Z b Eext (n+1)) (hb : 0 ≤ b) (hd : 0 < d)
    (k : ℕ) (M : Configuration (n+1) → ℝ) (hm : Measurable M)
    (hl : ∀ x, -(1/(2*d)) ≤ M x) (hu : ∀ x, M x ≤ exteriorMoment b d x) :
    weightedMass (cutState F k) M ≤ 1/(2*d) * tailMass F k := by
  let L := 2 * truncationRadius k
  let c := 1/(2*d)
  have hL : 0 < L := mul_pos (by norm_num) (truncationRadius_pos k)
  have haux : weightedMass F (fun x => g_L b L x ^ 2) ≤ c * weightedMass F (exteriorIndicator b) := by
    apply le_of_mul_le_mul_left _ hd
    rw [← mul_assoc, show d*c = 1/2 by unfold c; field_simp]
    exact exterior_ims hF he hgap hext hL
  refine le_trans (b := weightedMass F (fun x => g_L b L x ^ 2) -
    c * weightedMass F (exteriorIndicator b) + c * tailMass F k) ?_
    (add_le_of_nonpos_left (sub_nonpos.mpr haux))
  unfold tailMass weightedMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  refine moment_integral_le (cut_moment_integrable hb hd F k M hm hl hu s)
    (g_sq_integrable F s b hL) (exterior_integrable b F s) (tail_integrable F k s) ?_
  filter_upwards [cutState_value_sq F k s] with x hx
  simp only [hx]
  have hh := (cut_moment_bounds hb hd k x (M x) (hl x) (hu x)).2.2
  simpa only [mul_assoc, add_mul, sub_mul, c, L] using
    mul_le_mul_of_nonneg_right hh (sq_nonneg ‖graphComponent s none F x‖)

theorem cut_exterior_moment (hF : WeakEigen Z e F) (he : e ≤ U)
    (hgap : U + d ≤ Eext) (hext : ExteriorLower Z b Eext (n+1)) (hb : 0 ≤ b) (hd : 0 < d)
    (k : ℕ) : weightedMass (cutState F k) (exteriorMoment b d) ≤ 1/(2*d) * tailMass F k := by
  apply cut_exterior_comparison hF he hgap hext hb hd k _ _ _ (fun _ => le_rfl)
  · have hm := minRadius_lipschitz (n := n) |>.continuous.measurable
    unfold exteriorMoment exteriorIndicator
    exact (((measurable_const.max (hm.sub measurable_const)).pow_const 2).sub
      (measurable_const.mul (Measurable.ite (measurableSet_le measurable_const hm)
        measurable_const measurable_const)))
  · intro x
    unfold exteriorMoment exteriorIndicator
    have hc : 0 ≤ 1 / (2*d) := by positivity
    split <;> linarith [sq_nonneg (max 0 (minRadius x - b))]

open HeliumDianion

theorem he4Moment_bounds (x : Configuration (n+1)) :
    -(1/(2*(39/25))) ≤ he4Moment (minRadius x) ∧
      he4Moment (minRadius x) ≤ exteriorMoment (37/20) (39/25) x := by
  unfold he4Moment exteriorMoment exteriorIndicator
  by_cases h : minRadius x < 37/20
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), max_eq_left (sub_nonpos.mpr h.le)]
    constructor <;> norm_num <;> linarith [minRadius_nonneg x]
  rw [ite_eq_right h, ite_eq_left (not_lt.mp h), max_eq_right (sub_nonneg.mpr (not_lt.mp h)), mul_one]
  exact ⟨by linarith [sq_nonneg (minRadius x - 37/20)], le_rfl⟩

theorem he4Moment_measurable : Measurable (fun x : Configuration (n+1) => he4Moment (minRadius x)) := by
  have hm := minRadius_lipschitz (n := n) |>.continuous.measurable
  unfold he4Moment
  exact Measurable.ite (measurableSet_lt hm measurable_const)
    (hm.neg.div_const _) (((hm.sub measurable_const).pow_const 2).sub measurable_const)

theorem he4_cut_moment {F : fermionGraph 4} (hF : WeakEigen 2 e F) (he : e ≤ -(143/50))
    (hext : ExteriorLower 2 (37/20) (-(13/10)) 4) (k : ℕ) :
    3/10 * weightedMass (cutState F k) (fun x => he4Moment (minRadius x)) ≤
      3/(20*(39/25)) * tailMass F k := by
  have h := cut_exterior_comparison hF he (d := 39/25) (by norm_num) hext
    (by norm_num) (by norm_num) k _ he4Moment_measurable
    (fun x => (he4Moment_bounds x).1) (fun x => (he4Moment_bounds x).2)
  linarith

end
end AtomicIonization.Unconditional
