module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi5Exterior.Part02

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open OAI.CoulombAtom MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
namespace AtomicIonization.Unconditional
set_option maxHeartbeats 1000000
open Li5Exterior
namespace Li5Exterior
variable {f : State}
private lemma density_eq (u : FormVector 5) (s : Spins 5)
    (hd : ∀ i j x, fderiv ℝ (u.value s) x (direction i j) = u.gradient s i j x) (x : X) :
    density (u.value s) x = quantumEnergyDensity 3 u s x := by
  let m := ‖u.value s x‖^2
  have he (i j : I) : (if i ≠ j then m / ‖x i-x j‖ else 0) = m / ‖x i-x j‖ := by
    by_cases hij : i = j <;> simp [hij]
  have hp : potential Finset.univ x 3 * m =
      -(3 * ∑ i, m/‖x i‖) + 1/2 * (∑ i, ∑ j, if i ≠ j then m / ‖x i-x j‖ else 0) := by
    simp_rw [he]
    unfold potential rep
    rw [add_mul, mul_assoc (1/2 : ℝ)]
    simp only [Finset.sum_mul, neg_mul, div_mul_eq_mul_div, one_mul,
      mul_div_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [density,gradSq,hd,quantumEnergyDensity]
  rw [hp]
  dsimp [m]
  ring

private lemma ae_inj : ∀ᵐ x : X, Function.Injective x := by
  have h (i j : I) : ∀ᵐ x : X, i ≠ j → x i ≠ x j := by
    by_cases hij : i = j
    · simp [hij]
    exact (configuration_pair_ne i j hij).mono fun _ hx _ => hx
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
  exact fun i j he => by_contra fun hne => hx i j hne he

private lemma smooth_lower {E : ℝ} {u : FormVector 5} (hu : SobolevFermion u)
    (hd : ∀ s i j x, fderiv ℝ (u.value s) x (direction i j) = u.gradient s i j x)
    (hl : ∀ s, Lower (u.value s) E) :
    E * formMass u ≤ formEnergy 3 u := by
  rw [formEnergy_eq_density hu,formMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  obtain ⟨g,hg,h⟩ := hl s
  have hm := (hu.1 s).norm.integrable_sq.const_mul E
  have ha : ∀ᵐ x : X, E*‖u.value s x‖^2 + g x ≤ quantumEnergyDensity 3 u s x := by
    filter_upwards [ae_inj] with x hx
    rw [← density_eq u s (hd s)]
    exact h x hx
  have ht := integral_mono_ae (hm.add hg.1) (hu.quantumEnergyDensity_integrable 3 s) ha
  simp only [Pi.add_apply] at ht
  rw [integral_add hm hg.1,integral_const_mul] at ht
  exact (le_add_of_nonneg_right hg.2).trans ht

def LocalBound (r : X → ℝ) (b E : ℝ) :=
  ∀ {f : State}, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ x, r x ≤ b - eps/4 → f x = 0) → Lower f E

private lemma compact_lower {E b : ℝ} {r : X → ℝ} (hr : LipschitzWith 1 r)
    (hl : LocalBound r b E) {u : FormVector 5} (hu : SobolevFermion u)
    {L : ℝ} (hc : SupportedInBox u L)
    (hs : ∀ s, ∀ᵐ x, r x ≤ b → u.value s x = 0) :
    E * formMass u ≤ formEnergy 3 u := by
  have hv (m : ℕ) := mollifyFermion_sobolev m hu hc
  have ht := mollifyFermion_strongH1 hu
  refine le_of_tendsto_of_tendsto ((ht.mass hv hu).const_mul _) (ht.energy hv hu 3) ?_
  filter_upwards [eventually_ge_atTop (800000000 : ℕ)] with m hm
  have he : mollifierRadius m < eps/4 := by
    have hh : (800000000 : ℝ) ≤ m := by exact_mod_cast hm
    unfold mollifierRadius eps
    rw [div_lt_iff₀ (by positivity)]
    linarith
  apply smooth_lower (hv m) (mollifyFermion_derivative m hu)
  intro s
  apply hl (mollifyFermion_smooth m hu s) (mollifyFermion_compact m hc s)
  intro x hx
  apply mollify_zero_of_ae
  filter_upwards [hs s] with y hy hxy
  apply hy
  have hd := hr.dist_le_mul y x
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_comm,dist_eq_norm] at hd
  linarith [le_abs_self (r y-r x)]

private lemma graph_lower {E b : ℝ} {r : X → ℝ} (hr : LipschitzWith 1 r)
    (hl : LocalBound r b E) (G : fermionGraph 5)
    (hs : ∀ s, ∀ᵐ x, r x ≤ b → graphComponent s none G x = 0) :
    E * ‖fermionGraphValue 5 G‖^2 ≤ formEnergy 3 (graphFormVector G) := by
  have he : ‖fermionGraphValue 5 G‖ ^ 2 = formMass (graphFormVector G) := by
    rw [graphValue_norm_sq, formMass]
    exact Finset.sum_congr rfl (fun s _ => lp_norm_sq (graphComponent s none G))
  rw [he]
  have hu := graphFormVector_sobolev G
  refine le_of_tendsto_of_tendsto ((truncateForm_mass_tendsto hu).const_mul _)
    (truncateForm_energy_tendsto hu 3) (Eventually.of_forall fun k => ?_)
  have hc : SupportedInBox (truncateForm k (graphFormVector G)) (2 * truncationRadius k) := by
    intro s
    filter_upwards with x hx
    obtain ⟨i,hi⟩ := hx
    exact truncateForm_support k _ s x i hi.le
  apply compact_lower hr hl (hu.truncate k) hc
  intro s
  filter_upwards [hs s] with x hx h
  change ((truncationMultiplier 5 k).value x : ℂ) * graphComponent s none G x = 0
  rw [hx h, mul_zero]

end Li5Exterior

/-- The smallest radius exceeds 23/20. -/
theorem real_li5_exterior_gap_one : ExteriorLower 3 (23/20) (-(197339/50000)) 5 := by
  intro G hs
  apply graph_lower (r := minRadius) (b := 23/20) minRadius_lipschitz _ G
  · intro s
    filter_upwards [hs s] with x hx h
    obtain ⟨i,hi⟩ := minRadius_attained x
    exact hx ⟨i,hi ▸ h⟩
  intro f hf hc h
  apply all_outer one one_cost hf hc
  intro x hx i
  have ht := lt_of_not_ge (fun he => hx (h x he))
  exact lt_of_lt_of_le ((show one.R + eps/2 < 23/20 - eps/4 by norm_num [one,eps]).trans ht)
    (minRadius_le x i)

/-- The second smallest radius exceeds 2. -/
theorem real_li5_exterior_gap_two : ExteriorLowerSecond 3 2 (-(1372995/200000)) :=
  graph_lower secondMinRadius_lipschitz (fun hf hc hs => second_lower hf hc hs)

open LithiumDianion

private lemma moment_scale (b d lam r : ℝ) :
    li5Moment b d lam r =
      lam * ((max 0 (r-b))^2 - 1/(2*d) * (if b ≤ r then 1 else 0)) := by
  unfold li5Moment
  by_cases h : r < b
  · simp [h,not_le.mpr h,max_eq_left (sub_nonpos.mpr h.le)]
  rw [ite_eq_right h,ite_eq_left (not_lt.mp h),max_eq_right (sub_nonneg.mpr (not_lt.mp h))]
  ring

private lemma weighted_scale (F : fermionGraph 5) (lam : ℝ) (w : X → ℝ) :
    weightedMass F (fun x => lam * w x) = lam * weightedMass F w := by
  unfold weightedMass
  simp only [mul_assoc,integral_const_mul,Finset.mul_sum]

variable {e : ℝ} {F : fermionGraph 5}

theorem li5_cut_moment_first (hF : WeakEigen 3 e F) (he : e ≤ -(374851/50000)) (k : ℕ) :
    weightedMass (cutState F k)
      (fun x => li5Moment (23/20) (22189/6250) (2407/10000) (minRadius x)) ≤
      (2407/10000)/(2*(22189/6250)) * tailMass F k := by
  have ht := cut_exterior_moment hF he (d := 22189/6250) (by norm_num)
    real_li5_exterior_gap_one (by norm_num) (by norm_num) k
  simp_rw [moment_scale]
  rw [weighted_scale]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2407/10000)).trans_eq (by ring)

theorem li5_cut_moment_second (hF : WeakEigen 3 e F) (he : e ≤ -(374851/50000)) (k : ℕ) :
    weightedMass (cutState F k)
      (fun x => li5Moment 2 (126409/200000) (5161/10000) (secondMinRadius x)) ≤
      (5161/10000)/(2*(126409/200000)) * tailMass F k := by
  have ht := cut_exterior_moment_second hF he (d := 126409/200000) (by norm_num)
    real_li5_exterior_gap_two (by norm_num) (by norm_num) k
  simp_rw [moment_scale]
  rw [weighted_scale]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 5161/10000)).trans_eq (by ring)

end AtomicIonization.Unconditional
