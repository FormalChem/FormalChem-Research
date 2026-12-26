module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPSGroundVirial
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSCutoff

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped Topology InnerProductSpace

noncomputable section
variable {N : ℕ}

attribute [local irreducible] graphComponent graphFormVector fermionGraph
  fermionGraphValue energy formEnergy E
set_option maxHeartbeats 650000

def hpsScale (Z : ℝ) (N : ℕ) : ℝ := 150 / 229 * (N : ℝ) ^ ((2 : ℝ) / 3) / Z

theorem inv_ge_cubic_tangent {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    3 / (2 * d) - t ^ 2 / (2 * d ^ 3) ≤ 1 / t := by
  field_simp
  linarith only [mul_nonneg (sq_nonneg (t - d)) (show 0 ≤ t + 2 * d by positivity)]

/-- Including the diagonal in the ordered sum adds only zeroes. -/
theorem hps_pair_distance_sq (x : Configuration N) :
    (∑ i, ∑ j, if i < j then ‖x i - x j‖ ^ 2 else 0) =
      (N : ℝ) * hpsMoment 2 x - ‖∑ i, x i‖ ^ 2 := by
  have hd (i j : Fin N) :
      (if i ≠ j then ‖x i - x j‖ ^ 2 else 0) = ‖x i - x j‖ ^ 2 := by
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_left h]
  rw [sum_pairs_half (fun i j => ‖x i - x j‖ ^ 2) (fun i j => by rw [norm_sub_rev])]
  simp only [hd]
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq, hpsMoment, Real.rpow_two]
  ring

theorem hps_pair_distance_sq_le (x : Configuration N) :
    (∑ i, ∑ j, if i < j then ‖x i - x j‖ ^ 2 else 0) ≤ (N : ℝ) * hpsMoment 2 x :=
  (hps_pair_distance_sq x).trans_le (sub_le_self _ (sq_nonneg _))

private theorem pair_constant (a : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then a else 0) = N * ((N : ℝ) - 1) / 2 * a := by
  have h (i j : Fin N) : (if i ≠ j then a else 0) = a - (if i = j then a else 0) := by
    by_cases hij : i = j <;> simp [hij]
  rw [sum_pairs_half (fun _ _ => a) (fun _ _ => rfl)]
  simp only [h, Finset.sum_sub_distrib]
  simp
  ring

def nuclearWeight (x : Configuration N) : ℝ := ∑ i, 1 / ‖x i‖

def pairWeight (x : Configuration N) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / ‖x i - x j‖ else 0

private theorem nuclear_tangent {d : ℝ} (hd : 0 < d) :
    ∀ᵐ x : Configuration N,
      N * (3 / (2 * d)) - (1 / (2 * d ^ 3)) * hpsMoment 2 x ≤ nuclearWeight x := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin N => configuration_nuclear_ne i)] with x hx
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    inv_ge_cubic_tangent (norm_pos_iff.mpr (hx i)) hd
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div] at h
  simpa only [nuclearWeight, hpsMoment, Real.rpow_two, div_mul_eq_mul_div, one_mul] using h

private theorem pair_tangent {d : ℝ} (hd : 0 < d) :
    ∀ᵐ x : Configuration N,
      (N : ℝ) * ((N : ℝ) - 1) / 2 * (3 / (2 * d)) -
        (N / (2 * d ^ 3)) * hpsMoment 2 x ≤ pairWeight x := by
  have hne : ∀ᵐ x : Configuration N, ∀ i j, i ≠ j → x i ≠ x j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (configuration_pair_ne i j)
  filter_upwards [hne] with x hx
  calc
    _ ≤ (∑ i : Fin N, ∑ j : Fin N, if i < j then 3 / (2 * d) else 0) -
        (∑ i, ∑ j, if i < j then ‖x i - x j‖ ^ 2 else 0) / (2 * d ^ 3) := by
      rw [pair_constant]
      exact sub_le_sub_left ((div_le_div_of_nonneg_right (hps_pair_distance_sq_le x)
        (by positivity : (0 : ℝ) ≤ 2 * d ^ 3)).trans_eq (by ring)) _
    _ ≤ pairWeight x := by
      simp only [pairWeight, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i < j
      · simp only [ite_eq_left hij]
        exact inv_ge_cubic_tangent (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i j hij.ne))) hd
      · simp [hij]

def WeightIntegrable (F : fermionGraph N) (w : Configuration N → ℝ) : Prop :=
  ∀ σ, Integrable (fun x => w x * ‖graphComponent σ none F x‖ ^ 2)

private theorem nuclear_weight (F : fermionGraph N) :
    WeightIntegrable F nuclearWeight ∧
      weightedMass F nuclearWeight = formNuclear (graphFormVector F) := by
  simp only [WeightIntegrable, weightedMass, nuclearWeight, formNuclear, graphFormVector_value_eq,
    Finset.sum_mul, div_mul_eq_mul_div, one_mul]
  constructor
  · exact fun σ => integrable_finsetSum _ fun i _ => graph_nuclear_integrable F σ i
  · exact Finset.sum_congr rfl fun σ _ =>
      integral_finsetSum _ fun i _ => graph_nuclear_integrable F σ i

private theorem pair_weight (F : fermionGraph N) :
    WeightIntegrable F pairWeight ∧
      weightedMass F pairWeight = formRepulsion (graphFormVector F) := by
  have hi (σ : Spins N) (i j : Fin N) :
      Integrable (fun x => if i < j then ‖graphComponent σ none F x‖ ^ 2 / ‖x i - x j‖ else 0) := by
    by_cases h : i < j
    · simpa only [ite_eq_left h] using graph_pair_integrable F σ i j h.ne
    · simp only [ite_eq_right h]
      exact integrable_zero _ _ _
  have hj (σ : Spins N) (i : Fin N) := integrable_finsetSum Finset.univ fun j _ => hi σ i j
  simp only [WeightIntegrable, weightedMass, pairWeight, formRepulsion, graphFormVector_value_eq,
    Finset.sum_mul, ite_mul, div_mul_eq_mul_div, one_mul, zero_mul]
  constructor
  · exact fun σ => integrable_finsetSum _ fun i _ => hj σ i
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finsetSum _ fun i _ => hj σ i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi σ i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h]

private theorem cut_weight_le (F : fermionGraph N) (k : ℕ) {w : Configuration N → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hi : ∀ G, WeightIntegrable G w) :
    weightedMass (cutState F k) w ≤ weightedMass F w := by
  refine Finset.sum_le_sum fun σ _ => integral_mono_ae (hi _ σ) (hi _ σ) ?_
  filter_upwards [cutState_value_sq F k σ] with x hx
  rw [hx]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (cut_sq_le_one k x)) (hw x)

theorem hps_cut_nuclear_le (F : fermionGraph N) (k : ℕ) :
    formNuclear (graphFormVector (cutState F k)) ≤ formNuclear (graphFormVector F) := by
  rw [← (nuclear_weight _).2, ← (nuclear_weight F).2]
  exact cut_weight_le F k (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
    (fun G => (nuclear_weight G).1)

theorem hps_cut_repulsion_le (F : fermionGraph N) (k : ℕ) :
    formRepulsion (graphFormVector (cutState F k)) ≤ formRepulsion (graphFormVector F) := by
  rw [← (pair_weight _).2, ← (pair_weight F).2]
  exact cut_weight_le F k (fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split <;> positivity) (fun G => (pair_weight G).1)

private theorem weight_mono {F : fermionGraph N} {f g : Configuration N → ℝ}
    (hf : WeightIntegrable F f) (hg : WeightIntegrable F g) (h : ∀ᵐ x, f x ≤ g x) :
    weightedMass F f ≤ weightedMass F g :=
  Finset.sum_le_sum fun σ _ => integral_mono_ae (hf σ) (hg σ)
    (h.mono fun _ hx => mul_le_mul_of_nonneg_right hx (sq_nonneg _))

private theorem weight_diff {F : fermionGraph N} {f g : Configuration N → ℝ}
    (hf : WeightIntegrable F f) (hg : WeightIntegrable F g) (a b : ℝ) :
    WeightIntegrable F (fun x => a * f x - b * g x) ∧
    weightedMass F (fun x => a * f x - b * g x) =
      a * weightedMass F f - b * weightedMass F g := by
  simp only [WeightIntegrable, weightedMass, sub_mul, mul_assoc, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  constructor
  · exact fun σ => ((hf σ).const_mul a).sub ((hg σ).const_mul b)
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_sub ((hf σ).const_mul a) ((hg σ).const_mul b),
      integral_const_mul, integral_const_mul]

private theorem mass_sub_second (F : fermionGraph N) (k : ℕ) (a b : ℝ) :
    WeightIntegrable (cutState F k) (fun x => a - b * hpsMoment 2 x) ∧
    weightedMass (cutState F k) (fun x => a - b * hpsMoment 2 x) =
      a * ‖fermionGraphValue N (cutState F k)‖ ^ 2 - b * hpsMomentAt 2 (cutState F k) := by
  have h1 : WeightIntegrable (cutState F k) (fun _ => 1) := by
    intro σ
    simp only [one_mul]
    exact graph_sq_integrable _ _
  have h2 : WeightIntegrable (cutState F k) (hpsMoment 2) :=
    hpsMoment_integrable (by norm_num) F k
  have hm : weightedMass (cutState F k) (fun _ => 1) =
      ‖fermionGraphValue N (cutState F k)‖ ^ 2 := by
    simp only [weightedMass, one_mul, graph_mass_integral]
  simpa only [mul_one, hm, hpsMomentAt] using weight_diff h1 h2 a b

private theorem nuclear_lower (F : fermionGraph N) (k : ℕ) {L : ℝ} (hL : 0 < L)
    (hs : hpsMomentAt 2 (cutState F k) ≤ N * ‖fermionGraphValue N (cutState F k)‖ ^ 2 * L ^ 2) :
    N * ‖fermionGraphValue N (cutState F k)‖ ^ 2 / L ≤
      formNuclear (graphFormVector (cutState F k)) := by
  have ha := mass_sub_second F k (N * (3 / (2 * L))) (1 / (2 * L ^ 3))
  have hb := nuclear_weight (cutState F k)
  rw [← hb.2]
  refine le_trans ?_ (weight_mono ha.1 hb.1 (nuclear_tangent hL))
  rw [ha.2]
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left hs
    (by positivity : (0 : ℝ) ≤ 1 / (2 * L ^ 3))) _)
  apply le_of_eq
  field_simp
  ring

private theorem repulsion_arithmetic {n Z m L : ℝ} (h9 : 9 ≤ n) (hz : Z ≤ n - 1)
    (hm : 0 ≤ m) (hL : 0 < L) :
    Z * n * m / (3 * L) ≤ n * (n - 1) / 2 * (3 / (2 * (3 * L / 2))) * m -
      n / (2 * (3 * L / 2) ^ 3) * (n * m * L ^ 2) := by
  have hn : 0 ≤ n := by linarith only [h9]
  calc
    _ = Z / 3 * (n * m / L) := by ring
    _ ≤ ((n - 1) / 2 - 4 * n / 27) * (n * m / L) :=
      mul_le_mul_of_nonneg_right (by linarith only [h9, hz]) (by positivity)
    _ = _ := by field_simp; ring

private theorem repulsion_lower {Z : ℝ} (h9 : (9 : ℝ) ≤ N) (hz : Z ≤ (N : ℝ) - 1)
    (F : fermionGraph N) (k : ℕ) {L : ℝ} (hL : 0 < L)
    (hs : hpsMomentAt 2 (cutState F k) ≤ N * ‖fermionGraphValue N (cutState F k)‖ ^ 2 * L ^ 2) :
    Z * N * ‖fermionGraphValue N (cutState F k)‖ ^ 2 / (3 * L) ≤
      formRepulsion (graphFormVector (cutState F k)) := by
  let d := 3 * L / 2
  have hd : 0 < d := by unfold d; positivity
  have ha := mass_sub_second F k (N * ((N : ℝ) - 1) / 2 * (3 / (2 * d))) (N / (2 * d ^ 3))
  have hb := pair_weight (cutState F k)
  rw [← hb.2]
  refine le_trans ?_ (weight_mono ha.1 hb.1 (pair_tangent hd))
  rw [ha.2]
  exact (repulsion_arithmetic h9 hz (sq_nonneg _) hL).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hs (by positivity)) _)

private theorem hpsScale_pos {Z : ℝ} (hZ : 0 < Z) (hN : 0 < N) :
    0 < hpsScale Z N := by
  unfold hpsScale
  positivity

private theorem scale_cancel {Z : ℝ} (hZ : 0 < Z) (hN : 0 < N) (m : ℝ) :
    Z / 3 * (N * m / hpsScale Z N) + Z * N * m / (3 * hpsScale Z N) =
      229 / 225 * m * (Z ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (N : ℝ) / (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [div_eq_iff (by positivity), ← Real.rpow_add hn, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num,
      Real.rpow_one]
  rw [← hp, hpsScale]
  field_simp
  ring

/-- If the second moment were too small, the two Coulomb lower bounds
would force a fixed mass deficit, even as the cutoffs approach one. -/
theorem hps_second_moment_eventually {Z : ℕ} (hZ : 1 ≤ Z) (hN : 9 ≤ N) (hZN : Z < N)
    {F : fermionGraph N} (hn : ‖fermionGraphValue N F‖ ^ 2 = 1)
    (he : formEnergy Z (graphFormVector F) = energy Z N) :
    ∀ᶠ k in atTop, (N : ℝ) * ‖fermionGraphValue N (cutState F k)‖ ^ 2 * hpsScale Z N ^ 2 <
      hpsMomentAt 2 (cutState F k) := by
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hN' : 0 < N := by omega
  have h9 : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hz : (Z : ℝ) ≤ (N : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show Z + 1 ≤ N by omega)
  have hL := hpsScale_pos hZ' hN'
  have hm : formMass (graphFormVector F) = 1 := by
    simp only [formMass, graphFormVector_value_eq, graph_mass_integral, hn]
  have hf := ground_state_virial_filling hZ' hN' hm he
  have ht := (cutState_mass_tendsto F hn).const_mul (229 / 225 : ℝ)
  filter_upwards [ht.eventually (eventually_gt_nhds
    (show (11449 / 11250 : ℝ) < 229 / 225 * 1 by norm_num))] with k hk
  by_contra! hs
  have hu := (nuclear_lower F k hL hs).trans (hps_cut_nuclear_le F k)
  have hv := (repulsion_lower h9 hz F k hL hs).trans (hps_cut_repulsion_le F k)
  have hb := (add_le_add (mul_le_mul_of_nonneg_left hu
    (by positivity : (0 : ℝ) ≤ (Z : ℝ) / 3)) hv).trans hf
  rw [scale_cancel hZ' hN'] at hb
  have hp : 0 < (Z : ℝ) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  exact (mul_lt_mul_of_pos_right hk hp).not_ge (by linarith only [hb])

theorem hps_rpow_ratio_pointwise {t : ℝ} (ht : 0 ≤ t) :
    t ^ (49 / 20 : ℝ) - t ^ (69 / 20 : ℝ) ≤ (1 - t ^ 2) / 2 := by
  rw [show (69 / 20 : ℝ) = 49 / 20 + 1 by norm_num, Real.rpow_add_one' ht (by norm_num)]
  rcases le_total t 1 with h | h
  · have ha := Real.rpow_le_self_of_le_one ht h (show (1 : ℝ) ≤ 49 / 20 by norm_num)
    linarith only [mul_le_mul_of_nonneg_right (show t ^ (49 / 20 : ℝ) ≤ (1 + t) / 2 by
      linarith only [ha, h]) (sub_nonneg.mpr h)]
  · have ha := Real.self_le_rpow_of_one_le h (show (1 : ℝ) ≤ 49 / 20 by norm_num)
    linarith only [mul_le_mul_of_nonneg_right (show (1 + t) / 2 ≤ t ^ (49 / 20 : ℝ) by
      linarith only [ha, h]) (sub_nonneg.mpr h)]

private theorem ratio_sum {L : ℝ} (hL : 0 < L) (x : Configuration N) :
    (1 / L ^ (49 / 20 : ℝ)) * hpsMoment (49 / 20) x -
      (1 / L ^ (69 / 20 : ℝ)) * hpsMoment (69 / 20) x ≤
      (N : ℝ) / 2 - (1 / (2 * L ^ 2)) * hpsMoment 2 x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i =>
    fun _ => hps_rpow_ratio_pointwise (div_nonneg (norm_nonneg (x i)) hL.le)
  simp only [Real.div_rpow (norm_nonneg _) hL.le, div_pow, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [sub_div, div_div, mul_comm (L ^ 2) 2] at h
  simpa only [hpsMoment, Real.rpow_two, div_mul_eq_mul_div, one_mul] using h

theorem hps_moment_ratio_le (F : fermionGraph N) (k : ℕ) {L : ℝ} (hL : 0 < L)
    (hs : N * ‖fermionGraphValue N (cutState F k)‖ ^ 2 * L ^ 2 < hpsMomentAt 2 (cutState F k))
    (hd : 0 < hpsDenominator F k) :
    hpsMomentAt (49 / 20) (cutState F k) / hpsDenominator F k ≤ 1 / L := by
  have hf : WeightIntegrable (cutState F k) (hpsMoment (49 / 20)) :=
    hpsMoment_integrable (by norm_num) F k
  have hg : WeightIntegrable (cutState F k) (hpsMoment (69 / 20)) :=
    hpsMoment_integrable (by norm_num) F k
  have ha := weight_diff hf hg (1 / L ^ (49 / 20 : ℝ)) (1 / L ^ (69 / 20 : ℝ))
  have hb := mass_sub_second F k (N / 2) (1 / (2 * L ^ 2))
  have hc := weight_mono ha.1 hb.1 (Eventually.of_forall (ratio_sum hL))
  rw [ha.2, hb.2] at hc
  have hneg : (N : ℝ) / 2 * ‖fermionGraphValue N (cutState F k)‖ ^ 2 -
      1 / (2 * L ^ 2) * hpsMomentAt 2 (cutState F k) ≤ 0 := by
    field_simp
    linarith only [hs]
  have h := sub_nonpos.mp (hc.trans hneg)
  rw [show (69 / 20 : ℝ) = 49 / 20 + 1 by norm_num, Real.rpow_add_one hL.ne'] at h
  rw [div_le_iff₀ hd]
  unfold hpsDenominator hpsMomentAt
  rw [show (69 / 20 : ℝ) = 49 / 20 + 1 by norm_num]
  field_simp at h ⊢
  exact h

private theorem hpsScale_reciprocal (Z : ℝ) (N : ℕ) :
    1 / hpsScale Z N = 229 / 150 * Z * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
  rw [hpsScale, neg_div, Real.rpow_neg (Nat.cast_nonneg N)]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private theorem kinetic_arithmetic {A B D Z R ε : ℝ} (hd : 0 < D)
    (hp : A ≤ Z * D + 7521 / 3200 * B + ε)
    (hr : B / D ≤ 229 / 150 * Z * R)
    (hc : |ε| / D < 7521 / 4000000 * Z * R) :
    A / D < Z + 448753 / 125000 * Z * R := by
  have h := div_le_div_of_nonneg_right hp hd.le
  rw [add_div, add_div, mul_div_cancel_right₀ _ hd.ne', mul_div_assoc] at h
  have he := (div_le_div_of_nonneg_right (le_abs_self ε) hd.le).trans_lt hc
  linarith only [h, hr, he]

/-- The same cutoff supplies a positive denominator, the second moment
estimate and a small relative boundary error. -/
theorem real_hps_kinetic_witness (Z N : ℕ) (hZ : 1 ≤ Z) (hN : 9 ≤ N) (hZN : Z < N)
    (h : HasEigenLeThreshold Z N) :
    ∃ (F : fermionGraph N) (k : ℕ), 0 < hpsDenominator F k ∧
      hpsRatio (cutState F k) <
        (Z : ℝ) + (448753 / 125000 : ℝ) * (Z : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hN' : 0 < N := by omega
  obtain ⟨F, hn, hw, ht, _, he, _, _⟩ := normalized_threshold_ground_state hZ hN' h
  have hs := hps_second_moment_eventually hZ hN hZN hn he
  obtain ⟨k, _, hm, hd, hc⟩ := hps_kinetic_cutoff hN' hZ' F hn (hpsScale Z N) 0 hs
  have hr := hps_moment_ratio_le F k (hpsScale_pos hZ' hN') hm hd
  rw [hpsScale_reciprocal] at hr
  exact ⟨F, k, hd, kinetic_arithmetic hd (hps_power_removal hw ht k) hr hc⟩

end
end AtomicIonization.Unconditional
