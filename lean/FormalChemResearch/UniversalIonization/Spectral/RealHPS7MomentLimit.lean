module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7VirialLambda
public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7BallComparison
public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7Calibrated

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.HPS7Virial

open OAI.CoulombAtom RealHamiltonian MeasureTheory Filter HPS7Calibration
open scoped Topology
noncomputable section
variable {N Z : ℕ}

attribute [local irreducible] graphComponent graphFormVector fermionGraph
  fermionGraphValue energy formEnergy E
set_option maxHeartbeats 1200000

def nuclearWeight (x : Configuration N) : ℝ := ∑ i, 1 / ‖x i‖

private theorem nuclear_tangent {d : ℝ} (hd : 0 < d) :
    ∀ᵐ x : Configuration N,
      N * (3 / (2 * d)) - (1 / (2 * d ^ 3)) * hpsMoment 2 x ≤ nuclearWeight x := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin N => configuration_nuclear_ne i)] with x hx
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    inv_ge_cubic_tangent (norm_pos_iff.mpr (hx i)) hd
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div] at h
  simpa only [nuclearWeight, hpsMoment, Real.rpow_two, div_mul_eq_mul_div, one_mul] using h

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

/-- Integrate the affine tangent before imposing the second-moment constraint. -/
theorem repulsion_lower (useBall : Bool) (hN : 0 < N)
    (F : fermionGraph N) (k : ℕ) {L : ℝ} (hL : 0 < L)
    (hs : hpsMomentAt 2 (cutState F k) ≤ N * ‖fermionGraphValue N (cutState F k)‖ ^ 2 * L ^ 2) :
    q useBall N (root N) * (N * ‖fermionGraphValue N (cutState F k)‖ ^ 2 / L) ≤
      formRepulsion (graphFormVector (cutState F k)) := by
  obtain ⟨a,b,hb,he,hp⟩ := repulsion_tangent useBall hN (root_pos hN) (root_cube N) hL
  have ha := mass_sub_second F k a b
  have hw := pair_weight (cutState F k)
  rw [← hw.2]
  refine le_trans ?_ (weight_mono ha.1 hw.1 hp)
  rw [ha.2]
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hb) _)
  exact le_of_eq (by linear_combination -‖fermionGraphValue N (cutState F k)‖ ^ 2 * he)

def scale (N : ℕ) (l D : ℝ) := root N ^ 2 * D / (fill*l^2)

private theorem mass_gap {l D L : ℝ} (hN : 0 < N) (hl : 0 < l)
    (hL : 0 < L) (hs : L < scale N l D) :
    fill*l^2*root N < (D*N/L)*1 := by
  have hf : 0 < fill := by norm_num [fill]
  have ht := (lt_div_iff₀ (by positivity : 0 < fill*l^2)).mp hs
  rw [mul_one,lt_div_iff₀ hL,← root_cube N]
  linarith only [mul_lt_mul_of_pos_right ht (root_pos hN)]

/-- Any fixed radius below the limiting rms scale eventually works.
The mass of the cutoff converges to one along the entire sequence. -/
theorem moment_eventually (useBall : Bool) (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    {l Q L : ℝ} (hl : (Z : ℝ) ≤ 2*l) (hQ : Q ≤ q useBall N (root N))
    (hL : 0 < L) (hs : L < scale N l (2*l-Z+Q))
    {F : fermionGraph N} (hn : ‖fermionGraphValue N F‖ ^ 2 = 1)
    (hm : formMass (graphFormVector F) = 1)
    (he : formEnergy Z (graphFormVector F) = energy Z N) :
    ∀ᶠ k in atTop, (N : ℝ) * ‖fermionGraphValue N (cutState F k)‖ ^ 2 * L ^ 2 <
      hpsMomentAt 2 (cutState F k) := by
  have hz : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hg := mass_gap hN (by linarith : 0 < l) hL hs
  have ht := (cutState_mass_tendsto F hn).const_mul ((2*l-Z+Q)*N/L)
  filter_upwards [ht.eventually (eventually_gt_nhds hg)] with k hk
  by_contra! hsmall
  have hu := mul_le_mul_of_nonneg_left (nuclear_lower F k hL hsmall) (sub_nonneg.mpr hl)
  have hv := (mul_le_mul_of_nonneg_right hQ
    (show 0 ≤ N * ‖fermionGraphValue N (cutState F k)‖ ^ 2 / L by positivity)).trans
      (repulsion_lower useBall hN F k hL hsmall)
  apply hk.not_ge
  refine le_trans (le_of_eq ?_) ((add_le_add hu hv).trans (cut_virial_lambda hz hN hl hm he k))
  ring

def rhs (Z l r x D : ℝ) :=
  (1+a*r^2)*(Z+cost*l^2/D/x^2)+(1+b*r^2)/r

def BallInput (Z N : ℕ) (l Q : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1/3 → k*N ≤ rhs Z l r (root N) (2*l-Z+Q)

/-- First take the relative cutoff error to zero at fixed positive L. -/
private theorem at_radius (hN : 1 ≤ N)
    {F : fermionGraph N} (hn : ‖fermionGraphValue N F‖ ^ 2 = 1)
    (hw : WeakEigen Z (E Z N) F) (ht : E Z N ≤ E Z (N-1))
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hr' : r ≤ 1/3)
    (hs : ∀ᶠ j in atTop, N * ‖fermionGraphValue N (cutState F j)‖ ^ 2 * L ^ 2 <
      hpsMomentAt 2 (cutState F j)) :
    k*N ≤ (1+a*r^2)*((Z : ℝ)+7521/3200/L)+(1+b*r^2)/r := by
  let f (δ : ℝ) := (1+a*r^2)*((Z : ℝ)+7521/3200/L+δ)+(1+b*r^2)/r
  have hf : Continuous f := by unfold f; fun_prop
  have hi : k*N ≤ f 0 := by
    apply ge_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨j,hm,hd,hc⟩ := hps_cutoff_with hN F hn hs (show 0 < δ from hδ)
    have hu := (mul_le_mul_of_nonneg_right beta3D_s445_v2_ge_toReal (Nat.cast_nonneg N)).trans
      (real_hps_meanfield hN F j hd r hr hr')
    exact hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (cut_ratio hw ht j hL hm hd hc) (by positivity)) _)
  simpa only [f,add_zero] using hi

/-- No moment or cutoff hypothesis remains. Q can be any lower bound on
the repulsion coefficient, provided the total denominator is positive. -/
theorem physical_input (useBall : Bool) (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    (he : HasEigenLeThreshold Z N) {l Q : ℝ} (hl : (Z : ℝ) ≤ 2*l)
    (hQ : Q ≤ q useBall N (root N)) (hD : 0 < 2*l-Z+Q) : BallInput Z N l Q := by
  obtain ⟨F,hn,hw,ht,_,hv,hm,_⟩ := normalized_threshold_ground_state hZ hN he
  have hz : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hl' : 0 < l := by linarith
  have hx := root_pos hN
  have hf : 0 < fill := by norm_num [fill]
  let S := scale N l (2*l-Z+Q)
  have hS : 0 < S := by unfold S scale; positivity
  intro r hr hr'
  let f (L : ℝ) := (1+a*r^2)*((Z : ℝ)+7521/3200/L)+(1+b*r^2)/r
  have hc : ContinuousAt f S := by unfold f; fun_prop (disch := positivity)
  have hi : k*N ≤ f S := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Iio S))
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hS).filter_mono nhdsWithin_le_nhds] with L hLS hL
    exact at_radius hN hn hw ht hL hr hr' (moment_eventually useBall hZ hN hl hQ hL hLS hn hm hv)
  have heq : 7521/3200/S = cost*l^2/(2*l-Z+Q)/root N^2 := by
    unfold S scale cost
    field_simp
  simpa only [f,heq,rhs] using hi

end
end AtomicIonization.Unconditional.HPS7Virial
