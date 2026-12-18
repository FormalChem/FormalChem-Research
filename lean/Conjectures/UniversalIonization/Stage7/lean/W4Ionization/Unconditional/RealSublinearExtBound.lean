import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearExtTest
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearScreenField

namespace W4Ionization.Unconditional.Screening
open OAI.CoulombAtom MeasureTheory Filter Universal RealHamiltonian
open scoped Topology Real
noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

variable {N Z : ℕ} {t u : ℝ} {F : fermionGraph N}

section Removal

open private capPairs root_cap root_bound cap_int cap_integral cap_nuclear
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearExtTest

private theorem bounded_removal (h : State Z N t F) (hu : 0 < u) {L : ℝ} (hl : 0 ≤ L) :
    2 * (∫ x, capPairs u L x ∂configLaw F) ≤
      2 * Z * (∫ x, exteriorCount u x ∂configLaw F) + 7 * N / u := by
  cases N with
  | zero => exact False.elim (Nat.not_lt_zero Z h.excess)
  | succ m =>
    have he : E Z (m + 1) ≤ energy Z m := h.threshold.trans_eq (E_eq_variational Z m)
    have hp := lipschitz_removal (Nat.cast_nonneg Z) h.eigen he h.mass
      (exteriorRoot_lip hu L) (root_bound u hl)
    simp only [NNReal.coe_mk] at hp
    have hn := mul_le_mul_of_nonneg_left (cap_nuclear F hu hl) (Nat.cast_nonneg Z)
    have hc : (5 / (2 * √u)) ^ 2 ≤ 7 / u := by
      rw [div_pow, mul_pow, Real.sq_sqrt hu.le]
      field_simp
      norm_num
    rw [cap_integral F hu hl,
      show 7 * ((m + 1 : ℕ) : ℝ) / u = ((m + 1 : ℕ) : ℝ) * (7 / u) by ring]
    linarith only [hp, hn, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (m + 1))]

private theorem cap_mono (u : ℝ) (x : Configuration N) :
    Monotone fun n : ℕ => capPairs u n x := by
  intro n m hnm
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [root_cap u (Nat.cast_nonneg n), root_cap u (Nat.cast_nonneg m)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (Nat.cast_le.mpr hnm)) (sq_nonneg _)) (by unfold pairKernel; positivity)

private theorem cap_eventually (u : ℝ) (x : Configuration N) :
    ∀ᶠ n : ℕ in atTop, capPairs u n x = exteriorPairs u x := by
  have hl : ∀ᶠ n : ℕ in atTop, ∀ i, ‖x i‖ ≤ (n : ℝ) :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hl] with n hn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [root_cap u (Nat.cast_nonneg n), min_eq_left (hn i)]

/-- Pass to the limit against an integrable lower bound. This avoids assuming a
    first moment of the electron radii at threshold. -/
private theorem removal_limit (h : State Z N t F) (hu : 0 < u)
    {g : Configuration N → ℝ} (hg : Integrable g (configLaw F))
    (hle : ∀ᵐ x ∂configLaw F, g x ≤ 2 * exteriorPairs u x) :
    (∫ x, g x ∂configLaw F) ≤
      2 * Z * (∫ x, exteriorCount u x ∂configLaw F) + 7 * N / u := by
  let f := fun (n : ℕ) (x : Configuration N) => min (g x) (2 * capPairs u n x)
  have hi (n : ℕ) : Integrable (fun x => 2 * capPairs u n x) (configLaw F) :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      cap_int F hu (Nat.cast_nonneg n) i j).const_mul 2
  have hf (n : ℕ) : Integrable (f n) (configLaw F) := hg.inf (hi n)
  have hm : ∀ᵐ x ∂configLaw F, Monotone fun n => f n x :=
    ae_of_all _ fun x _ _ hab => min_le_min le_rfl
      (mul_le_mul_of_nonneg_left (cap_mono u x hab) (by norm_num))
  have ht : ∀ᵐ x ∂configLaw F, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    filter_upwards [hle] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cap_eventually u x] with n hn
    exact (min_eq_left (hn.symm ▸ hx : g x ≤ 2 * capPairs u n x)).symm
  refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hf hg hm ht) fun n => ?_
  refine (integral_mono (hf n) (hi n) fun x => min_le_right _ _).trans ?_
  rw [integral_const_mul]
  exact bounded_removal h hu (Nat.cast_nonneg n)

end Removal

private theorem cut_sq_le (u : ℝ) (x : Space) : exteriorCut u x ^ 2 ≤ 1 :=
  pow_le_one₀ (exterior_range u x).1 (exterior_range u x).2

private theorem cut_sum_le (hu : 0 < u) (x : Space) :
    innerCut u x + exteriorCut u x ^ 2 ≤ 1 := by
  rcases le_or_gt ‖x‖ (4 * u) with hx | hx
  · rw [exterior_zero hu hx]
    simpa using (innerCut_range u x).2
  rw [innerCut_zero hu (by linarith : 2 * u ≤ ‖x‖), zero_add]
  exact cut_sq_le u x

/-- The part of an ordered interaction left after subtracting the inner screen. -/
private def residualPair (u : ℝ) (x y : Space) :=
  (exteriorCut u x ^ 2 * ‖x‖) * (1 / ‖x - y‖) - exteriorCut u x ^ 2 * screen u x y

private theorem residual_lower (hu : 0 < u) (x y : Space) :
    exteriorCut u x ^ 2 * exteriorCut u y ^ 2 * (‖x‖ / ‖x - y‖) ≤ residualPair u x y := by
  have h := mul_le_mul_of_nonneg_left (cut_sum_le hu y)
    (show 0 ≤ exteriorCut u x ^ 2 * (‖x‖ / ‖x - y‖) by positivity)
  rw [residualPair, screen, norm_sub_rev y x]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

private theorem residual_swap (hu : 0 < u) {x y : Space} (hne : x ≠ y) :
    exteriorCut u x ^ 2 * exteriorCut u y ^ 2 ≤
      residualPair u x y + residualPair u y x := by
  have h : 1 ≤ ‖x‖ / ‖x - y‖ + ‖y‖ / ‖x - y‖ := by
    rw [← add_div, one_le_div (norm_sub_pos_iff.mpr hne)]
    exact norm_sub_le x y
  have hy := residual_lower hu y x
  rw [norm_sub_rev y x, mul_comm (exteriorCut u y ^ 2)] at hy
  refine (le_mul_of_one_le_right (by positivity) h).trans ?_
  rw [mul_add]
  exact add_le_add (residual_lower hu x y) hy

/-- Pairing the two orders gives the product of the exterior weights off the
    diagonal. On the diagonal, each squared weight is at most the weight. -/
private theorem residual_sum (hu : 0 < u) {x : Configuration N} (hx : Function.Injective x) :
    exteriorCount u x ^ 2 - exteriorCount u x ≤
      2 * (exteriorPairs u x - ∑ i, exteriorCut u (x i) ^ 2 * ∑ j, screen u (x i) (x j)) := by
  let w := fun i => exteriorCut u (x i) ^ 2
  let r := fun i j => residualPair u (x i) (x j)
  have hp (i j : Fin N) : w i * w j - (if i = j then w i else 0) ≤ r i j + r j i := by
    by_cases hij : i = j
    · subst j
      have h : w i * w i ≤ w i :=
        mul_le_of_le_one_right (sq_nonneg _) (cut_sq_le u (x i))
      simpa [r, residualPair, screen] using sub_nonpos.mpr h
    rw [ite_eq_right hij, sub_zero]
    exact residual_swap hu (hx.ne hij)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hp i j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum, ← Finset.sum_mul] at hs
  rw [Finset.sum_comm (f := fun i j => r j i), ← two_mul, ← sq] at hs
  have he : (∑ i, ∑ j, r i j) =
      exteriorPairs u x - ∑ i, w i * ∑ j, screen u (x i) (x j) := by
    simp only [r, residualPair, Finset.sum_sub_distrib, Finset.mul_sum, exteriorPairs, pairKernel, w]
  rw [he] at hs
  exact hs

private theorem count_nonneg (u : ℝ) (x : Configuration N) : 0 ≤ exteriorCount u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem screened_count (h : State Z N t F) (hu : 0 < u) (x : Configuration N) :
    exteriorCount u x * (massAt F u - 3 * N * d t / u - 7 * √(u * discrepancy F (d t) x)) ≤
      ∑ i, exteriorCut u (x i) ^ 2 * ∑ j, screen u (x i) (x j) := by
  rw [exteriorCount, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_or_gt (4 * u) ‖x i‖ with hi | hi
  · exact mul_le_mul_of_nonneg_left (screen_points hu hi F h.d_pos x) (sq_nonneg _)
  simp [exterior_zero hu hi.le]

private def exteriorCoeff (t u : ℝ) (F : fermionGraph N) :=
  1 + 2 * deficit t (massAt F) u + 6 * N * d t / u

private theorem pair_lower (h : State Z N t F) (hu : 0 < u) {x : Configuration N}
    (hx : Function.Injective x) :
    exteriorCount u x ^ 2 + (2 * Z - exteriorCoeff t u F) * exteriorCount u x -
      14 * (exteriorCount u x * √(u * discrepancy F (d t) x)) ≤ 2 * exteriorPairs u x := by
  have hd : (Z : ℝ) - massAt F u ≤ deficit t (massAt F) u := by
    rw [← h.charge]
    exact le_max_left _ _
  have hs := screened_count h hu x
  unfold exteriorCoeff
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [residual_sum hu hx, hs, mul_le_mul_of_nonneg_left hd (count_nonneg u x)]

private theorem count_memLp (F : fermionGraph N) (hu : 0 < u) :
    MemLp (exteriorCount u) 2 (configLaw F) := by
  have hi : Integrable (exteriorCount u) (configLaw F) :=
    integrable_finsetSum _ fun i _ => count_int F hu i
  refine MemLp.of_bound hi.aestronglyMeasurable N (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (count_nonneg u x)]
  simpa [exteriorCount] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => cut_sq_le u (x i))

private theorem mass_count (h : State Z N t F) (hu : 0 < u) :
    (N : ℝ) - massAt F (5 * u) ≤ ∫ x, exteriorCount u x ∂configLaw F := by
  let b := fun y : Space => if ‖y‖ ≤ 5 * u then (1 : ℝ) else 0
  have hb : Measurable b :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      measurable_const measurable_const
  have hi : Integrable b (marginal F) := by
    refine (integrable_const (μ := marginal F) (1 : ℝ)).mono' hb.aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by dsimp [b]; split <;> simp
  obtain ⟨hs, he⟩ := config_one F hb hi
  have hc := (count_memLp F hu).integrable (by norm_num)
  have hsum (x : Configuration N) : (N : ℝ) ≤ (∑ i, b (x i)) + exteriorCount u x := by
    have hy (y : Space) : 1 ≤ b y + exteriorCut u y ^ 2 := by
      unfold b
      split
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · rename_i hlt
        simp [exterior_one hu (le_of_not_ge hlt)]
    simpa [exteriorCount, Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => hy (x i))
  have hh := integral_mono (integrable_const (N : ℝ)) (hs.fun_add hc) hsum
  rw [integral_const, smul_eq_mul, config_mass h.mass, one_mul, integral_add hs hc, he] at hh
  rw [massAt_eq, cumulative_indicator]
  exact sub_le_iff_le_add'.mpr hh

private theorem cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := f) (g := g) (μ := μ) (ae_of_all _ hfn) (ae_of_all _ hgn)
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hs

private theorem coeff_nonneg (h : State Z N t F) (hu : 0 < u) :
    0 ≤ exteriorCoeff t u F := by
  have hd := h.d_pos
  have hq : 0 ≤ deficit t (massAt F) u := le_max_right _ _
  unfold exteriorCoeff
  positivity

/-- Cauchy–Schwarz bounds the mean of the count and its product with the
    square root of the discrepancy using the same second moment. -/
private theorem count_moments (h : State Z N t F) (hu : 0 < u) :
    let S := √(∫ x, exteriorCount u x ^ 2 ∂configLaw F)
    (∫ x, exteriorCount u x ∂configLaw F) ≤ S ∧
      S ^ 2 ≤ (exteriorCoeff t u F + 14 * √(u * K t)) * S + 7 * N / u := by
  intro S
  let M : Configuration N → ℝ := exteriorCount u
  let R := fun x => √(u * discrepancy F (d t) x)
  have hM : MemLp M 2 (configLaw F) := count_memLp F hu
  have hmean : (∫ x, M x ∂configLaw F) ≤ S := by
    have hb := cauchy hM (memLp_const (1 : ℝ)) (count_nonneg u) (fun _ => zero_le_one)
    simpa only [mul_one, one_pow, integral_const, smul_eq_mul, config_mass h.mass, Real.sqrt_one]
      using hb
  refine ⟨hmean, ?_⟩
  have hR2 : (fun x => R x ^ 2) = fun x => u * discrepancy F (d t) x :=
    funext fun x => Real.sq_sqrt (mul_nonneg hu.le (discrepancy_nonneg F h.d_pos x))
  obtain ⟨hD, hK⟩ := h.config
  have hR : MemLp R 2 (configLaw F) := by
    have hm : Measurable R := (measurable_const.mul (discrepancy_meas F h.d_pos)).sqrt
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, hR2]
    exact hD.const_mul u
  have her : (∫ x, M x * R x ∂configLaw F) ≤ S * √(u * K t) := by
    refine (cauchy hM hR (count_nonneg u) (fun _ => Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    rw [hR2, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hK hu.le
  have hlin := (hM.integrable (by norm_num)).const_mul (2 * (Z : ℝ) - exteriorCoeff t u F)
  have hprod : Integrable (fun x => M x * R x) (configLaw F) := hM.integrable_mul hR
  have hsum := hM.integrable_sq.fun_add hlin
  have hi := removal_limit h hu (hsum.sub' (hprod.const_mul 14)) (by
    filter_upwards [config_ae F] with x hx
    exact pair_lower h hu hx.2)
  rw [integral_sub hsum (hprod.const_mul 14), integral_add hM.integrable_sq hlin,
    integral_const_mul, integral_const_mul] at hi
  have hs : S ^ 2 = ∫ x, M x ^ 2 ∂configLaw F :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  change _ ≤ 2 * Z * (∫ x, M x ∂configLaw F) + 7 * N / u at hi
  linarith only [hi, hs, her, mul_le_mul_of_nonneg_left hmean (coeff_nonneg h hu)]

private theorem quadratic_bound {s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ^ 2 ≤ a * s + b) : s ≤ a + √b := by
  by_contra! h
  have hl : √b < s - a := by linarith
  have hr : √b < s := by linarith
  have hp := (mul_le_mul_of_nonneg_right hl.le (Real.sqrt_nonneg b)).trans_lt
    (mul_lt_mul_of_pos_left hr ((Real.sqrt_nonneg b).trans_lt hl))
  linarith only [hp, Real.sq_sqrt hb, hs]

/-- Exterior screening estimate for a normalized threshold or bound state. -/
theorem State.exterior (h : State Z N t F) :
    ∀ u, 0 < u →
      (N : ℝ) - t ^ 18 ≤ massAt F (5 * u) - t ^ 18 + 1 + 2 * deficit t (massAt F) u +
        6 * (N : ℝ) * d t / u + 14 * Real.sqrt (u * K t) + Real.sqrt (7 * (N : ℝ) / u) := by
  intro u hu
  obtain ⟨hm, hq⟩ := count_moments h hu
  have hb := quadratic_bound (add_nonneg (coeff_nonneg h hu) (by positivity)) (by positivity) hq
  have hl := (mass_count h hu).trans (hm.trans hb)
  unfold exteriorCoeff at hl
  linarith only [hl]

end
end W4Ionization.Unconditional.Screening
