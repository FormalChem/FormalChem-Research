module

public import FormalChemResearch.FancherHorowitz.Cube

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz.Cube
open Finset Filter Topology

theorem stationary_curve (t : ℝ) (ht : 0 < t) (hm : ∀ i, 0 < mass t i) :
    ∀ᶠ x in 𝓝 (0 : ℝ), (∀ i, 0 < law t x i) ∧ ∑ i, law t x i = 1 ∧
      (∀ i j, (arc i j → 0 < rate t x i j) ∧ (¬arc i j → rate t x i j = 0)) ∧
      ∀ i, ∑ j, law t x i * rate t x i j = ∑ j, law t x j * rate t x j i := by
  have hl : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i, 0 < law t x i :=
    eventually_all.mpr fun i => (law_deriv t i).continuousAt.eventually
      (lt_mem_nhds (by simpa [law] using hm i))
  have hf : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i j, 0 < 1 + x * (slope t i + d i j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : Continuous (fun x : ℝ => 1 + x * (slope t i + d i j)) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [hl, hf] with x hx hy
  refine ⟨hx, law_sum t x, fun i j => ?_, fun i => ?_⟩
  · constructor
    · intro h
      refine div_pos (mul_pos ?_ (hy i j)) (hx i)
      unfold q
      split_ifs <;> first | exact ht | exact one_pos | unfold arc at h; tauto
    · intro h
      simp only [arc, not_or] at h
      simp [rate, flux, q, h.1, h.2.1, h.2.2]
  · have he (a b : Site) : law t x a * rate t x a b = flux t x a b :=
      mul_div_cancel₀ _ (hx a).ne'
    simp_rw [he]
    exact balance t x ht i

theorem observable_deriv (t : ℝ) :
    HasDerivAt (fun x => ∑ i, Q i * law t x i) (sensitivity t) 0 :=
  HasDerivAt.fun_sum fun i _ => (law_deriv t i).const_mul (Q i)

theorem quarter : sensitivity 0 = 1 / 4 := by
  norm_num [sensitivity, Q, level, Fin.sum_univ_succ, mass, slope, num, avg, D]

theorem finite_rate_limit (δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ (∀ i, |law t 0 i - mass 0 i| < ε) ∧
      |sensitivity t - 1/4| < δ := by
  have hc : ContinuousAt sensitivity 0 := by
    have hn : D 0 ≠ 0 := by norm_num [D]
    have hm (i : Site) : Continuous (fun t => mass t i) := by
      unfold mass
      split_ifs <;> fun_prop
    have hp (i : Site) : Continuous (fun t => num t i) := by
      fin_cases i <;> simp [num] <;> fun_prop
    have hd' : Continuous D := by unfold D; fun_prop
    unfold sensitivity slope avg
    fun_prop
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), |sensitivity t - 1/4| < δ := by
    simpa [Real.dist_eq, quarter] using hc.eventually (Metric.ball_mem_nhds _ hd)
  have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1/2 ∧ t < ε ∧
      |sensitivity t - 1/4| < δ :=
    Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds
       (Eventually.and (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)) (Eventually.and (gt_mem_nhds he) hs)))
  obtain ⟨t, ht, hu, hv, hw⟩ := ha.exists
  refine ⟨t, ht, hu, fun i => ?_, hw⟩
  simp only [law, zero_mul, add_zero, mul_one, mass]
  split_ifs <;> rw [abs_lt] <;> constructor <;> linarith

theorem refutes_three_quarters (ε : ℝ) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 < mass t i) ∧
      (∀ i, |law t 0 i - mass 0 i| < ε) ∧ sensitivity t < 3/4 := by
  obtain ⟨t, ht, hu, hv, hw⟩ := finite_rate_limit (1/2) ε (by norm_num) he
  refine ⟨t, ht, fun i => ?_, hv, ?_⟩
  · unfold mass
    split <;> linarith
  · rw [abs_lt] at hw
    linarith

end FormalChemResearch.FancherHorowitz.Cube
