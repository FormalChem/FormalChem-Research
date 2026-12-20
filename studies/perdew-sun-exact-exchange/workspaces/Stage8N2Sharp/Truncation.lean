import Stage8N2Sharp.Separated

open PerdewSunSchurPSD MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Stage8N2Sharp

private theorem cut_limit {X : Type} [MeasureSpace X]
    (s : ℕ → Set X) (hs : ∀ n, MeasurableSet (s n)) (he : ∀ x, ∀ᶠ n in atTop, x ∈ s n)
    {f : X → ℝ} (hi : Integrable f) :
    Tendsto (fun n => ∫ x, (s n).indicator f x) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (hi.indicator (hs n)).aestronglyMeasurable) hi.norm
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · by_cases hx : x ∈ s n
    · simp [hx]
    · simp [hx]
  · apply tendsto_const_nhds.congr'
    filter_upwards [he x] with n hn
    exact (indicator_of_mem hn f).symm

private def balls (n : ℕ) := Metric.ball (0:Space) (n+1:ℝ)

private theorem eventually_mem (x : Space) : ∀ᶠ n in atTop, x ∈ balls n := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [balls,Metric.mem_ball,dist_zero_right]
  linarith [show (k:ℝ) ≤ n by exact_mod_cast hn]

theorem ratio_le_C2 {f : Space → ℝ} (hu : UnitDensity f) :
    hartreeEnergy f / densityMoment f ≤ C2 := by
  let u (n : ℕ) := (balls n).indicator f
  have hb (n) : MeasurableSet (balls n) := Metric.isOpen_ball.measurableSet
  have hn (n x) : 0 ≤ u n x := indicator_nonneg (fun y _ => hu.1 y) _
  have hi (n) : Integrable (u n) := hu.2.1.indicator (hb n)
  have hm : Tendsto (fun n => ∫ x, u n x) atTop (𝓝 1) := by
    simpa only [hu.2.2.1] using cut_limit balls hb eventually_mem hu.2.1
  have ep (n) : (fun x => u n x^(4/3:ℝ)) = (balls n).indicator (fun x => f x^(4/3:ℝ)) := by
    funext x
    by_cases hx : x ∈ balls n <;> simp [u,hx,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  have hI (n) : Integrable fun x => u n x^(4/3:ℝ) := by
    rw [ep]
    exact hu.2.2.2.indicator (hb n)
  have ht : Tendsto (fun n => densityMoment (u n)) atTop (𝓝 (densityMoment f)) := by
    unfold densityMoment
    simp_rw [ep]
    exact cut_limit balls hb eventually_mem hu.2.2.2
  have hd : Tendsto (fun n => hartreeEnergy (u n)) atTop (𝓝 (hartreeEnergy f)) := by
    let s (n : ℕ) := balls n ×ˢ balls n
    have es (n) : MeasurableSet (s n) := (hb n).prod (hb n)
    have ev (z : PairSpace) : ∀ᶠ n in atTop, z ∈ s n :=
      (eventually_mem z.1).and (eventually_mem z.2)
    have eq (n) : kernel (u n) = (s n).indicator (kernel f) := by
      funext z
      by_cases h : z.1 ∈ balls n <;> by_cases k : z.2 ∈ balls n <;> simp [kernel,u,s,h,k]
    change Tendsto (fun n => ∫ z, kernel (u n) z) atTop (𝓝 (∫ z, kernel f z))
    simp_rw [eq]
    exact cut_limit s es ev (f := kernel f) hu.energy
  have hinv := hm.inv₀ one_ne_zero
  have hp := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).continuousAt.tendsto.comp hinv
  have he := ((hinv.pow 2).mul hd).div (hp.mul ht)
    (by simp [hu.pos.ne'] : (1:ℝ)⁻¹^(4/3:ℝ) * densityMoment f ≠ 0)
  simp only [inv_one,one_pow,Real.one_rpow,one_mul,Function.comp_apply] at he
  apply le_of_tendsto he
  filter_upwards [hm.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n h
  have hpos : 0 < ∫ x, u n x := h
  have e := normalize_unit (hn n) (hi n) hpos (hI n)
  have hc := compact_ratio e (R := n+1) (by positivity) (by
    intro x hx
    by_contra! h'
    have hh : x ∉ balls n := by simpa [balls] using h'.le
    simp [normalize,u,hh] at hx)
  rw [normalize_energy,normalize_moment (hn n) hpos] at hc
  exact le_csSup two_bounded hc

end Stage8N2Sharp
