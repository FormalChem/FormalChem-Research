module

public import FormalChemResearch.PerdewSunFx.Sharp.Separated

public section

namespace FormalChemResearch.PerdewSunFx.Sharp

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Filter Set
open scoped Topology

noncomputable section
set_option maxHeartbeats 900000

@[expose] def normalize (f : Space → ℝ) : Space → ℝ :=
  fun x => (∫ y, f y)⁻¹ * f x

private def integrand (f : Space → ℝ) : Pairs → ℝ :=
  fun p => interaction p.1 p.2 * (f p.1 * f p.2)

private theorem normalize_pow {f : Space → ℝ} (hn : ∀ x, 0 ≤ f x) (hm : 0 < ∫ x, f x) :
    (fun x => normalize f x^(4/3:ℝ)) = (fun x => ((∫ x, f x)⁻¹)^(4/3:ℝ)*f x^(4/3:ℝ)) := by
  funext x
  exact Real.mul_rpow (inv_nonneg.mpr hm.le) (hn x)

theorem normalize_unit {f : Space → ℝ} (hn : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (hm : 0 < ∫ x, f x) (hI : Integrable fun x => f x^(4/3:ℝ)) : UnitDensity (normalize f) := by
  refine ⟨fun x => mul_nonneg (inv_nonneg.mpr hm.le) (hn x), hi.const_mul _,?_,?_⟩
  · unfold normalize
    rw [integral_const_mul,inv_mul_cancel₀ hm.ne']
  · rw [normalize_pow hn hm]
    exact hI.const_mul _

theorem normalize_moment {f : Space → ℝ} (hn : ∀ x, 0 ≤ f x) (hm : 0 < ∫ x, f x) :
    moment (normalize f) = ((∫ x, f x)⁻¹)^(4/3:ℝ)*moment f := by
  unfold moment
  rw [normalize_pow hn hm,integral_const_mul]

theorem normalize_energy (f : Space → ℝ) :
    pairing (normalize f) (normalize f) = ((∫ x, f x)⁻¹)^2*pairing f f := by
  unfold normalize pairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z => by dsimp; ring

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

private def balls : ℕ → Set Space := fun n => Metric.ball 0 ((n:ℝ)+1)

private theorem eventually_mem (x : Space) : ∀ᶠ n in atTop, x ∈ balls n := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [balls,Metric.mem_ball,dist_zero_right]
  linarith [show (k:ℝ) ≤ n by exact_mod_cast hn]

theorem ratio_le_C2 {f : Space → ℝ} (hu : UnitDensity f) :
    pairing f f / moment f ≤ C2 := by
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
  have ht : Tendsto (fun n => moment (u n)) atTop (𝓝 (moment f)) := by
    unfold moment
    simp_rw [ep]
    exact cut_limit balls hb eventually_mem hu.2.2.2
  have hd : Tendsto (fun n => pairing (u n) (u n)) atTop (𝓝 (pairing f f)) := by
    let s (n : ℕ) := balls n ×ˢ balls n
    have es (n) : MeasurableSet (s n) := (hb n).prod (hb n)
    have ev (z : Pairs) : ∀ᶠ n in atTop, z ∈ s n :=
      (eventually_mem z.1).and (eventually_mem z.2)
    have eq (n) : integrand (u n) = (s n).indicator (integrand f) := by
      funext z
      by_cases h : z.1 ∈ balls n <;> by_cases k : z.2 ∈ balls n <;> simp [integrand,u,s,h,k]
    change Tendsto (fun n => ∫ z, integrand (u n) z) atTop (𝓝 (∫ z, integrand f z))
    simp_rw [eq]
    exact cut_limit s es ev (f := integrand f) hu.energy
  have hinv := hm.inv₀ one_ne_zero
  have hp := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).continuousAt.tendsto.comp hinv
  have he := ((hinv.pow 2).mul hd).div (hp.mul ht)
    (by simp [hu.pos.ne'] : (1:ℝ)⁻¹^(4/3:ℝ) * moment f ≠ 0)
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

theorem one_nonempty : oneRatios.Nonempty := by
  let B := Metric.ball (0 : Space) 1
  let f := B.indicator (fun _ => (1 : ℝ))
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hf : Integrable f :=
    (integrable_indicator_iff hB).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hm : 0 < ∫ x, f x := by
    unfold f
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      ⟨(0 : Space), Metric.mem_ball_self (by norm_num)⟩).ne' measure_ball_lt_top.ne
  have he : (fun x => f x ^ (4/3 : ℝ)) = f := by
    funext x
    by_cases hx : x ∈ B <;> simp [f,hx,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  have hu := normalize_unit (f := f) (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    hf hm (by rwa [he])
  exact ⟨_,normalize f,hu,rfl⟩

theorem C1_le_C2 : C1 ≤ C2 := by
  apply csSup_le one_nonempty
  rintro _ ⟨f,hf,rfl⟩
  exact ratio_le_C2 hf

theorem C2_eq_C1 : C2 = C1 := le_antisymm C2_le_C1 C1_le_C2

end
end FormalChemResearch.PerdewSunFx.Sharp
