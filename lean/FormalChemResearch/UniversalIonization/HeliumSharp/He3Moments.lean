module

public import FormalChemResearch.UniversalIonization.HeliumDianion.Bernstein

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumSharp
open Real MeasureTheory Filter Set
open scoped Topology

noncomputable def radialMode (r : ℝ) := 4*r*(r-1)/(4*r^2+5*r+4)

noncomputable def exponentialMoment (a : ℝ) :=
  ∫ r in Ioi (0 : ℝ), Real.exp (-a*r)*(r*radialMode r)

private theorem moment_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r => Real.exp (-a*r)*(r*radialMode r)) (Ioi 0) := by
  have H : IntegrableOn (fun r : ℝ => r * Real.exp (-a*r)) (Ioi 0) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
      (by norm_num) (by norm_num) ha)
  refine H.mono' (by unfold radialMode; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  have hr' : 0 ≤ r := hr.le
  have hd : 0 < 4*r^2+5*r+4 := by positivity
  have hv : |radialMode r| ≤ 1 := by
    rw [abs_le]
    exact ⟨(le_div_iff₀ hd).2 (by nlinarith [sq_nonneg r]),
      (div_le_iff₀ hd).2 (by nlinarith)⟩
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hr']
  nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (mul_nonneg hr' (Real.exp_pos (-a*r)).le)]

def momentDen (t : ℝ) := 4-3*t+3*t^2
noncomputable def residual (a : ℝ) (p : Polynomial ℝ) (t : ℝ) :=
  (a*p.eval t + t^2*p.derivative.eval t - 1/a)*momentDen t + (1-t)*(9-5*t)

/-- A uniform residual bound integrates to an absolute moment error of at most d. -/
private theorem moment_sandwich {a d : ℝ} (ha : 0 < a) (p : Polynomial ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1,
      -(a*d*momentDen t) ≤ residual a p t ∧ residual a p t ≤ a*d*momentDen t) :
    p.eval 1-d ≤ exponentialMoment a ∧ exponentialMoment a ≤ p.eval 1+d := by
  let t := fun r : ℝ => (1+r)⁻¹
  let g := fun c r : ℝ => -Real.exp (-a*r)*(r/a+p.eval (t r)+c)
  let gp := fun c r : ℝ => Real.exp (-a*r)*
    (r+a*(p.eval (t r)+c)+(t r)^2*p.derivative.eval (t r)-1/a)
  have derivG (c r : ℝ) (hr : 0 ≤ r) : HasDerivAt (g c) (gp c r) r := by
    have h1 : 1+r ≠ 0 := by linarith
    have ht : HasDerivAt t (-(t r)^2) r := by
      convert (((hasDerivAt_id r).const_add 1).inv h1) using 1
      · rfl
      · simp [t, inv_pow, div_eq_mul_inv]
    have he := (((hasDerivAt_id r).const_mul (-a)).exp).neg
    convert he.mul ((((hasDerivAt_id r).div_const a).add ((p.hasDerivAt _).comp r ht)).add_const c)
      using 1
    · rfl
    · dsimp [gp]; field_simp; ring
  have limitG (c : ℝ) : Tendsto (g c) atTop (𝓝 0) := by
    have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    have hre := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
    simp only [Real.rpow_one] at hre
    have hp := ((p.continuous.continuousAt.tendsto.comp ht).add_const c)
    convert ((hre.div_const a).add (he.mul hp)).neg using 1
    · funext x
      simp [g, neg_mul]
      ring
    · simp
  have bounds (r : ℝ) (hr : 0 ≤ r) :
      gp (-d) r ≤ Real.exp (-a*r)*(r*radialMode r) ∧
      Real.exp (-a*r)*(r*radialMode r) ≤ gp d r := by
    have ht0 : 0 < t r := inv_pos.mpr (by linarith)
    have ht1 : t r ≤ 1 := (inv_le_one₀ (by linarith : 0 < 1+r)).2 (by linarith)
    obtain ⟨lo, hi⟩ := h _ ⟨ht0.le, ht1⟩
    have hd : 0 < momentDen (t r) := by unfold momentDen; nlinarith [sq_nonneg (t r)]
    have alg : (r*radialMode r-r)*momentDen (t r) = -((1-t r)*(9-5*t r)) := by
      dsimp [radialMode, momentDen, t]
      field_simp [show 1+r ≠ 0 by linarith, show 4*r^2+5*r+4 ≠ 0 by positivity]
      ring
    unfold residual at lo hi
    constructor <;> apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le <;>
      apply (mul_le_mul_iff_left₀ hd).1 <;> linarith only [lo, hi, alg]
  have hi := moment_integrable ha
  have it := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have g0 (c : ℝ) : g c 0 = -(p.eval 1+c) := by simp [g,t]
  have hs (c : ℝ) : Tendsto (fun R => g c R-g c 0) atTop (𝓝 (p.eval 1+c)) := by
    simpa [g0] using (limitG c).sub_const (g c 0)
  have hci (R : ℝ) : IntegrableOn (fun r => Real.exp (-a*r)*(r*radialMode r)) (Icc 0 R) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    intro r hr
    have hr' := hr.1
    unfold radialMode
    fun_prop (disch := positivity)
  constructor
  · apply le_of_tendsto_of_tendsto (by simpa [sub_eq_add_neg] using hs (-d)) it
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hR
      (fun x hx => (derivG _ x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (derivG _ x hx.1.le).hasDerivWithinAt) (hci R) (fun x hx => (bounds x hx.1.le).1)
  · apply le_of_tendsto_of_tendsto it (hs d)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hR
      (fun x hx => (derivG _ x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (derivG _ x hx.1.le).hasDerivWithinAt) (hci R) (fun x hx => (bounds x hx.1.le).2)



open AtomicIonization.HeliumDianion.Bernstein
open Polynomial

noncomputable def approx_two : Polynomial ℝ :=
  C (-875004781/1000000000) * X^0 +
    C (906848797/1000000000) * X^1 +
    C (433828509/1000000000) * X^2 +
    C (-185235907/500000000) * X^3 +
    C (-34916241/125000000) * X^4 +
    C (2166789/25000000) * X^5 +
    C (184271497/1000000000) * X^6 +
    C (-84269693/1000000000) * X^7

def cert_two_lo : List ℚ :=
  [761752, 4219062, -92498208, 624428897, -1736923917, 1614459696, 1029307058, -1489273774, -2765117810, 4580932341, -1769663553]

private theorem two_lo (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (2:ℝ)/10000*momentDen t + residual (2) approx_two t := by
  have h (l u : ℚ) (hc : checkBernstein1D cert_two_lo l u = true)
      (hl : (l:ℝ) ≤ t) (hu : t ≤ (u:ℝ)) := checkBernstein1D_sound _ _ _ hc t hl hu
  have hh : 0 ≤ evalPolyReal cert_two_lo t := by
    obtain ⟨h0,h1⟩ := ht
    by_cases h0 : t ≤ 1/2
    · exact h (0) (1/2) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
    exact h (1/2) (1) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
  have he : evalPolyReal cert_two_lo t = 1000000000 * ((2:ℝ)/10000*momentDen t + residual (2) approx_two t) := by
    norm_num [evalPolyReal, horner, cert_two_lo, approx_two, residual, momentDen, derivative_add, derivative_mul, derivative_pow]
    ring
  rw [he] at hh
  linarith only [hh]

def cert_two_hi : List ℚ :=
  [838248, -5419062, 93698208, -624428897, 1736923917, -1614459696, -1029307058, 1489273774, 2765117810, -4580932341, 1769663553]

private theorem two_hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (2:ℝ)/10000*momentDen t - residual (2) approx_two t := by
  have h (l u : ℚ) (hc : checkBernstein1D cert_two_hi l u = true)
      (hl : (l:ℝ) ≤ t) (hu : t ≤ (u:ℝ)) := checkBernstein1D_sound _ _ _ hc t hl hu
  have hh : 0 ≤ evalPolyReal cert_two_hi t := by
    obtain ⟨h0,h1⟩ := ht
    by_cases h0 : t ≤ 1/4
    · exact h (0) (1/4) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
    by_cases h1 : t ≤ 1/2
    · exact h (1/4) (1/2) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
    by_cases h2 : t ≤ 3/4
    · exact h (1/2) (3/4) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
    exact h (3/4) (1) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
  have he : evalPolyReal cert_two_hi t = 1000000000 * ((2:ℝ)/10000*momentDen t - residual (2) approx_two t) := by
    norm_num [evalPolyReal, horner, cert_two_hi, approx_two, residual, momentDen, derivative_add, derivative_mul, derivative_pow]
    ring
  rw [he] at hh
  linarith only [hh]

theorem moment_two_enclosure :
    (1392422495673747/576460752303423488:ℝ) ≤ exponentialMoment (2) ∧
    exponentialMoment (2) ≤ (1540306610324917/576460752303423488:ℝ) := by
  have H := moment_sandwich (a := 2) (d := 1/10000) (by norm_num) approx_two (fun t ht => by
    constructor <;> linarith only [two_lo t ht, two_hi t ht])
  norm_num [approx_two] at H
  constructor <;> linarith only [H.1,H.2]

noncomputable def approx_fifteen_sevenths : Polynomial ℝ :=
  C (-416113311/500000000) * X^0 +
    C (52899017/62500000) * X^1 +
    C (433290093/1000000000) * X^2 +
    C (-346604823/1000000000) * X^3 +
    C (-36110297/125000000) * X^4 +
    C (87547423/1000000000) * X^5 +
    C (183152549/1000000000) * X^6 +
    C (-41823791/500000000) * X^7

def cert_fifteen_sevenths_lo : List ℚ :=
  [17208040, 86262930, -1910475102, 12849372513, -35329771998, 31004390724, 26209400820, -36030169071, -54820985808, 94827823614, -36888583662]

private theorem fifteen_sevenths_lo (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (15/7:ℝ)/10000*momentDen t + residual (15/7) approx_fifteen_sevenths t := by
  have h (l u : ℚ) (hc : checkBernstein1D cert_fifteen_sevenths_lo l u = true)
      (hl : (l:ℝ) ≤ t) (hu : t ≤ (u:ℝ)) := checkBernstein1D_sound _ _ _ hc t hl hu
  have hh : 0 ≤ evalPolyReal cert_fifteen_sevenths_lo t := by
    obtain ⟨h0,h1⟩ := ht
    by_cases h0 : t ≤ 1/2
    · exact h (0) (1/2) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
    exact h (1/2) (1) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
  have he : evalPolyReal cert_fifteen_sevenths_lo t = 21000000000 * ((15/7:ℝ)/10000*momentDen t + residual (15/7) approx_fifteen_sevenths t) := by
    norm_num [evalPolyReal, horner, cert_fifteen_sevenths_lo, approx_fifteen_sevenths, residual, momentDen, derivative_add, derivative_mul, derivative_pow]
    ring
  rw [he] at hh
  linarith only [hh]

def cert_fifteen_sevenths_hi : List ℚ :=
  [18791960, -113262930, 1937475102, -12849372513, 35329771998, -31004390724, -26209400820, 36030169071, 54820985808, -94827823614, 36888583662]

private theorem fifteen_sevenths_hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (15/7:ℝ)/10000*momentDen t - residual (15/7) approx_fifteen_sevenths t := by
  have h (l u : ℚ) (hc : checkBernstein1D cert_fifteen_sevenths_hi l u = true)
      (hl : (l:ℝ) ≤ t) (hu : t ≤ (u:ℝ)) := checkBernstein1D_sound _ _ _ hc t hl hu
  have hh : 0 ≤ evalPolyReal cert_fifteen_sevenths_hi t := by
    obtain ⟨h0,h1⟩ := ht
    by_cases h0 : t ≤ 1/4
    · exact h (0) (1/4) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
    by_cases h1 : t ≤ 1/2
    · exact h (1/4) (1/2) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
    by_cases h2 : t ≤ 3/4
    · exact h (1/2) (3/4) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
    exact h (3/4) (1) (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)
  have he : evalPolyReal cert_fifteen_sevenths_hi t = 21000000000 * ((15/7:ℝ)/10000*momentDen t - residual (15/7) approx_fifteen_sevenths t) := by
    norm_num [evalPolyReal, horner, cert_fifteen_sevenths_hi, approx_fifteen_sevenths, residual, momentDen, derivative_add, derivative_mul, derivative_pow]
    ring
  rw [he] at hh
  linarith only [hh]

theorem moment_fifteen_sevenths_enclosure :
    (-635225583884547/576460752303423488:ℝ) ≤ exponentialMoment (15/7) ∧
    exponentialMoment (15/7) ≤ (-503290735843751/576460752303423488:ℝ) := by
  have H := moment_sandwich (a := 15/7) (d := 1/10000) (by norm_num) approx_fifteen_sevenths (fun t ht => by
    constructor <;> linarith only [fifteen_sevenths_lo t ht, fifteen_sevenths_hi t ht])
  norm_num [approx_fifteen_sevenths] at H
  constructor <;> linarith only [H.1,H.2]

end AtomicIonization.HeliumSharp
