import PerdewSunSchurPSD6.S6ComplexGram

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PerdewSunSchurPSD6

open MeasureTheory
open scoped BigOperators

/-- **The isolated slowest-ray block**: a genuine rank-`1` complex block with a single contact
column `v₀ = 1/32768` and the slowest Yukawa ray `v = -1/8` (rate `y₁ = 1/256`) on the same row.
Its contact charge is `‖v₀‖² = 2^{-30}`, and its contact–radial pairing is `-(2^{-18})`. -/
@[reducible] def slowRay : CBlock (Fin 1) where
  mode := CMode.phasor 0
  rank := 1
  v0 := fun _ => (1 / 32768 : ℂ)
  v := fun _ _ => (-(1 / 8) : ℂ)

/-- The single row of the isolated block. -/
def slowRayRow : Fin 1 := 0

/-- The block has a single row. -/
theorem slowRay_rank : slowRay.rank = 1 := rfl

/-- Contact column of the slowest-ray row. -/
theorem slowRay_v0_zero : slowRay.v0 slowRayRow = (1 / 32768 : ℂ) := rfl

/-- Slowest Yukawa column of the slowest-ray row. -/
theorem slowRay_v_zero : slowRay.v slowRayRow 0 = (-(1 / 8) : ℂ) := rfl

/-- The contact–radial pairing is the exact negative cross term `-(2^{-18})`. -/
theorem slowRay_contact :
    slowRay.v0 slowRayRow * star (slowRay.v slowRayRow 0) = (-(1 / 262144) : ℂ) := by
  rw [slowRay_v0_zero, slowRay_v_zero]
  norm_num

/-- The real part of the contact–radial pairing is the negative cross term `-(2^{-18})`. -/
theorem slowRay_cross_nonzero :
    (slowRay.v0 slowRayRow * star (slowRay.v slowRayRow 0)).re = (-(1 / 262144) : ℝ) := by
  rw [slowRay_contact]
  norm_num

/-- **Diagonal contact cost** of the isolated row: `‖v₀‖² = 2^{-30}`. -/
theorem slowRay_diag_cost : ‖slowRay.v0 slowRayRow‖ ^ 2 = (2 : ℝ) ^ (-30 : ℤ) := by
  rw [slowRay_v0_zero]
  rw [show ‖(1 / 32768 : ℂ)‖ = (1 / 32768 : ℝ) by
    rw [show (1 / 32768 : ℂ) = ((1 / 32768 : ℝ) : ℂ) by norm_num]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by norm_num)]
  norm_num [zpow_neg]

/-- The diagonal cost is strictly positive. -/
theorem slowRay_diag_cost_pos : 0 < ‖slowRay.v0 slowRayRow‖ ^ 2 := by
  rw [slowRay_diag_cost]
  norm_num [zpow_neg]

/-- The radial column of the isolated row is non-zero. -/
theorem slowRay_radial_nonzero : slowRay.v slowRayRow 0 ≠ 0 := by
  rw [slowRay_v_zero]
  norm_num

/-- The single-block certificate carrying only the isolated slowest ray. -/
@[reducible] def slowRaySpec : ComplexCertSpec where
  nE := 0
  nY := 1
  p := fun i => i.elim0
  y := fun _ => (1 / 256 : ℝ)
  p_pos := fun i => i.elim0
  y_pos := fun _ => by norm_num
  nBE := 0
  nBY := 1
  E := fun i => i.elim0
  Y := fun _ => slowRay

/-- **Exact total contact charge of the isolated row**: `2^{-30}`, with no spurious `1/64`
contribution (the radial column carries no charge). -/
theorem slowRay_c0 : c0C slowRaySpec = (2 : ℝ) ^ (-30 : ℤ) := by
  have h1 : (∑ b : Fin slowRaySpec.nBE,
      ∑ l, ‖(slowRaySpec.E b).v0 l‖ ^ 2) = 0 := sum_fin_zero _
  have h2 : (∑ b : Fin slowRaySpec.nBY,
      ∑ l, ‖(slowRaySpec.Y b).v0 l‖ ^ 2) = ‖slowRay.v0 slowRayRow‖ ^ 2 := by
    rw [Fin.sum_univ_one]
    rw [Fin.sum_univ_one]
  unfold c0C
  rw [h1, h2, slowRay_diag_cost, zero_add]

/-- The Yukawa profile is bounded by one on the nonnegative axis. -/
theorem yukawaPhi_le_one {z : ℝ} (hz : 0 ≤ z) : PerdewSunSchurPSD.yukawaPhi z ≤ 1 := by
  unfold PerdewSunSchurPSD.yukawaPhi
  have h : (0:ℝ) ≤ 1 := zero_le_one
  have hle : ∀ s ∈ Set.Icc (0:ℝ) 1, Real.exp (-s * z) ≤ 1 := by
    intro s hs
    rw [Real.exp_le_one_iff]
    have : 0 ≤ s * z := mul_nonneg hs.1 hz
    linarith
  have hfi : IntervalIntegrable (fun s : ℝ => Real.exp (-s * z)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * z)).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  calc ∫ s in (0:ℝ)..1, Real.exp (-s * z) ≤ ∫ s in (0:ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) hfi hgi hle
    _ = 1 := by simp

/-- The Yukawa profile is **antitone** on `[0, ∞)` (the corrected orientation of the blueprint). -/
theorem yukawaPhi_antitoneOn : AntitoneOn PerdewSunSchurPSD.yukawaPhi (Set.Ici 0) := by
  intro z1 hz1 z2 hz2 hz12
  have hz1' : (0:ℝ) ≤ z1 := hz1
  have hz2' : (0:ℝ) ≤ z2 := hz2
  unfold PerdewSunSchurPSD.yukawaPhi
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-s * z2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-s * z1)).intervalIntegrable _ _) ?_
  intro s hs
  refine Real.exp_le_exp.mpr ?_
  have hs0 : (0:ℝ) ≤ s := hs.1
  nlinarith

/-- The slowest-ray exponential is antitone in the radial argument. -/
theorem slowRay_dominates {u U : ℝ} (_hU : 0 ≤ U) (hu : U ≤ u) :
    Real.exp (-(1 / 256 : ℝ) * u) ≤ Real.exp (-(1 / 256 : ℝ) * U) := by
  refine Real.exp_le_exp.mpr ?_
  nlinarith

theorem slowRay_dominates_contact {u U : ℝ} (hU : 0 ≤ U) (hu : U ≤ u) :
    (1 / 262144 : ℝ) * Real.exp (-(1 / 256 : ℝ) * u)
      ≤ (1 / 262144 : ℝ) * Real.exp (-(1 / 256 : ℝ) * U) := by
  exact mul_le_mul_of_nonneg_left (slowRay_dominates hU hu) (by norm_num)

/-! ## Realizability of the slowest-ray block: one-sided tail bounds

The isolated block is **not** a bounded kernel.  Its exact value *after scaling by `t u`* is
`t * u * K(t,u) = -(a² e^{-au} + (a t)² e^{-atu}) / (4π · 2¹⁸) + (u/64) · yukawaPair a (a t) u`
with `a = 1/256` (`slowRay_scaled_exp_eq` below); the unscaled decomposition
(`slowRay_kernel_decomp`) reads
`t * K(t,u) = -(1/2¹⁸)(yukawaSingle (t/256) u + yukawaSingle (1/256) u) + (1/64) yukawaPair …`.

Two different kernel objects must be kept apart here:

* the **unscaled** kernel `K` carries a genuine `1/u` divergence as `u → 0⁺`, because
  `yukawaSingle c u = c² e^{-cu} / (4π u)` and the second contact term has the fixed width
  `a = 1/256`, so `K(t,u) → -∞`;
* multiplying by `u` damps that contact to the **bounded scaled contact** `t * u * K(t,u)`,
  which stays finite as `u → 0⁺`; it does not bound the kernel from *below* however, since the
  contact column is still negative.

Consequently the two-sided bounds `|K| ≤ const` and `|K| ≤ κ/u` are both **false** for
`slowRaySpec`.  What *is* true — and what the tail and small-scale certificates actually
consume — are the **one-sided upper bounds** proved below: on the scaled contact
`t * u * K(t,u) ≤ a² t /(256π)`, and on the unscaled kernel `K(t,u) ≤ 10⁻⁶/u`, for every
`t ∈ (0,1]`, `u > 0`. -/

/-- The single Yukawa profile is positive on the positive axis. -/
theorem yukawaSingle_pos {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    0 < PerdewSunSchurPSD.yukawaSingle c u := by
  unfold PerdewSunSchurPSD.yukawaSingle
  positivity

/-- `1 - exp(-x) ≤ x` for `x ≥ 0`, the elementary Lipschitz bound at the origin. -/
theorem one_sub_exp_neg_le {x : ℝ} (_hx : 0 ≤ x) : 1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- **Scaled pair bound at equal width ratios.**  For `0 < a`, `0 < t ≤ 1`, `u > 0` the Yukawa
pair kernel at the widths `(a, a t)` is dominated by `a² t / (4π u)`.  This is the exact bound
that keeps the `t`-factor of the tail budget visible. -/
theorem yukawaPair_le_scaled {a t u : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u) :
    PerdewSunSchurPSD.yukawaPair a (a * t) u ≤ a ^ 2 * t / (4 * Real.pi * u) := by
  rcases lt_or_eq_of_le ht1 with hlt | heq
  · have hmin : min a (a * t) = a * t := min_eq_right (by nlinarith)
    have habs : |a * t - a| = a * (1 - t) := by
      rw [abs_of_neg (by nlinarith)]
      ring
    have hz : a * (1 - t) * u ≠ 0 := by
      have h1 : 0 < a * (1 - t) := by nlinarith
      positivity
    have hform : PerdewSunSchurPSD.yukawaPair a (a * t) u
        = a ^ 3 * t ^ 2 / (4 * Real.pi * (1 + t)) * Real.exp (-(a * t) * u)
            * ((1 - Real.exp (-(a * (1 - t) * u))) / (a * (1 - t) * u)) := by
      unfold PerdewSunSchurPSD.yukawaPair
      rw [hmin, habs, PerdewSunSchurPSD.yukawaPhi_of_ne_zero hz]
      field_simp
    have hx : a * t * u * Real.exp (-(a * t) * u) ≤ 1 := by
      have h := Real.mul_exp_neg_le_exp_neg_one (a * t * u)
      rw [show -(a * t * u) = -(a * t) * u from by ring] at h
      have h2 : Real.exp (-1) ≤ 1 := by
        rw [Real.exp_le_one_iff]; norm_num
      linarith
    have hphi_le : (1 - Real.exp (-(a * (1 - t) * u))) / (a * (1 - t) * u) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_sub_exp_neg_le (by positivity)
    rw [hform]
    have hfac : a ^ 3 * t ^ 2 / (4 * Real.pi * (1 + t)) * Real.exp (-(a * t) * u)
        = (a ^ 2 * t / (4 * Real.pi * u)) * (a * t * u * Real.exp (-(a * t) * u) / (1 + t)) := by
      field_simp
    calc a ^ 3 * t ^ 2 / (4 * Real.pi * (1 + t)) * Real.exp (-(a * t) * u)
          * ((1 - Real.exp (-(a * (1 - t) * u))) / (a * (1 - t) * u))
        ≤ a ^ 3 * t ^ 2 / (4 * Real.pi * (1 + t)) * Real.exp (-(a * t) * u) * 1 :=
          mul_le_mul_of_nonneg_left hphi_le (by positivity)
      _ = (a ^ 2 * t / (4 * Real.pi * u)) * (a * t * u * Real.exp (-(a * t) * u) / (1 + t)) := by
          rw [hfac, mul_one]
      _ ≤ (a ^ 2 * t / (4 * Real.pi * u)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (div_le_self (by positivity) (by linarith)).trans hx
      _ = a ^ 2 * t / (4 * Real.pi * u) := mul_one _
  · subst heq
    rw [mul_one, PerdewSunSchurPSD.yukawaPair_equal a u ha]
    have hx : a * u * Real.exp (-a * u) ≤ 1 := by
      have h := Real.mul_exp_neg_le_exp_neg_one (a * u)
      rw [show -(a * u) = -a * u from by ring] at h
      have h2 : Real.exp (-1) ≤ 1 := by
        rw [Real.exp_le_one_iff]; norm_num
      linarith
    have hfac : a ^ 3 / (8 * Real.pi) * Real.exp (-a * u)
        = (a ^ 2 * 1 / (4 * Real.pi * u)) * (a * u * Real.exp (-a * u) / 2) := by
      field_simp
      norm_num
    rw [hfac]
    calc (a ^ 2 * 1 / (4 * Real.pi * u)) * (a * u * Real.exp (-a * u) / 2)
        ≤ (a ^ 2 * 1 / (4 * Real.pi * u)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [hx]
      _ = a ^ 2 * 1 / (4 * Real.pi * u) := mul_one _

/-- **Exact decomposition of the isolated block.**  The kernel scaled by `t` splits into the
negative contact column and the positive pair column:
`t K(t,u) = -(1/2¹⁸)(yukawaSingle (t/256) u + yukawaSingle (1/256) u)
   + (1/64) yukawaPair (1/256) (t/256) u`. -/
theorem slowRay_kernel_decomp {t u : ℝ} (ht : 0 < t) :
    t * complexOffDiagKernel slowRaySpec 1 t u
      = -(1 / 262144 : ℝ) * (PerdewSunSchurPSD.yukawaSingle (t / 256) u
              + PerdewSunSchurPSD.yukawaSingle (1 / 256) u)
          + (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u := by
  have hE : (∑ i : Fin slowRaySpec.nBE,
      cBlockReal (slowRaySpec.E i) (hermiteEntry6 slowRaySpec.p) 1 t u) = 0 :=
    sum_fin_zero _
  rw [complexOffDiagKernel, hE, zero_add, Fin.sum_univ_one]
  simp only [cBlockReal, cBlockKernel, Fin.sum_univ_one, CBlock.coeff, cBlockForm,
    Fintype.sum_option, yukawaEntry6, slowRay, CMode.factor, phase_zero, mul_one]
  push_cast
  norm_num
  have hy1 : PerdewSunSchurPSD.yukawaSingle (1 / 256 * t) u
      = PerdewSunSchurPSD.yukawaSingle (t / 256) u := by
    unfold PerdewSunSchurPSD.yukawaSingle
    ring_nf
  have hyp : PerdewSunSchurPSD.yukawaPair (1 / 256) (1 / 256 * t) u
      = PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u := by
    unfold PerdewSunSchurPSD.yukawaPair
    norm_num
    ring_nf
  rw [hy1, hyp]
  field_simp
  ring

/-- **Exact scaled value of the isolated block** (the identity found in round 2): with `a = 1/256`,
`t u K(t,u) = -(a² e^{-au} + (a t)² e^{-a t u}) / (4π · 2¹⁸) + (u/64) · yukawaPair a (a t) u`.
The negative contact column diverges as `u → 0⁺`, which is precisely why two-sided bounds are
unavailable and only the one-sided bounds below can hold. -/
theorem slowRay_scaled_exp_eq {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    t * u * complexOffDiagKernel slowRaySpec 1 t u
      = -(((1 / 256 : ℝ) ^ 2 * Real.exp (-(1 / 256) * u)
            + ((1 / 256 : ℝ) * t) ^ 2 * Real.exp (-((1 / 256) * t) * u))
          / (4 * Real.pi * 262144))
          + (u / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) ((1 / 256) * t) u := by
  have hdec := slowRay_kernel_decomp (u := u) ht
  have hmul : t * u * complexOffDiagKernel slowRaySpec 1 t u
      = u * (-(1 / 262144 : ℝ) * (PerdewSunSchurPSD.yukawaSingle (t / 256) u
              + PerdewSunSchurPSD.yukawaSingle (1 / 256) u)
          + (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u) := by
    rw [← hdec]
    ring
  rw [hmul]
  have hyp : PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u
      = PerdewSunSchurPSD.yukawaPair (1 / 256) ((1 / 256) * t) u := by
    unfold PerdewSunSchurPSD.yukawaPair
    norm_num
    ring_nf
  rw [hyp]
  unfold PerdewSunSchurPSD.yukawaSingle
  field_simp
  ring

/-- **One-sided scaled upper bound with the `t`-factor kept.**  For `0 < t ≤ 1`, `u > 0`:
`t u K(t,u) ≤ (1/256)² t /(256π)`.  Dropping the (negative) contact column and applying
`yukawaPair_le_scaled` to the pair column is all that is needed. -/
theorem slowRay_scaled_upper_factor {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u) :
    t * u * complexOffDiagKernel slowRaySpec 1 t u
      ≤ (1 / 256 : ℝ) ^ 2 * t / (256 * Real.pi) := by
  have hdec := slowRay_kernel_decomp (u := u) ht
  have hs1 : 0 < PerdewSunSchurPSD.yukawaSingle (t / 256) u :=
    yukawaSingle_pos (by positivity) hu
  have hs0 : 0 < PerdewSunSchurPSD.yukawaSingle (1 / 256) u :=
    yukawaSingle_pos (by norm_num) hu
  have hypb := yukawaPair_le_scaled (a := 1 / 256) (t := t) (u := u)
    (by norm_num) ht ht1 hu
  have hypb' : PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u
      ≤ (1 / 256 : ℝ) ^ 2 * t / (4 * Real.pi * u) := by
    have he : PerdewSunSchurPSD.yukawaPair (1 / 256) (1 / 256 * t) u
        = PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u := by
      unfold PerdewSunSchurPSD.yukawaPair
      norm_num
      ring_nf
    rw [← he]
    exact hypb
  have hstep : t * u * complexOffDiagKernel slowRaySpec 1 t u
      = u * (-(1 / 262144 : ℝ) * (PerdewSunSchurPSD.yukawaSingle (t / 256) u
              + PerdewSunSchurPSD.yukawaSingle (1 / 256) u)
          + (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u) := by
    rw [← hdec]
    ring
  rw [hstep]
  have hneg : -(1 / 262144 : ℝ) * (PerdewSunSchurPSD.yukawaSingle (t / 256) u
      + PerdewSunSchurPSD.yukawaSingle (1 / 256) u) ≤ 0 := by
    have : 0 < PerdewSunSchurPSD.yukawaSingle (t / 256) u
        + PerdewSunSchurPSD.yukawaSingle (1 / 256) u := by linarith
    nlinarith
  have h1 : u * (-(1 / 262144 : ℝ) * (PerdewSunSchurPSD.yukawaSingle (t / 256) u
        + PerdewSunSchurPSD.yukawaSingle (1 / 256) u)
      + (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u)
      ≤ u * ((1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u) := by
    have hm := mul_le_mul_of_nonneg_left hneg hu.le
    nlinarith [hm]
  have h2 : u * ((1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u)
      ≤ (1 / 256 : ℝ) ^ 2 * t / (256 * Real.pi) := by
    have hstep1 : (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u
        ≤ (1 / 64) * ((1 / 256 : ℝ) ^ 2 * t / (4 * Real.pi * u)) :=
      mul_le_mul_of_nonneg_left hypb' (by norm_num : (0 : ℝ) ≤ 1 / 64)
    have hstep2 : u * ((1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u)
        ≤ u * ((1 / 64) * ((1 / 256 : ℝ) ^ 2 * t / (4 * Real.pi * u))) :=
      mul_le_mul_of_nonneg_left hstep1 hu.le
    refine hstep2.trans ?_
    field_simp
    norm_num
  linarith

/-- **One-sided scaled upper bound** of the isolated block. -/
theorem slowRay_scaled_upper {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u) :
    t * u * complexOffDiagKernel slowRaySpec 1 t u
      ≤ (1 / 256 : ℝ) ^ 2 / (256 * Real.pi) := by
  refine (slowRay_scaled_upper_factor ht ht1 hu).trans ?_
  have hfac : (1 / 256 : ℝ) ^ 2 * t / (256 * Real.pi)
      = (1 / 256 : ℝ) ^ 2 / (256 * Real.pi) * t := by ring
  rw [hfac]
  exact mul_le_of_le_one_right (by positivity) ht1

/-- Rational corollary: `t u K(t,u) ≤ 10⁻⁶` (using `π > 3`, `(1/256)²/(256·3) = 1/50331648`). -/
theorem slowRay_scaled_upper_rat {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u) :
    t * u * complexOffDiagKernel slowRaySpec 1 t u ≤ (1 / 1000000 : ℝ) := by
  refine (slowRay_scaled_upper ht ht1 hu).trans ?_
  have h1 : (1 / 256 : ℝ) ^ 2 / (256 * Real.pi) ≤ (1 / 256 : ℝ) ^ 2 / (256 * 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
  exact h1.trans (by norm_num)

/-- **One-sided tail decay `K(t,u) ≤ 10⁻⁶/u`**, the hypothesis consumed by the tail-slab
certificate for `slowRaySpec` (valid for every `t ∈ (0,1]`, `u > 0`). -/
theorem slowRay_tail_upper {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u) :
    complexOffDiagKernel slowRaySpec 1 t u ≤ (1 / 1000000 : ℝ) / u := by
  have hfac := slowRay_scaled_upper_factor ht ht1 hu
  have h1 : u * complexOffDiagKernel slowRaySpec 1 t u
      ≤ (1 / 256 : ℝ) ^ 2 / (256 * Real.pi) := by
    have hrew : t * u * complexOffDiagKernel slowRaySpec 1 t u
        = t * (u * complexOffDiagKernel slowRaySpec 1 t u) := by ring
    rw [hrew] at hfac
    have h2 : (1 / 256 : ℝ) ^ 2 * t / (256 * Real.pi)
        = t * ((1 / 256 : ℝ) ^ 2 / (256 * Real.pi)) := by ring
    rw [h2] at hfac
    exact le_of_mul_le_mul_left hfac ht
  have h2 : complexOffDiagKernel slowRaySpec 1 t u
      ≤ ((1 / 256 : ℝ) ^ 2 / (256 * Real.pi)) / u := by
    rw [le_div_iff₀ hu, mul_comm]
    exact h1
  refine h2.trans ?_
  have h3 : (1 / 256 : ℝ) ^ 2 / (256 * Real.pi) ≤ (1 / 1000000 : ℝ) := by
    have h1' : (1 / 256 : ℝ) ^ 2 / (256 * Real.pi) ≤ (1 / 256 : ℝ) ^ 2 / (256 * 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
    exact h1'.trans (by norm_num)
  exact div_le_div_of_nonneg_right h3 hu.le

/-- **The contact column absorbs every faster-decaying positive term.**  If `a < b`, `0 ≤ C` and
`C e^{-(b-a)U} ≤ a²/(4π·2¹⁸)` at the cutoff `U > 0`, then for all `u ≥ U`
`C e^{-bu} ≤ (a²/(4π·2¹⁸)) e^{-au}`: the negative contact term of `slowRaySpec` dominates. -/
theorem slowRay_contact_absorbs {a b C U : ℝ} (_ha : 0 < a) (hab : a < b) (hC : 0 ≤ C)
    (_hU : 0 < U) (hbud : C * Real.exp (-(b - a) * U) ≤ a ^ 2 / (4 * Real.pi * 262144)) :
    ∀ u : ℝ, U ≤ u →
      C * Real.exp (-(b * u)) ≤ a ^ 2 / (4 * Real.pi * 262144) * Real.exp (-(a * u)) := by
  intro u hu
  have hd : 0 < b - a := by linarith
  have hsplit : Real.exp (-(b * u)) = Real.exp (-(a * u)) * Real.exp (-(b - a) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmono : Real.exp (-(b - a) * u) ≤ Real.exp (-(b - a) * U) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  rw [hsplit]
  have hk : C * Real.exp (-(b - a) * u) ≤ a ^ 2 / (4 * Real.pi * 262144) :=
    (mul_le_mul_of_nonneg_left hmono hC).trans hbud
  calc C * (Real.exp (-(a * u)) * Real.exp (-(b - a) * u))
      = (C * Real.exp (-(b - a) * u)) * Real.exp (-(a * u)) := by ring
    _ ≤ a ^ 2 / (4 * Real.pi * 262144) * Real.exp (-(a * u)) :=
        mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le

end PerdewSunSchurPSD6
