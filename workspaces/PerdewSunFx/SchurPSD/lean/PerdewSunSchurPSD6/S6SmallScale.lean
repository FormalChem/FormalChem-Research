import PerdewSunSchurPSD6.S6Laguerre
import PerdewSunSchurPSD6.S6ComplexGram
import PerdewSunSchurPSD6.S6SlowRay
import PerdewSunSchurPSD6.S6TailSlab

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset
open scoped BigOperators

namespace PerdewSunSchurPSD6

/-! ## Small-scale strip `(0, t₀] × (0, U_slab]`

**There is no `-B/u` pole cancellation on the small-scale strip.**  The frozen Mellin kernel
`mellinOffDiagKernel s 1` has no `1/(2u)` singularity that a shifted kernel could cancel: by the
identity theorem the presumed cancellation at `z = iπ/2` would force the frozen kernel to vanish
identically.

The correct mechanism is *profile absorption* of the **one-sided** scaled bound, exactly as in
`stage5_track_5a_push/verify_m1_laguerre.cpp:567-569, 906-915`:

`2 t³ (1/(2u) + K(t,u) - (α/2)(1+t))  ≤  h(u)/u + t⁶ h(tu)/u`,

where `h ≥ h_min ≥ 0` is the profile and the kernel only has to obey the single one-sided budget

`t u K(t,u) ≤ boundM`,  `t₀³ + 2 t₀² boundM ≤ h_min`.

There is **no** lower bound `h_min ≥ 1/2` and **no** two-sided `|K|` hypothesis: the isolated
slowest-ray block has a negative contact column that diverges as `u → 0⁺` (see
`S6SlowRay.slowRay_kernel_decomp`), so a two-sided bound is unprovable, and the old
`h_min ≥ 1/2` conjunct forced `C ≥ 2.768`, excluding the illustrative parameter `α = 1.09229` below.  With the
scaled budget above the strip only contributes the genuinely small quantity
`4π (U_slab²/2 · h_min)` to the ledger (`stage6_profile_cost`).

The rational data below is purely arithmetic, so `SmallScaleOK` is decidable and contains no
circular hypothesis. -/

/-- Rational small-scale certificate data: no Coulomb pole, only the one-sided scaled bound. -/
structure SmallScaleData where
  /-- Inner temporal threshold `t₀ ≤ 1`. -/
  t0 : ℚ
  /-- Radial cutoff `U_slab`. -/
  Uslab : ℚ
  /-- Damping `α` of the residual. -/
  alpha : ℚ
  /-- Rational lower bound `h_min ≥ 0` of the profile `h`. -/
  hmin : ℚ
  /-- One-sided upper bound on the scaled kernel `t u K(t,u) ≤ boundM`. -/
  boundM : ℚ
  deriving DecidableEq, Repr

/-- The explicit, decidable small-scale condition: one-sided, with the exact C++ budget
`t₀³ + 2 t₀² boundM ≤ h_min`. -/
@[reducible] def SmallScaleOK (d : SmallScaleData) : Prop :=
  0 < d.t0 ∧ d.t0 ≤ 1 ∧ 0 < d.Uslab ∧ 0 < d.alpha ∧ 0 ≤ d.hmin ∧ 0 ≤ d.boundM ∧
    d.t0 ^ 3 + 2 * d.t0 ^ 2 * d.boundM ≤ d.hmin

instance (d : SmallScaleData) : Decidable (SmallScaleOK d) := by
  unfold SmallScaleOK
  infer_instance

theorem smallOK_t0_pos {d : SmallScaleData} (h : SmallScaleOK d) : (0 : ℚ) < d.t0 := h.1

theorem smallOK_t0_le_one {d : SmallScaleData} (h : SmallScaleOK d) : d.t0 ≤ 1 := h.2.1

theorem smallOK_Uslab_pos {d : SmallScaleData} (h : SmallScaleOK d) : (0 : ℚ) < d.Uslab :=
  h.2.2.1

theorem smallOK_alpha_pos {d : SmallScaleData} (h : SmallScaleOK d) : (0 : ℚ) < d.alpha :=
  h.2.2.2.1

theorem smallOK_hmin_nonneg {d : SmallScaleData} (h : SmallScaleOK d) : 0 ≤ d.hmin :=
  h.2.2.2.2.1

theorem smallOK_boundM_nonneg {d : SmallScaleData} (h : SmallScaleOK d) : 0 ≤ d.boundM :=
  h.2.2.2.2.2.1

/-- The exact C++ small-scale budget `t₀³ + 2 t₀² boundM ≤ h_min` in real arithmetic. -/
theorem smallOK_budget {d : SmallScaleData} (h : SmallScaleOK d) :
    (d.t0 : ℝ) ^ 3 + 2 * (d.t0 : ℝ) ^ 2 * (d.boundM : ℝ) ≤ (d.hmin : ℝ) := by
  have hb := h.2.2.2.2.2.2
  have hcast : ((d.t0 ^ 3 + 2 * d.t0 ^ 2 * d.boundM : ℚ) : ℝ) ≤ ((d.hmin : ℚ) : ℝ) := by
    exact_mod_cast hb
  push_cast at hcast
  exact hcast

/-- Residual of the small-scale strip: `2t³ (1/(2u) + K(t,u) - (α/2)(1+t))`.  Identical to the
tail residual, and free of any `-B/u` pole. -/
def smallScaleResidual (α : ℝ) (K : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  2 * t ^ 3 * (1 / (2 * u) + K t u - α / 2 * (1 + t))

theorem smallScaleResidual_eq_tailResidual (α : ℝ) (K : ℝ → ℝ → ℝ) (t u : ℝ) :
    smallScaleResidual α K t u = tailResidual α K t u := rfl

/-- AM–GM on the small-scale strip: `t³ ≤ (1 + t⁶)/2`, because `(1 - t³)² ≥ 0`. -/
theorem cube_le_half_one_add_sixth {t : ℝ} (ht : 0 ≤ t) : t ^ 3 ≤ (1 + t ^ 6) / 2 := by
  have ht3 : (0 : ℝ) ≤ t ^ 3 := pow_nonneg ht 3
  nlinarith [sq_nonneg (1 - t ^ 3), ht3]

/-- The profile absorption inequality, kernel-free part: for `t ∈ (0, 1]` and `u > 0` with
`K ≤ α/2`, the pole `1/(2u)` plus the smooth term is absorbed by `h_min (1 + t⁶)/u`.  Kept as the
AM–GM route to the same absorption (the certificate itself uses the sharper scaled budget of
`smallScale_profile_sound`). -/
theorem smallScale_smooth_le {α Ks hmin t u : ℝ} (ht0 : 0 < t) (_ht1 : t ≤ 1) (hu : 0 < u)
    (hα : 0 < α) (hK : Ks ≤ α / 2) (hmin0 : (1 / 2 : ℝ) ≤ hmin) :
    2 * t ^ 3 * (1 / (2 * u) + Ks - α / 2 * (1 + t)) ≤ hmin / u + t ^ 6 * hmin / u := by
  have ht3 : (0 : ℝ) < t ^ 3 := by positivity
  have hsmooth : 2 * t ^ 3 * (Ks - α / 2 * (1 + t)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have : α / 2 ≤ α / 2 * (1 + t) := by nlinarith
    linarith
  have hkey : 2 * t ^ 3 * (1 / (2 * u)) = t ^ 3 / u := by
    field_simp
  have ham : t ^ 3 / u ≤ (1 + t ^ 6) / (2 * u) := by
    rw [div_le_div_iff₀ hu (by positivity : (0 : ℝ) < 2 * u)]
    nlinarith [cube_le_half_one_add_sixth ht0.le]
  have hhalf : (1 + t ^ 6) / (2 * u) ≤ hmin / u + t ^ 6 * hmin / u := by
    have h1 : (1 + t ^ 6) / (2 * u) ≤ hmin * (1 + t ^ 6) / u := by
      have hA : (1 + t ^ 6) / (2 * u) = ((1 + t ^ 6) / 2) / u := by field_simp
      rw [hA, div_le_div_iff_of_pos_right hu]
      have ht6 : (0 : ℝ) ≤ t ^ 6 := by positivity
      nlinarith
    have h2 : hmin * (1 + t ^ 6) / u = hmin / u + t ^ 6 * hmin / u := by
      field_simp
    linarith [h1, h2.le]
  have hexp : 2 * t ^ 3 * (1 / (2 * u) + Ks - α / 2 * (1 + t))
      = 2 * t ^ 3 * (1 / (2 * u)) + 2 * t ^ 3 * (Ks - α / 2 * (1 + t)) := by
    ring
  rw [hexp, hkey]
  linarith

/-- **Small-scale profile absorption (one-sided, no circular hypothesis).**  On
`(0, t₀] × (0, U_slab]`, with `0 ≤ h`, `h ≥ h_min ≥ 0` and the one-sided scaled bound
`t u K(t,u) ≤ boundM` together with the exact C++ budget `t₀³ + 2 t₀² boundM ≤ h_min`, the
residual is absorbed by the profile:

`2 t³ (1/(2u) + K(t,u) - (α/2)(1+t)) ≤ h(u)/u + t⁶ h(tu)/u`. -/
theorem smallScale_profile_sound (d : SmallScaleData) (hOK : SmallScaleOK d) (K : ℝ → ℝ → ℝ)
    (h : ℝ → ℝ)
    (hK : ∀ t u : ℝ, 0 < t → t ≤ (d.t0 : ℝ) → 0 < u → u ≤ (d.Uslab : ℝ) →
      t * u * K t u ≤ (d.boundM : ℝ))
    (_hh0 : ∀ u : ℝ, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (d.Uslab : ℝ) → (d.hmin : ℝ) ≤ h u) :
    ∀ t u : ℝ, 0 < t → t ≤ (d.t0 : ℝ) → 0 < u → u ≤ (d.Uslab : ℝ) →
      smallScaleResidual (d.alpha : ℝ) K t u ≤ h u / u + t ^ 6 * h (t * u) / u := by
  have ht0pos : (0 : ℝ) < (d.t0 : ℝ) := by exact_mod_cast smallOK_t0_pos hOK
  have ht0le : (d.t0 : ℝ) ≤ 1 := by exact_mod_cast smallOK_t0_le_one hOK
  have hbM : (0 : ℝ) ≤ (d.boundM : ℝ) := by exact_mod_cast smallOK_boundM_nonneg hOK
  have ha : (0 : ℝ) < (d.alpha : ℝ) := by exact_mod_cast smallOK_alpha_pos hOK
  have hbudget := smallOK_budget hOK
  intro t u ht htu hu huU
  have htu' := hK t u ht htu hu huU
  have htuU : t * u ≤ (d.Uslab : ℝ) := by nlinarith [ht.le, htu, ht0le, huU]
  have htu0 : 0 < t * u := mul_pos ht hu
  have hlower := hprof (t * u) htu0 htuU
  have hupper := hprof u hu huU
  have ht6 : (0 : ℝ) ≤ t ^ 6 := by positivity
  have hpoly : t ^ 3 + 2 * t ^ 2 * (d.boundM : ℝ) ≤ (d.hmin : ℝ) := by
    have h1 : t ^ 3 ≤ (d.t0 : ℝ) ^ 3 := pow_le_pow_left₀ ht.le htu 3
    have h2 : t ^ 2 ≤ (d.t0 : ℝ) ^ 2 := pow_le_pow_left₀ ht.le htu 2
    have h3 : t ^ 2 * (d.boundM : ℝ) ≤ (d.t0 : ℝ) ^ 2 * (d.boundM : ℝ) :=
      mul_le_mul_of_nonneg_right h2 hbM
    nlinarith
  have hkey : u * smallScaleResidual (d.alpha : ℝ) K t u ≤ h u + t ^ 6 * h (t * u) := by
    have hexp : u * smallScaleResidual (d.alpha : ℝ) K t u
        = t ^ 3 + 2 * t ^ 2 * (t * u * K t u) - (d.alpha : ℝ) * t ^ 3 * (1 + t) * u := by
      unfold smallScaleResidual
      field_simp
    rw [hexp]
    have hneg : 0 ≤ (d.alpha : ℝ) * t ^ 3 * (1 + t) * u := by positivity
    have hb1 : 2 * t ^ 2 * (t * u * K t u) ≤ 2 * t ^ 2 * (d.boundM : ℝ) :=
      mul_le_mul_of_nonneg_left htu' (by positivity)
    have hrhs : (d.hmin : ℝ) ≤ h u + t ^ 6 * h (t * u) := by
      have h6 : 0 ≤ t ^ 6 * h (t * u) := mul_nonneg ht6 (_hh0 (t * u))
      linarith
    linarith
  have hdiv : u * smallScaleResidual (d.alpha : ℝ) K t u
      ≤ u * (h u / u + t ^ 6 * h (t * u) / u) := by
    have hrew : u * (h u / u + t ^ 6 * h (t * u) / u) = h u + t ^ 6 * h (t * u) := by
      field_simp
    rw [hrew]
    exact hkey
  exact (mul_le_mul_iff_of_pos_left hu).mp hdiv

/-- **The kernel obligation of the small-scale strip, bound directly to the certificate `cs`**:
on `(0, t₀] × (0, U_slab]` the scaled frozen kernel obeys the single one-sided budget
`t u K(t,u) ≤ boundM`.  This is the hypothesis that `smallScale_sound` consumes; binding it to `cs`
means the strip obligation is a property of the certificate, not of a chosen kernel function. -/
def SmallScaleKernelOK (d : SmallScaleData) (cs : ComplexCertSpec) : Prop :=
  ∀ t u : ℝ, 0 < t → t ≤ (d.t0 : ℝ) → 0 < u → u ≤ (d.Uslab : ℝ) →
    t * u * complexOffDiagKernel cs 1 t u ≤ (d.boundM : ℝ)

/-- **Small-scale closure for a certificate.**  The admissibility of the strip data together with
the one-sided scaled kernel obligation of `cs` absorbs the residual into the profile:
`2 t³ (1/(2u) + K(1,t,u) - (α/2)(1+t)) ≤ h(u)/u + t⁶ h(tu)/u` on the whole strip. -/
theorem smallScale_cs_sound (d : SmallScaleData) (hOK : SmallScaleOK d) (cs : ComplexCertSpec)
    (hK : SmallScaleKernelOK d cs) (h : ℝ → ℝ) (hh0 : ∀ u : ℝ, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (d.Uslab : ℝ) → (d.hmin : ℝ) ≤ h u) :
    ∀ t u : ℝ, 0 < t → t ≤ (d.t0 : ℝ) → 0 < u → u ≤ (d.Uslab : ℝ) →
      smallScaleResidual (d.alpha : ℝ) (fun t u => complexOffDiagKernel cs 1 t u) t u
        ≤ h u / u + t ^ 6 * h (t * u) / u :=
  smallScale_profile_sound d hOK (fun t u => complexOffDiagKernel cs 1 t u) h hK hh0 hprof

/-! ## Laguerre growth on a strip -/
/-- Ratio form of a power of a scale ratio. -/
theorem ratio_pow_le_one {s p : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hsp : s ≤ p) (k : ℕ) :
    (s / p) ^ k ≤ 1 := by
  have h1 : s / p ≤ 1 := (div_le_one hp).mpr hsp
  exact pow_le_one₀ (div_nonneg hs hp.le) h1

/-- The Laguerre factor grows at most like `lagAbs d · max 1 (x ^ d)` on the nonnegative axis. -/
theorem lag_eval_abs_le_univ (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(lag d).eval x| ≤ lagAbs d * max 1 (x ^ d) := by
  rcases le_total x 1 with h | h
  · have h1 : |(lag d).eval x| ≤ lagAbs d := lag_eval_abs_le d (by rwa [abs_of_nonneg hx])
    have h2 : max 1 (x ^ d) = 1 := max_eq_left (pow_le_one₀ hx h)
    rw [h2, mul_one]
    exact h1
  · have h1 : |(lag d).eval x| ≤ lagAbs d * x ^ d := lag_eval_abs_le_mul d h
    have h2 : x ^ d ≤ max 1 (x ^ d) := le_max_right _ _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (lagAbs_nonneg d))

/-- The large-argument decay regime `x ≥ 2d + 1` via `lagAbs_decay`, upgraded to a strip bound. -/
theorem lag_eval_abs_decay_le_box (d : ℕ) {x X : ℝ} (hx : (2 * d + 1 : ℝ) ≤ x) (hxX : x ≤ X) :
    |(lag d).eval x| ≤ lagAbs d * X ^ d :=
  (lagAbs_decay d hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hxX d) (lagAbs_nonneg d))

/-- Strip bound for a Laguerre value at the product scale `x ≤ X`. -/
theorem lag_eval_abs_le_box (d : ℕ) {x X : ℝ} (hx : 0 ≤ x) (hX : 0 < X) (hxX : x ≤ X) :
    |(lag d).eval x| ≤ lagAbs d * max 1 (X ^ d) := by
  refine (lag_eval_abs_le_univ d hx).trans ?_
  have hr : (x / X) ^ d ≤ 1 := ratio_pow_le_one hX hx hxX d
  have hpow : X ^ d * (x / X) ^ d = x ^ d := by
    have h1 : X ^ d * X⁻¹ ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hX), one_pow]
    rw [div_eq_mul_inv, mul_pow]
    rw [show X ^ d * (x ^ d * X⁻¹ ^ d) = x ^ d * (X ^ d * X⁻¹ ^ d) by ring]
    rw [h1, mul_one]
  have hstep : x ^ d ≤ X ^ d := by
    rw [← hpow]
    exact mul_le_of_le_one_right (pow_nonneg hX.le d) hr
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hstep) (lagAbs_nonneg d)

/-- Degree-12 Laguerre form of the residual kernel at the product scale. -/
def ssLagForm (coef : ℕ → ℝ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range 13, coef k * (lag k).eval x

/-- Strip bound for the degree-12 Laguerre form. -/
theorem ssLagForm_abs_le (coef cd : ℕ → ℝ) (hcoef : ∀ k, |coef k| ≤ cd k) (hcd : ∀ k, 0 ≤ cd k)
    {x X : ℝ} (hx : 0 ≤ x) (hX : 0 < X) (hxX : x ≤ X) :
    |ssLagForm coef x| ≤ ∑ k ∈ Finset.range 13, cd k * (lagAbs k * max 1 (X ^ k)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hcoef k) (lag_eval_abs_le_box k hx hX hxX) (abs_nonneg _) (hcd k)

/-- Rational-budget shape of the Laguerre strip bound used by `SmallScaleOK`. -/
def ssPolyW (cd : ℕ → ℝ) (X : ℝ) : ℝ := ∑ k ∈ Finset.range 13, cd k * (lagAbs k * max 1 (X ^ k))

/-- The exponential-decay bound of the Laguerre majorant (`S6Laguerre`), consumed at the product
scale: past the crossover `2d + 1` the strip bound is the decaying one. -/
theorem ssLagForm_decay_antitone_witness (d : ℕ) :
    AntitoneOn (fun x => lagAbsPoly d x * Real.exp (-x)) (Set.Ici (2 * (d : ℝ) + 1)) :=
  lagAbsPoly_exp_antitoneOn d

/-! ## Yukawa contribution -/

/-- The Yukawa profile is nonnegative (unit heat-kernel mass). -/
theorem ssYukawa_nonneg (z : ℝ) : 0 ≤ PerdewSunSchurPSD.yukawaPhi z :=
  (PerdewSunSchurPSD.yukawaPhi_pos z).le

/-- The Yukawa term is absorbed by its value at `1 / U`, by antitonicity on `[0, ∞)`. -/
theorem ssYukawa_abs_le {κ U u yk : ℝ} (hκ : 0 ≤ κ) (hu : 0 < u) (huU : u ≤ U) (hU : 0 < U)
    (hyk : PerdewSunSchurPSD.yukawaPhi (1 / U) ≤ yk) :
    |κ * PerdewSunSchurPSD.yukawaPhi (1 / u)| ≤ κ * yk := by
  have hpos : 0 ≤ PerdewSunSchurPSD.yukawaPhi (1 / u) := ssYukawa_nonneg _
  have hmono : PerdewSunSchurPSD.yukawaPhi (1 / u) ≤ PerdewSunSchurPSD.yukawaPhi (1 / U) :=
    yukawaPhi_antitoneOn (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
      (one_div_le_one_div_of_le hu huU)
  rw [abs_of_nonneg (mul_nonneg hκ hpos)]
  exact mul_le_mul_of_nonneg_left (hmono.trans hyk) hκ

/-! ## Concrete model kernel -/

/-- Small-scale smooth part: degree-12 Laguerre form plus the weighted Yukawa profile. -/
def ssModelS (coef : ℕ → ℝ) (κ : ℝ) (t u : ℝ) : ℝ :=
  ssLagForm coef (t * u) + κ * PerdewSunSchurPSD.yukawaPhi (1 / u)

/-- Strip bound for the concrete model smooth part. -/
theorem ssModelS_abs_le (coef cd : ℕ → ℝ) {κ U yk X t u : ℝ} (hcoef : ∀ k, |coef k| ≤ cd k)
    (hcd : ∀ k, 0 ≤ cd k) (hκ : 0 ≤ κ) (ht : 0 ≤ t * u) (hX : 0 < X) (hxX : t * u ≤ X)
    (hu : 0 < u) (huU : u ≤ U) (hU : 0 < U) (hyk : PerdewSunSchurPSD.yukawaPhi (1 / U) ≤ yk) :
    |ssModelS coef κ t u| ≤ ssPolyW cd X + κ * yk := by
  have h1 := ssLagForm_abs_le coef cd hcoef hcd ht hX hxX
  have h2 := ssYukawa_abs_le hκ hu huU hU hyk
  unfold ssModelS ssPolyW
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The rational-budget shape of the concrete model: strip bound of the Laguerre form plus the
weighted Yukawa contribution. -/
def ssModelBound (cd : ℕ → ℝ) (X κ yk : ℝ) : ℝ := ssPolyW cd X + κ * yk

/-- The concrete model bound is nonnegative under nonnegative coefficient bounds. -/
theorem ssModelBound_nonneg {cd : ℕ → ℝ} {X κ yk : ℝ} (hcd : ∀ k, 0 ≤ cd k) (hκ : 0 ≤ κ)
    (hyk0 : 0 ≤ yk) : 0 ≤ ssModelBound cd X κ yk := by
  unfold ssModelBound ssPolyW
  refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) (mul_nonneg hκ hyk0)
  exact mul_nonneg (hcd k)
    (mul_nonneg (lagAbs_nonneg k) (le_trans zero_le_one (le_max_left _ _)))

/-- **One-sided scaled bound for the concrete model kernel.**  With rational coefficient bounds and
a rational Yukawa budget, the model obeys `t u K(t,u) ≤ boundM` on the whole strip as soon as
`U_slab · (polyW + κ yk) ≤ boundM`, exactly the C++ scaled budget. -/
theorem ssModel_scaled_le (d : SmallScaleData) (hOK : SmallScaleOK d) (coef cd : ℕ → ℝ)
    (κ yk : ℝ) (hcoef : ∀ k, |coef k| ≤ cd k) (hcd : ∀ k, 0 ≤ cd k) (hκ : 0 ≤ κ)
    (hyk : PerdewSunSchurPSD.yukawaPhi (1 / (d.Uslab : ℝ)) ≤ yk)
    (hbudget : (d.Uslab : ℝ)
        * ssModelBound cd ((d.t0 : ℝ) * (d.Uslab : ℝ)) κ yk ≤ (d.boundM : ℝ)) :
    ∀ t u : ℝ, 0 < t → t ≤ (d.t0 : ℝ) → 0 < u → u ≤ (d.Uslab : ℝ) →
      t * u * ssModelS coef κ t u ≤ (d.boundM : ℝ) := by
  have ht0' : (0 : ℝ) < (d.t0 : ℝ) := by exact_mod_cast smallOK_t0_pos hOK
  have ht0le : (d.t0 : ℝ) ≤ 1 := by exact_mod_cast smallOK_t0_le_one hOK
  have hU0' : (0 : ℝ) < (d.Uslab : ℝ) := by exact_mod_cast smallOK_Uslab_pos hOK
  have hX : (0 : ℝ) < (d.t0 : ℝ) * (d.Uslab : ℝ) := mul_pos ht0' hU0'
  have hyk0 : 0 ≤ yk := (ssYukawa_nonneg _).trans hyk
  have hB : 0 ≤ ssModelBound cd ((d.t0 : ℝ) * (d.Uslab : ℝ)) κ yk :=
    ssModelBound_nonneg hcd hκ hyk0
  intro t u ht htu hu huU
  have hxX : t * u ≤ (d.t0 : ℝ) * (d.Uslab : ℝ) :=
    mul_le_mul htu huU hu.le ht0'.le
  have hx := ssModelS_abs_le coef cd hcoef hcd hκ (mul_pos ht hu).le hX hxX hu huU hU0' hyk
  have hKle : ssModelS coef κ t u ≤ ssModelBound cd ((d.t0 : ℝ) * (d.Uslab : ℝ)) κ yk :=
    (abs_le.mp hx).2
  have htu1 : t * u ≤ (d.Uslab : ℝ) := by nlinarith [ht.le, htu, ht0le, huU]
  calc t * u * ssModelS coef κ t u
      ≤ t * u * ssModelBound cd ((d.t0 : ℝ) * (d.Uslab : ℝ)) κ yk :=
        mul_le_mul_of_nonneg_left hKle (mul_pos ht hu).le
    _ ≤ (d.Uslab : ℝ) * ssModelBound cd ((d.t0 : ℝ) * (d.Uslab : ℝ)) κ yk :=
        mul_le_mul_of_nonneg_right htu1 hB
    _ ≤ (d.boundM : ℝ) := hbudget

/-- **Small-scale closure for the concrete model kernel.**  With rational coefficient bounds, a
rational Yukawa budget and the exact scaled threshold, the concrete model is absorbed by the profile
on the whole small-scale strip. -/
theorem ssModel_profile_sound (d : SmallScaleData) (hOK : SmallScaleOK d) (coef cd : ℕ → ℝ)
    (κ yk : ℝ) (hcoef : ∀ k, |coef k| ≤ cd k) (hcd : ∀ k, 0 ≤ cd k) (hκ : 0 ≤ κ)
    (hyk : PerdewSunSchurPSD.yukawaPhi (1 / (d.Uslab : ℝ)) ≤ yk)
    (hbudget : (d.Uslab : ℝ)
        * ssModelBound cd ((d.t0 : ℝ) * (d.Uslab : ℝ)) κ yk ≤ (d.boundM : ℝ))
    (h : ℝ → ℝ) (hh0 : ∀ u : ℝ, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (d.Uslab : ℝ) → (d.hmin : ℝ) ≤ h u) :
    ∀ t u : ℝ, 0 < t → t ≤ (d.t0 : ℝ) → 0 < u → u ≤ (d.Uslab : ℝ) →
      smallScaleResidual (d.alpha : ℝ) (ssModelS coef κ) t u ≤ h u / u + t ^ 6 * h (t * u) / u :=
  smallScale_profile_sound d hOK (ssModelS coef κ) h
    (ssModel_scaled_le d hOK coef cd κ yk hcoef hcd hκ hyk hbudget) hh0 hprof

/-! ## Concrete feasibility witnesses

The one-sided formulation is **strictly weaker** than the old two-sided one and, crucially, no
longer forces a large `C`.  The strip data below is an illustrative parameter record, distinct
from the actual 66-block certificate (`α ≈ 0.72783339`, `h_min = 2⁻⁴⁸`).  Checked by the kernel. -/

/-- Illustrative strip data: `α = 1.09229`, `t₀ = 2⁻²¹`, `U_slab = 768`, `boundM = 10`,
`h_min = 2⁻³⁵`; a parameter record only, not the actual 66-block certificate. -/
def stage6SmallScale : SmallScaleData :=
  { t0 := 1 / 2 ^ 21, Uslab := 768, alpha := 109229 / 100000, hmin := 1 / 2 ^ 35, boundM := 10 }

/-- The Stage 6 small-scale data is admissible (`decide +kernel`). -/
theorem stage6_smallScale_feasible : SmallScaleOK stage6SmallScale := by decide +kernel

/-- The profile cost of the Stage 6 strip is below `10⁻³`: with `α = 1.09229` the ledger total is
`α + 4π (U_slab²/2 · h_min) < 1.0923 + 0.0002 < 1.0933`, far below the `2.768` forced by the old
two-sided interface. -/
theorem stage6_profile_cost :
    4 * Real.pi * ((768 : ℝ) ^ 2 / 2 * (1 / 2 ^ 35)) < 1 / 1000 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpos : (0 : ℝ) < (768 : ℝ) ^ 2 / 2 * (1 / 2 ^ 35) := by norm_num
  have h2 : Real.pi * ((768 : ℝ) ^ 2 / 2 * (1 / 2 ^ 35))
      < 4 * ((768 : ℝ) ^ 2 / 2 * (1 / 2 ^ 35)) := mul_lt_mul_of_pos_right hpi hpos
  have h3 : 4 * (4 * ((768 : ℝ) ^ 2 / 2 * (1 / 2 ^ 35))) < 1 / 1000 := by norm_num
  have h4 : 4 * Real.pi * ((768 : ℝ) ^ 2 / 2 * (1 / 2 ^ 35))
      = 4 * (Real.pi * ((768 : ℝ) ^ 2 / 2 * (1 / 2 ^ 35))) := by ring
  rw [h4]
  nlinarith

/-- Micro witness: `t₀ = 1/2`, `U_slab = 1`, `α = 1`, `h_min = 1/2`, `boundM = 0`. -/
def microSmall : SmallScaleData :=
  { t0 := 1 / 2, Uslab := 1, alpha := 1, hmin := 1 / 2, boundM := 0 }

theorem microSmall_ok : SmallScaleOK microSmall := by decide +kernel

/-- Slowest-ray witness: `t₀ = 1/16`, `U_slab = 1`, `α = 2`, `h_min = 10⁻³`,
`boundM = 10⁻⁶` (the one-sided bound of `S6SlowRay.slowRay_scaled_upper_rat`). -/
def slowRaySmall : SmallScaleData :=
  { t0 := 1 / 16, Uslab := 1, alpha := 2, hmin := 1 / 1000, boundM := 1 / 1000000 }

theorem slowRaySmall_ok : SmallScaleOK slowRaySmall := by decide +kernel

/-- The micro strip discharges the obligation of the empty certificate: the frozen kernel of
`zeroComplexSpec` vanishes identically, so `boundM = 0` suffices. -/
theorem zeroComplexSpec_microSmall_kernelOK : SmallScaleKernelOK microSmall zeroComplexSpec := by
  intro t u _ _ _ _
  rw [complexOffDiagKernel_zero]
  norm_num [microSmall]

/-- The slowest-ray strip discharges the obligation of `slowRaySpec` with `boundM = 10⁻⁶`: this is
exactly the one-sided scaled upper bound `slowRay_scaled_upper_rat`, whose `t ≤ 1` hypothesis is
implied by `t ≤ t₀ = 1/16`. -/
theorem slowRaySpec_slowRaySmall_kernelOK : SmallScaleKernelOK slowRaySmall slowRaySpec := by
  intro t u ht ht0 hu _
  have ht1 : t ≤ 1 := le_trans ht0 (by norm_num [slowRaySmall])
  have h := slowRay_scaled_upper_rat ht ht1 hu
  have hb : (((slowRaySmall.boundM : ℚ)) : ℝ) = (1 / 1000000 : ℝ) := by norm_num [slowRaySmall]
  rw [hb]
  exact h

/-! ## Consistency with the frozen residual -/

/-- The frozen Stage 5 residual is exactly the small-scale residual of the frozen Mellin
off-diagonal kernel: no pole shift is involved. -/
theorem residual_eq_smallScale (s : PerdewSunSchurPSD.MellinCertSpec) (α t u : ℝ) :
    residual s α t u =
      smallScaleResidual α (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel s 1 t u) t u := by
  unfold residual smallScaleResidual
  ring

end PerdewSunSchurPSD6
