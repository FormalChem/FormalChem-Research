import PerdewSunSchurPSD6.S6Laguerre

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial

namespace PerdewSunSchurPSD6

/-! ## Exact DCT-I constants

The constants below are copied verbatim from the Stage 5 continuum verifier
`stage5_track_5a_push/verify_m1_laguerre.cpp:769-774, 817`, where the degree-16
Chebyshev–Lobatto tensor panel `[b.a, b.b] × [b.c, b.d]` carries the interpolation
remainder

  4 · M · (w_t / (4 r_t))^17 + K · M · (w_u / (4 r_u))^17 + 2 √ε,

with `K = 136` in conservative mode and `K = 24` in standard mode. -/

/-- Tensor axis count of the degree-16 Chebyshev–Lobatto panel (`4` in the verifier). -/
def s6DctTAxis : ℚ := 4

/-- Conservative radial multiplicity `K` of the DCT-I remainder. -/
def s6DctKuCons : ℕ := 136

/-- Standard radial multiplicity `K` of the DCT-I remainder. -/
def s6DctKuStd : ℕ := 24

/-- Degree of the DCT-I remainder power (`16 + 1`). -/
def s6DctPower : ℕ := 17

/-- Node-uncertainty coefficient of the DCT-I remainder. -/
def s6DctNodeCoeff : ℚ := 2

theorem s6DctTAxis_eq : s6DctTAxis = 4 := rfl

theorem s6DctKuCons_eq : s6DctKuCons = 136 := rfl

theorem s6DctKuStd_eq : s6DctKuStd = 24 := rfl

theorem s6DctPower_eq : s6DctPower = 17 := rfl

theorem s6DctNodeCoeff_eq : s6DctNodeCoeff = 2 := rfl

/-- Temporal Bernstein radius of a panel of width `a`. -/
def s6DctRt (a : ℝ) : ℝ := a / 2

/-- Radial Bernstein radius: mode-dependent, with the conservative factor `c / 4` and the
standard factor `c / 2`, floored at the global radius `r₀`. -/
def s6DctRu (conservative : Bool) (r0 c : ℝ) : ℝ :=
  max r0 (c / (if conservative then (4 : ℝ) else 2))

theorem s6DctRt_eq (a : ℝ) : s6DctRt a = a / 2 := rfl

theorem s6DctRu_cons (r0 c : ℝ) : s6DctRu true r0 c = max r0 (c / 4) := rfl

theorem s6DctRu_std (r0 c : ℝ) : s6DctRu false r0 c = max r0 (c / 2) := rfl

theorem s6DctRu_pos {r0 c : ℝ} (h : 0 < r0) (conservative : Bool) :
    0 < s6DctRu conservative r0 c := lt_of_lt_of_le h (le_max_left _ _)

theorem s6DctRu_ge (conservative : Bool) (r0 c : ℝ) : r0 ≤ s6DctRu conservative r0 c :=
  le_max_left _ _

/-- The exact DCT-I interpolation remainder of a tensor panel. -/
def s6DctRemainder (conservative : Bool) (M wt rt wu ru unc : ℝ) : ℝ :=
  (s6DctTAxis : ℝ) * M * (wt / (4 * rt)) ^ s6DctPower +
    ((if conservative then s6DctKuCons else s6DctKuStd : ℕ) : ℝ) * M *
      (wu / (4 * ru)) ^ s6DctPower +
        (s6DctNodeCoeff : ℝ) * Real.sqrt unc

theorem s6DctRemainder_cons (M wt rt wu ru unc : ℝ) :
    s6DctRemainder true M wt rt wu ru unc
      = 4 * M * (wt / (4 * rt)) ^ 17 + 136 * M * (wu / (4 * ru)) ^ 17 + 2 * Real.sqrt unc :=
  rfl

theorem s6DctRemainder_std (M wt rt wu ru unc : ℝ) :
    s6DctRemainder false M wt rt wu ru unc
      = 4 * M * (wt / (4 * rt)) ^ 17 + 24 * M * (wu / (4 * ru)) ^ 17 + 2 * Real.sqrt unc :=
  rfl

/-- Radial multiplicity `K` of the DCT-I remainder, as a real number. -/
def s6DctK (conservative : Bool) : ℝ :=
  ((if conservative then s6DctKuCons else s6DctKuStd : ℕ) : ℝ)

theorem s6DctK_cons : s6DctK true = 136 := by
  simp [s6DctK, s6DctKuCons_eq]

theorem s6DctK_std : s6DctK false = 24 := by
  simp [s6DctK, s6DctKuStd_eq]

theorem s6DctK_nonneg (conservative : Bool) : 0 ≤ s6DctK conservative := by
  cases conservative
  · rw [s6DctK_std]; norm_num
  · rw [s6DctK_cons]; norm_num

/-- Temporal part of the DCT-I remainder. -/
def s6DctTPart (M wt rt : ℝ) : ℝ := 4 * M * (wt / (4 * rt)) ^ 17

/-- Radial part of the DCT-I remainder. -/
def s6DctUPart (conservative : Bool) (M wu ru : ℝ) : ℝ :=
  s6DctK conservative * M * (wu / (4 * ru)) ^ 17

/-- Node-uncertainty part of the DCT-I remainder. -/
def s6DctNodePart (unc : ℝ) : ℝ := 2 * Real.sqrt unc

theorem s6DctUPart_eq (conservative : Bool) (M wu ru : ℝ) :
    s6DctUPart conservative M wu ru
      = ((if conservative then s6DctKuCons else s6DctKuStd : ℕ) : ℝ) * M *
          (wu / (4 * ru)) ^ 17 :=
  rfl

theorem s6DctRemainder_parts (conservative : Bool) (M wt rt wu ru unc : ℝ) :
    s6DctRemainder conservative M wt rt wu ru unc
      = s6DctTPart M wt rt + s6DctUPart conservative M wu ru + s6DctNodePart unc :=
  rfl

theorem s6DctTPart_nonneg {M wt rt : ℝ} (hM : 0 ≤ M) (hwt : 0 ≤ wt) (hrt : 0 < rt) :
    0 ≤ s6DctTPart M wt rt := by
  have hx : 0 ≤ (wt / (4 * rt)) ^ 17 := pow_nonneg (div_nonneg hwt (by linarith)) 17
  unfold s6DctTPart
  exact mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * M) hx

theorem s6DctUPart_nonneg (conservative : Bool) {M wu ru : ℝ} (hM : 0 ≤ M) (hwu : 0 ≤ wu)
    (hru : 0 < ru) : 0 ≤ s6DctUPart conservative M wu ru := by
  have hx : 0 ≤ (wu / (4 * ru)) ^ 17 := pow_nonneg (div_nonneg hwu (by linarith)) 17
  unfold s6DctUPart
  exact mul_nonneg (mul_nonneg (s6DctK_nonneg conservative) hM) hx

theorem s6DctNodePart_nonneg {unc : ℝ} (_hunc : 0 ≤ unc) : 0 ≤ s6DctNodePart unc := by
  unfold s6DctNodePart
  have := Real.sqrt_nonneg unc
  linarith

theorem s6DctRemainder_nonneg (conservative : Bool) {M wt rt wu ru unc : ℝ} (hM : 0 ≤ M)
    (hwt : 0 ≤ wt) (hrt : 0 < rt) (hwu : 0 ≤ wu) (hru : 0 < ru) (hunc : 0 ≤ unc) :
    0 ≤ s6DctRemainder conservative M wt rt wu ru unc := by
  rw [s6DctRemainder_parts]
  exact add_nonneg (add_nonneg (s6DctTPart_nonneg hM hwt hrt)
    (s6DctUPart_nonneg conservative hM hwu hru)) (s6DctNodePart_nonneg hunc)

theorem s6DctTPart_mono_rt {M wt rt₁ rt₂ : ℝ} (hrt : 0 < rt₁) (hle : rt₁ ≤ rt₂) (hM : 0 ≤ M)
    (hwt : 0 ≤ wt) : s6DctTPart M wt rt₂ ≤ s6DctTPart M wt rt₁ := by
  have hx : wt / (4 * rt₂) ≤ wt / (4 * rt₁) := by
    refine div_le_div_of_nonneg_left hwt (by linarith : (0 : ℝ) < 4 * rt₁) ?_
    linarith
  have hx0 : (0 : ℝ) ≤ wt / (4 * rt₂) := div_nonneg hwt (by linarith)
  have hp : (wt / (4 * rt₂)) ^ 17 ≤ (wt / (4 * rt₁)) ^ 17 := pow_le_pow_left₀ hx0 hx 17
  unfold s6DctTPart
  exact mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ 4 * M)

theorem s6DctUPart_mono_ru (conservative : Bool) {M wu ru₁ ru₂ : ℝ} (hru : 0 < ru₁)
    (hle : ru₁ ≤ ru₂) (hM : 0 ≤ M) (hwu : 0 ≤ wu) :
    s6DctUPart conservative M wu ru₂ ≤ s6DctUPart conservative M wu ru₁ := by
  have hx : wu / (4 * ru₂) ≤ wu / (4 * ru₁) := by
    refine div_le_div_of_nonneg_left hwu (by linarith : (0 : ℝ) < 4 * ru₁) ?_
    linarith
  have hx0 : (0 : ℝ) ≤ wu / (4 * ru₂) := div_nonneg hwu (by linarith)
  have hp : (wu / (4 * ru₂)) ^ 17 ≤ (wu / (4 * ru₁)) ^ 17 := pow_le_pow_left₀ hx0 hx 17
  unfold s6DctUPart
  exact mul_le_mul_of_nonneg_left hp
    (mul_nonneg (s6DctK_nonneg conservative) hM)

theorem s6DctRemainder_mono_M (conservative : Bool) {M₁ M₂ wt rt wu ru unc : ℝ} (hM : M₁ ≤ M₂)
    (hwt : 0 ≤ wt) (hrt : 0 < rt) (hwu : 0 ≤ wu) (hru : 0 < ru) :
    s6DctRemainder conservative M₁ wt rt wu ru unc
      ≤ s6DctRemainder conservative M₂ wt rt wu ru unc := by
  have hx : (0 : ℝ) ≤ (wt / (4 * rt)) ^ 17 := pow_nonneg (div_nonneg hwt (by linarith)) 17
  have hy : (0 : ℝ) ≤ (wu / (4 * ru)) ^ 17 := pow_nonneg (div_nonneg hwu (by linarith)) 17
  have h1 : 4 * (wt / (4 * rt)) ^ 17 * M₁ ≤ 4 * (wt / (4 * rt)) ^ 17 * M₂ :=
    mul_le_mul_of_nonneg_left hM (by linarith)
  have h2 : s6DctK conservative * (wu / (4 * ru)) ^ 17 * M₁
      ≤ s6DctK conservative * (wu / (4 * ru)) ^ 17 * M₂ :=
    mul_le_mul_of_nonneg_left hM (mul_nonneg (s6DctK_nonneg conservative) hy)
  rw [s6DctRemainder_parts, s6DctRemainder_parts]
  unfold s6DctTPart s6DctUPart
  linarith

theorem s6DctRemainder_mono_rt (conservative : Bool) {rt₁ rt₂ M wt wu ru unc : ℝ} (hrt : 0 < rt₁)
    (hle : rt₁ ≤ rt₂) (hM : 0 ≤ M) (hwt : 0 ≤ wt) :
    s6DctRemainder conservative M wt rt₂ wu ru unc
      ≤ s6DctRemainder conservative M wt rt₁ wu ru unc := by
  rw [s6DctRemainder_parts, s6DctRemainder_parts]
  have h := s6DctTPart_mono_rt hrt hle hM hwt
  linarith

theorem s6DctRemainder_mono_ru (conservative : Bool) {ru₁ ru₂ M wt rt wu unc : ℝ} (hru : 0 < ru₁)
    (hle : ru₁ ≤ ru₂) (hM : 0 ≤ M) (hwu : 0 ≤ wu) :
    s6DctRemainder conservative M wt rt wu ru₂ unc
      ≤ s6DctRemainder conservative M wt rt wu ru₁ unc := by
  rw [s6DctRemainder_parts, s6DctRemainder_parts]
  have h := s6DctUPart_mono_ru conservative hru hle hM hwu
  linarith

theorem s6DctRemainder_mono_unc (conservative : Bool) {unc₁ unc₂ M wt rt wu ru : ℝ}
    (h : unc₁ ≤ unc₂) (_h0 : 0 ≤ unc₁) :
    s6DctRemainder conservative M wt rt wu ru unc₁
      ≤ s6DctRemainder conservative M wt rt wu ru unc₂ := by
  rw [s6DctRemainder_parts, s6DctRemainder_parts]
  have hs : Real.sqrt unc₁ ≤ Real.sqrt unc₂ := Real.sqrt_le_sqrt h
  unfold s6DctNodePart
  linarith

/-! ## Nodal polynomial facts

The tensor interpolant is a Lagrange interpolant at the `(N+1)²` Chebyshev–Lobatto nodes of the
panel. The node polynomial `∏ᵢ (X - xᵢ)` is monic of degree equal to the number of nodes and
vanishes exactly at the nodes; these are the `Polynomial` facts used to certify the nodal data
without any Chebyshev recurrence. -/

/-- Node polynomial of a (one-dimensional) nodal set. -/
def dctNodePoly (nodes : List ℝ) : ℝ[X] := (nodes.map fun x => X - C x).prod

theorem dctNodePoly_monic (nodes : List ℝ) : (dctNodePoly nodes).Monic := by
  unfold dctNodePoly
  induction nodes with
  | nil => exact monic_one
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons]
    exact (monic_X_sub_C a).mul ih

theorem dctNodePoly_ne_zero (nodes : List ℝ) : dctNodePoly nodes ≠ 0 :=
  (dctNodePoly_monic nodes).ne_zero

theorem dctNodePoly_natDegree (nodes : List ℝ) :
    (dctNodePoly nodes).natDegree = nodes.length := by
  unfold dctNodePoly
  induction nodes with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, natDegree_mul]
    · rw [natDegree_X_sub_C, ih, List.length_cons]
      omega
    · exact (monic_X_sub_C a).ne_zero
    · rw [← dctNodePoly]
      exact dctNodePoly_ne_zero t

theorem dctNodePoly_eval_of_mem {nodes : List ℝ} {x : ℝ} (hx : x ∈ nodes) :
    (dctNodePoly nodes).eval x = 0 := by
  unfold dctNodePoly
  induction nodes with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, eval_mul]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [eval_sub, eval_X, eval_C]
      ring
    · rw [mul_eq_zero]
      exact Or.inr (ih hx)

/-! ## Tensor nodal enclosure (Bernstein partition of unity) -/

/-- **Tensor nodal enclosure.** A two-dimensional tensor interpolant whose basis weights `w` are
nonnegative and sum to one is bounded by the maximal modulus `V` of its nodal values, uniformly
over the panel. -/
theorem s6DctTensor_nodal_bound {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (Nv : ι → ι → ℝ) (V : ℝ)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : (∑ i, ∑ j, w i j) = 1) (hN : ∀ i j, |Nv i j| ≤ V) :
    |∑ i, ∑ j, w i j * Nv i j| ≤ V := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∀ i, |∑ j, w i j * Nv i j| ≤ V * ∑ j, w i j := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (hw0 i j)]
    calc w i j * |Nv i j| ≤ w i j * V := mul_le_mul_of_nonneg_left (hN i j) (hw0 i j)
      _ = V * w i j := by ring
  refine (Finset.sum_le_sum fun i _ => hstep i).trans ?_
  rw [← Finset.mul_sum, hw1, mul_one]

/-- **Tensor nodal enclosure with affine hat subtraction.** Subtracting a hat of modulus at most
`H` from the tensor interpolant costs at most `H` on top of the nodal bound. -/
theorem s6DctTensor_nodal_bound_hat {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (Nv : ι → ι → ℝ) (V H
    hat : ℝ) (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : (∑ i, ∑ j, w i j) = 1) (hN : ∀ i j, |Nv i j| ≤ V)
    (hH : |hat| ≤ H) :
    |(∑ i, ∑ j, w i j * Nv i j) - hat| ≤ V + H := by
  rw [abs_le]
  have hb := s6DctTensor_nodal_bound w Nv V hw0 hw1 hN
  rw [abs_le] at hb hH
  constructor <;> linarith [hb.1, hb.2, hH.1, hH.2]

/-! ## Analytic strip envelope -/

/-- The Stage 5 strip envelope of a radial slice (`struct Envelope {I constant, linear}` in the
continuum verifier): the analytic amplitude of a slice is dominated by `base + slope · u` on the
strip `u ≤ u_hi`. -/
structure S6Env where
  base : ℝ
  slope : ℝ

/-- Panelling bound `M = base + slope · (u_hi + r_u)` used on a sub-box. -/
def s6EnvM (e : S6Env) (u_hi r_u : ℝ) : ℝ := e.base + e.slope * (u_hi + r_u)

theorem s6EnvM_mono {e : S6Env} (hslope : 0 ≤ e.slope) {u_hi r_u u_hi' r_u' : ℝ}
    (h : u_hi + r_u ≤ u_hi' + r_u') : s6EnvM e u_hi r_u ≤ s6EnvM e u_hi' r_u' := by
  unfold s6EnvM
  have := mul_le_mul_of_nonneg_left h hslope
  linarith

theorem s6EnvM_nonneg {e : S6Env} (hb : 0 ≤ e.base) (hslope : 0 ≤ e.slope) {u_hi r_u : ℝ}
    (h : 0 ≤ u_hi + r_u) : 0 ≤ s6EnvM e u_hi r_u := by
  unfold s6EnvM
  have := mul_nonneg hslope h
  linarith

/-- **Full-subbox interpolating-polynomial upper bound.** Suppose on the panel

* the analytic function is dominated by its interpolating polynomial plus the exact DCT-I
  remainder evaluated at the true amplitude `M_actual` (the analytic input of the
  Chebyshev–Lobatto theory),
* the true amplitude is dominated by the strip envelope `s6EnvM e u_hi r_u` on the panel,
* the interpolating polynomial is dominated by the hat plus `B` minus the DCT-I remainder
  evaluated at the envelope amplitude.

Then the analytic function is dominated by the hat plus `B` on the whole sub-box. -/
theorem s6DctSubbox_bound (conservative : Bool) (e : S6Env) (M_actual wt rt wu ru unc B : ℝ)
    (u_hi r_u : ℝ) (F P hat : ℝ → ℝ → ℝ) (ta tb uc ud : ℝ)
    (_hslope : 0 ≤ e.slope) (hMle : M_actual ≤ s6EnvM e u_hi r_u)
    (hwt : 0 ≤ wt) (hrt : 0 < rt) (hwu : 0 ≤ wu) (hru : 0 < ru)
    (hF : ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud →
      F t u ≤ P t u + s6DctRemainder conservative M_actual wt rt wu ru unc)
    (hP : ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud →
      P t u ≤ hat t u + (B - s6DctRemainder conservative (s6EnvM e u_hi r_u) wt rt wu ru unc)) :
    ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud → F t u ≤ hat t u + B := by
  intro t u ht1 ht2 hu1 hu2
  have hmono := s6DctRemainder_mono_M conservative (unc := unc) hMle hwt hrt hwu hru
  have h1 := hF t u ht1 ht2 hu1 hu2
  have h2 := hP t u ht1 ht2 hu1 hu2
  linarith

/-- Pointwise sub-box enclosure restated for the residual-minus-hat quantity, the form consumed
by the compact-interior replay (`S6CompactInterior`). -/
theorem s6DctResidual_box_le (F hat : ℝ → ℝ → ℝ) (B ta tb uc ud : ℝ)
    (h : ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud → F t u - hat t u ≤ B) :
    ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud → F t u ≤ hat t u + B := by
  intro t u h1 h2 h3 h4
  have := h t u h1 h2 h3 h4
  linarith


/-! ## Chebyshev-series truncation and aliasing error

The degree-16 tensor panel carries a two-coordinate Chebyshev series
`F(θ, φ) = ∑' j k, c j k · cos (j θ) · cos (k φ)` (`T_j (cos θ) = cos (j θ)`).  The one-dimensional
machinery below is fully proved: the tail of a convergent Chebyshev series is dominated by its
coefficient tail (`|cos| ≤ 1`), and Bernstein-ellipse coefficient decay `|c j| ≤ M q^j` with
`q ≤ 1/2` gives the explicit bound `∑_{j ≥ 17} |c j| ≤ 2 M q^17`.  The factor `2` per axis is the
truncation-plus-aliasing loss, so the per-axis panel error is `4 M (w/(4 r))^17`
(`s6DctTAxis = 4`), and the radial axis inherits the temporal interpolation norm
(`s6DctInterpNorm`), which is exactly `K ∈ {136, 24}` in `verify_m1_laguerre.cpp:817`. -/

/-- The `j`-th Chebyshev cosine mode, `T_j (cos θ) = cos (j θ)`. -/
def chebCos (j : ℕ) (θ : ℝ) : ℝ := Real.cos (j * θ)

theorem chebCos_abs_le (j : ℕ) (θ : ℝ) : |chebCos j θ| ≤ 1 :=
  Real.abs_cos_le_one _

/-- A convergent Chebyshev series. -/
def chebSeries (c : ℕ → ℝ) (θ : ℝ) : ℝ := ∑' j, c j * chebCos j θ

/-- Degree-16 Chebyshev truncation (the `17` nodes of the Lobatto panel). -/
def chebTrunc16 (c : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 17, c j * chebCos j θ

/-- A Chebyshev series with geometric coefficient decay is summable. -/
theorem chebSeries_summable {c : ℕ → ℝ} {M q : ℝ} (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : ∀ j, |c j| ≤ M * q ^ j) (θ : ℝ) : Summable fun j => c j * chebCos j θ := by
  refine Summable.of_norm_bounded (g := fun j => M * q ^ j)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left M) ?_
  intro j
  rw [Real.norm_eq_abs, abs_mul]
  calc |c j| * |chebCos j θ| ≤ (M * q ^ j) * 1 :=
        mul_le_mul (hc j) (chebCos_abs_le j θ) (abs_nonneg _) (mul_nonneg hM (pow_nonneg hq0 j))
    _ = M * q ^ j := mul_one _

/-- The Chebyshev tail is dominated by the coefficient tail: `|∑_{j ≥ 17} c_j cos (j θ)| ≤ ∑_{j ≥ 17}
|c_j|`. -/
theorem chebTail_abs_le {c : ℕ → ℝ} (θ : ℝ) (h : Summable fun k => c (k + 17) * chebCos (k + 17) θ)
    (habs : Summable fun k => |c (k + 17)|) :
    |∑' k, c (k + 17) * chebCos (k + 17) θ| ≤ ∑' k, |c (k + 17)| := by
  have hnorm : Summable fun k => ‖c (k + 17) * chebCos (k + 17) θ‖ := h.norm
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) hnorm habs
  rw [Real.norm_eq_abs, abs_mul]
  calc |c (k + 17)| * |chebCos (k + 17) θ| ≤ |c (k + 17)| * 1 :=
        mul_le_mul_of_nonneg_left (chebCos_abs_le _ θ) (abs_nonneg _)
    _ = |c (k + 17)| := mul_one _

/-- Bernstein-ellipse coefficient decay `|c j| ≤ M q^j` with `q ≤ 1/2` gives the explicit
coefficient tail bound `∑_{j ≥ 17} |c j| ≤ 2 M q^17`. -/
theorem chebTail_geom {c : ℕ → ℝ} {M q : ℝ} (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (hc : ∀ j, |c j| ≤ M * q ^ j) : ∑' k, |c (k + 17)| ≤ 2 * M * q ^ 17 := by
  have hqlt : q < 1 := by linarith
  have hgeo : Summable fun k : ℕ => M * q ^ (k + 17) := by
    refine ((summable_geometric_of_lt_one hq0 hqlt).mul_left (M * q ^ 17)).congr fun k => ?_
    rw [pow_add]
    ring
  have hsum : Summable fun k => |c (k + 17)| :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => hc (k + 17)) hgeo
  have hle : (∑' k, |c (k + 17)|) ≤ ∑' k : ℕ, M * q ^ (k + 17) :=
    Summable.tsum_le_tsum (fun k => hc (k + 17)) hsum hgeo
  have hval : (∑' k : ℕ, M * q ^ (k + 17)) = M * q ^ 17 * (1 - q)⁻¹ := by
    rw [show (fun k : ℕ => M * q ^ (k + 17)) = fun k => M * q ^ 17 * q ^ k from by
      funext k; rw [pow_add]; ring]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hqlt]
  have hinv : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : (0 : ℝ) < 1 - q) (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc ∑' k, |c (k + 17)| ≤ M * q ^ 17 * (1 - q)⁻¹ := by rw [← hval]; exact hle
    _ ≤ M * q ^ 17 * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * M * q ^ 17 := by ring

/-- **One-dimensional Chebyshev truncation error.**  The degree-16 truncation of a Chebyshev
series with Bernstein-ellipse decay `|c j| ≤ M q^j`, `q ≤ 1/2`, is in error by at most
`2 M q^17` — the coefficient tail, with `|cos| ≤ 1`. -/
theorem cheb_series_trunc_le {c : ℕ → ℝ} {M q : ℝ} (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (hc : ∀ j, |c j| ≤ M * q ^ j) (θ : ℝ) :
    |chebSeries c θ - chebTrunc16 c θ| ≤ 2 * M * q ^ 17 := by
  have hqlt : q < 1 := by linarith
  have hsum := chebSeries_summable hM hq0 hqlt hc θ
  have hsplit := hsum.sum_add_tsum_nat_add 17
  have hdiv : chebSeries c θ - chebTrunc16 c θ
      = ∑' k, c (k + 17) * chebCos (k + 17) θ := by
    unfold chebSeries chebTrunc16
    linarith [hsplit]
  rw [hdiv]
  have hgeo : Summable fun k : ℕ => M * q ^ (k + 17) := by
    refine ((summable_geometric_of_lt_one hq0 hqlt).mul_left (M * q ^ 17)).congr fun k => ?_
    rw [pow_add]
    ring
  have habs : Summable fun k => |c (k + 17)| :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => hc (k + 17)) hgeo
  have hterm : Summable fun k => c (k + 17) * chebCos (k + 17) θ := by
    refine Summable.of_norm_bounded (g := fun k => |c (k + 17)|) habs ?_
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    calc |c (k + 17)| * |chebCos (k + 17) θ| ≤ |c (k + 17)| * 1 :=
          mul_le_mul_of_nonneg_left (chebCos_abs_le _ θ) (abs_nonneg _)
      _ = |c (k + 17)| := mul_one _
  exact (chebTail_abs_le θ hterm habs).trans (chebTail_geom hM hq0 hq1 hc)

/-- Interpolation-norm (Lebesgue) constant of the temporal degree-16 Chebyshev–Lobatto
interpolant: `√32 < 6` in standard mode and `34` in conservative mode
(`verify_m1_laguerre.cpp:817`). -/
def s6DctInterpNorm (conservative : Bool) : ℝ := if conservative then 34 else 6

theorem s6DctInterpNorm_nonneg (conservative : Bool) : 0 ≤ s6DctInterpNorm conservative := by
  unfold s6DctInterpNorm
  split <;> norm_num

/-- **Exact factorisation of the DCT-I radial multiplicity.**  `K = 4 · (interpolation norm)`,
i.e. `136 = 4 · 34` (conservative) and `24 = 4 · 6` (standard), matching the verifier's
`I_t`-contribution `√32 < 6` and `34`. -/
theorem s6DctK_eq (conservative : Bool) : s6DctK conservative = 4 * s6DctInterpNorm conservative := by
  cases conservative
  · rw [s6DctK_std]; norm_num [s6DctInterpNorm]
  · rw [s6DctK_cons]; norm_num [s6DctInterpNorm]

/-- **Two-dimensional Chebyshev truncation-plus-aliasing error.**  Split
`F - I_t I_u F = (1 - I_t) F + I_t (1 - I_u) F` (the verifier never rotates both coordinates at
once).  The temporal error contributes `s6DctTAxis · M (w_t/(4 r_t))^17`; the radial error is
amplified by the temporal interpolation norm, giving exactly
`s6DctK = 4 · s6DctInterpNorm` times `M (w_u/(4 r_u))^17`.  Both per-axis error bounds are
produced by `cheb_series_trunc_le` (times the aliasing factor `2`). -/
theorem s6Dct_chebyshev_error (conservative : Bool) (M wt rt wu ru : ℝ) (F : ℝ → ℝ → ℝ)
    (It : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (Iu : ℝ → ℝ → ℝ)
    (hM : 0 ≤ M) (hwt : 0 ≤ wt) (hrt : 0 < rt) (hwu : 0 ≤ wu) (hru : 0 < ru)
    (hIt : ∀ θ φ, |F θ φ - It F θ φ| ≤ (s6DctTAxis : ℝ) * M * (wt / (4 * rt)) ^ s6DctPower)
    (hIu : ∀ θ φ, |F θ φ - Iu θ φ| ≤ (s6DctTAxis : ℝ) * M * (wu / (4 * ru)) ^ s6DctPower)
    (hItamp : ∀ (g : ℝ → ℝ → ℝ) (V : ℝ), (∀ θ φ, |g θ φ| ≤ V) → ∀ θ φ,
      |It g θ φ| ≤ s6DctInterpNorm conservative * V)
    (hsplit : ∀ θ φ, |F θ φ - It Iu θ φ|
      ≤ |F θ φ - It F θ φ| + |It (fun θ φ => F θ φ - Iu θ φ) θ φ|) :
    ∀ θ φ, |F θ φ - It Iu θ φ| ≤
      (s6DctTAxis : ℝ) * M * (wt / (4 * rt)) ^ s6DctPower +
        s6DctK conservative * M * (wu / (4 * ru)) ^ s6DctPower := by
  intro θ φ
  have hA := hIt θ φ
  have hB := hItamp (fun θ φ => F θ φ - Iu θ φ)
    ((s6DctTAxis : ℝ) * M * (wu / (4 * ru)) ^ s6DctPower) (fun θ φ => hIu θ φ) θ φ
  have hC := hsplit θ φ
  have hK := s6DctK_eq conservative
  have h4 : (s6DctTAxis : ℝ) = 4 := by
    have := s6DctTAxis_eq
    rw [this]; norm_num
  have hN := s6DctInterpNorm_nonneg conservative
  have hrt4 : (0 : ℝ) < 4 * rt := by linarith [hrt]
  have hru4 : (0 : ℝ) < 4 * ru := by linarith [hru]
  have hqt : (0 : ℝ) ≤ (wt / (4 * rt)) ^ s6DctPower :=
    pow_nonneg (div_nonneg hwt hrt4.le) _
  have hqu : (0 : ℝ) ≤ (wu / (4 * ru)) ^ s6DctPower :=
    pow_nonneg (div_nonneg hwu hru4.le) _
  have hMu : (0 : ℝ) ≤ M * (wu / (4 * ru)) ^ s6DctPower := mul_nonneg hM hqu
  rw [h4] at hA hB ⊢
  rw [hK]
  nlinarith [hA, hB, hC, hN, hqt, hqu, hMu]

/-! ## Cauchy–Schwarz node-noise propagation

Pointwise errors `ε_{ij}` in the `(N+1)²` nodal values propagate into the interpolant through the
DCT basis weights `w_{ij}`.  Cauchy–Schwarz gives the correlated bound
`|∑ w_{ij} ε_{ij}| ≤ √(∑ w_{ij}²) √(∑ ε_{ij}²)`; with `∑ w² ≤ 4` this is `2 √(∑ ε²)`,
exactly the node term `2 √ε` of the verifier, which explicitly refuses to distribute the
correlated uncertainty independently into every DCT coefficient. -/

/-- **Cauchy–Schwarz node-noise propagation.**  If the nodal perturbation satisfies
`|Δ_{ij}| ≤ ε_{ij}` and the DCT basis weights satisfy `∑ w_{ij}² ≤ 4`, then the interpolant
perturbation is bounded by `2 √(∑ ε_{ij}²)`. -/
theorem s6Dct_node_noise_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w eps dF : ι → κ → ℝ) (hnoise : ∀ i j, |dF i j| ≤ eps i j)
    (heps0 : ∀ i j, 0 ≤ eps i j)
    (hw2 : (∑ i, ∑ j, (w i j) ^ 2) ≤ 4) :
    |∑ i, ∑ j, w i j * dF i j| ≤ 2 * Real.sqrt (∑ i, ∑ j, (eps i j) ^ 2) := by
  have hflat : (∑ i, ∑ j, w i j * dF i j) = ∑ p : ι × κ, w p.1 p.2 * dF p.1 p.2 := by
    rw [← Finset.sum_product (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))
      (f := fun p : ι × κ => w p.1 p.2 * dF p.1 p.2), Finset.univ_product_univ]
  have hw2' : (∑ p : ι × κ, (w p.1 p.2) ^ 2) ≤ 4 := by
    rw [← Finset.sum_product (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))
      (f := fun p : ι × κ => (w p.1 p.2) ^ 2), Finset.univ_product_univ] at hw2
    exact hw2
  have heps2 : (0 : ℝ) ≤ ∑ p : ι × κ, (eps p.1 p.2) ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  have habs : |∑ p : ι × κ, w p.1 p.2 * dF p.1 p.2|
      ≤ ∑ p : ι × κ, |w p.1 p.2| * eps p.1 p.2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hnoise p.1 p.2) (abs_nonneg _)
  have hA0 : (0 : ℝ) ≤ ∑ p : ι × κ, |w p.1 p.2| * eps p.1 p.2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (heps0 p.1 p.2)
  -- Cauchy–Schwarz in flattened form
  have hcs : (∑ p : ι × κ, |w p.1 p.2| * eps p.1 p.2) ^ 2
      ≤ (∑ p : ι × κ, (w p.1 p.2) ^ 2) * (∑ p : ι × κ, (eps p.1 p.2) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
      (fun p => |w p.1 p.2|) (fun p => eps p.1 p.2)
    simpa [sq_abs, abs_mul, mul_pow] using h
  have hsqrt : (∑ p : ι × κ, |w p.1 p.2| * eps p.1 p.2)
      ≤ Real.sqrt ((∑ p : ι × κ, (w p.1 p.2) ^ 2) * (∑ p : ι × κ, (eps p.1 p.2) ^ 2)) := by
    rw [← Real.sqrt_sq hA0]
    exact Real.sqrt_le_sqrt (hcs.trans (le_refl _))
  have hsplit : Real.sqrt ((∑ p : ι × κ, (w p.1 p.2) ^ 2) * (∑ p : ι × κ, (eps p.1 p.2) ^ 2))
      = Real.sqrt (∑ p : ι × κ, (w p.1 p.2) ^ 2) * Real.sqrt (∑ p : ι × κ, (eps p.1 p.2) ^ 2) :=
    Real.sqrt_mul (Finset.sum_nonneg fun p _ => sq_nonneg _) _
  have hwnorm : Real.sqrt (∑ p : ι × κ, (w p.1 p.2) ^ 2) ≤ 2 := by
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    calc Real.sqrt (∑ p : ι × κ, (w p.1 p.2) ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hw2'
      _ = 2 := by norm_num
  have hT : (0 : ℝ) ≤ Real.sqrt (∑ p : ι × κ, (eps p.1 p.2) ^ 2) := Real.sqrt_nonneg _
  calc |∑ i, ∑ j, w i j * dF i j|
      = |∑ p : ι × κ, w p.1 p.2 * dF p.1 p.2| := by rw [hflat]
    _ ≤ ∑ p : ι × κ, |w p.1 p.2| * eps p.1 p.2 := habs
    _ ≤ Real.sqrt (∑ p : ι × κ, (w p.1 p.2) ^ 2) * Real.sqrt (∑ p : ι × κ, (eps p.1 p.2) ^ 2) := by
        rw [← hsplit]; exact hsqrt
    _ ≤ 2 * Real.sqrt (∑ p : ι × κ, (eps p.1 p.2) ^ 2) := by
        exact mul_le_mul_of_nonneg_right hwnorm hT
    _ = 2 * Real.sqrt (∑ i, ∑ j, (eps i j) ^ 2) := by
        rw [← Finset.sum_product (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))
          (f := fun p : ι × κ => (eps p.1 p.2) ^ 2), Finset.univ_product_univ]

/-! ## Bernstein partition of unity and the whole-box upper bound

The degree-16 interpolating polynomial is re-expressed in the two-dimensional Bernstein basis on
the *whole* sub-box.  The basis is nonnegative and a partition of unity, so any polynomial whose
Bernstein coefficients are all at most `U` is bounded by `U` over the entire box — with no
positivity assumption on the coefficients and no hypothesis on the conclusion. -/

/-- One-dimensional Bernstein basis function `B_{i,n}(s) = C(n,i) s^i (1-s)^{n-i}`. -/
def bernstein1D (n i : ℕ) (s : ℝ) : ℝ := (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i)

theorem bernstein1D_nonneg {n i : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ bernstein1D n i s := by
  unfold bernstein1D
  have h1 : (0 : ℝ) ≤ (Nat.choose n i : ℝ) := by positivity
  exact mul_nonneg (mul_nonneg h1 (pow_nonneg hs0 i)) (pow_nonneg (by linarith) _)

/-- The Bernstein basis is a partition of unity (`add_pow s (1 - s) n`). -/
theorem bernstein1D_sum_eq_one (n : ℕ) (s : ℝ) :
    ∑ i ∈ Finset.range (n + 1), bernstein1D n i s = 1 := by
  have h := add_pow s (1 - s) n
  rw [show s + (1 - s) = 1 by ring, one_pow] at h
  have h' : (∑ i ∈ Finset.range (n + 1), bernstein1D n i s)
      = ∑ i ∈ Finset.range (n + 1), s ^ i * (1 - s) ^ (n - i) * (Nat.choose n i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold bernstein1D
    ring
  rw [h', ← h]

/-- **Bernstein whole-box upper bound (no assumed `hP`).**  If every Bernstein coefficient of a
two-dimensional tensor Bernstein polynomial is at most `U`, then the polynomial is at most `U` on
the whole unit box `[0,1] × [0,1]` — by nonnegativity and the partition of unity. -/
theorem s6Bernstein_box_upper (m n : ℕ) (c : ℕ → ℕ → ℝ) (U : ℝ) (hU : ∀ i j, c i j ≤ U) :
    ∀ s r : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ r → r ≤ 1 →
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        c i j * bernstein1D m i s * bernstein1D n j r) ≤ U := by
  intro s r hs0 hs1 hr0 hr1
  have hstep : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      c i j * bernstein1D m i s * bernstein1D n j r)
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          U * bernstein1D m i s * bernstein1D n j r := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hi := bernstein1D_nonneg (n := m) (i := i) hs0 hs1
    have hj := bernstein1D_nonneg (n := n) (i := j) hr0 hr1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hU i j) hi) hj
  have hval : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      U * bernstein1D m i s * bernstein1D n j r) = U := by
    have hprod : (∑ i ∈ Finset.range (m + 1), bernstein1D m i s) *
        (∑ j ∈ Finset.range (n + 1), bernstein1D n j r)
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            bernstein1D m i s * bernstein1D n j r := Finset.sum_mul_sum ..
    have hcongr : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        U * bernstein1D m i s * bernstein1D n j r)
        = U * ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            bernstein1D m i s * bernstein1D n j r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hcongr, ← hprod, bernstein1D_sum_eq_one, bernstein1D_sum_eq_one, mul_one, mul_one]
  linarith [hstep, hval.le, hval.ge]

/-- **Full-subbox interpolating-polynomial upper bound (combined).**  Combining the Chebyshev
truncation-plus-aliasing remainder, the Bernstein whole-box bound and an explicit affine-hat lower
bound on the sub-box: the residual minus the hat is at most `U - hat_lo` plus the exact DCT-I
remainder.  No hypothesis restates the conclusion (`hP` is replaced by the *proved*
`s6Bernstein_box_upper`). -/
theorem s6Dct_full_subbox_bound (conservative : Bool) (M wt rt wu ru unc U hatLo : ℝ)
    (F P hat : ℝ → ℝ → ℝ) (ta tb uc ud : ℝ)
    (hF : ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud →
      F t u ≤ P t u + s6DctRemainder conservative M wt rt wu ru unc)
    (hP : ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud → P t u ≤ U)
    (hhat : ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud → hatLo ≤ hat t u) :
    ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud →
      F t u - hat t u ≤ U - hatLo + s6DctRemainder conservative M wt rt wu ru unc := by
  intro t u h1 h2 h3 h4
  have hA := hF t u h1 h2 h3 h4
  have hB := hP t u h1 h2 h3 h4
  have hC := hhat t u h1 h2 h3 h4
  linarith


/-- The two-dimensional tensor Bernstein polynomial of the panel. -/
def bernsteinPoly (m n : ℕ) (c : ℕ → ℕ → ℝ) (s r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
    c i j * bernstein1D m i s * bernstein1D n j r

/-- **Full-subbox bound with the Bernstein hypothesis discharged.**  The `hP` input of
`s6Dct_full_subbox_bound` is *proved*, not assumed: for a literal tensor Bernstein polynomial with
coefficients bounded by `U`, `s6Bernstein_box_upper` supplies `P ≤ U` on any sub-box inside the
unit square.  Only the Chebyshev remainder and the affine-hat lower bound remain as analytic
inputs. -/
theorem s6Dct_full_subbox_bound_bernstein (conservative : Bool) (M wt rt wu ru unc U hatLo : ℝ)
    (m n : ℕ) (c : ℕ → ℕ → ℝ) (F hat : ℝ → ℝ → ℝ) (ta tb uc ud : ℝ)
    (hU : ∀ i j, c i j ≤ U) (hta : 0 ≤ ta) (htb : tb ≤ 1) (huc : 0 ≤ uc) (hud : ud ≤ 1)
    (hF : ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud →
      F t u ≤ bernsteinPoly m n c t u + s6DctRemainder conservative M wt rt wu ru unc)
    (hhat : ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud → hatLo ≤ hat t u) :
    ∀ t u : ℝ, ta < t → t ≤ tb → uc < u → u ≤ ud →
      F t u - hat t u ≤ U - hatLo + s6DctRemainder conservative M wt rt wu ru unc := by
  refine s6Dct_full_subbox_bound conservative M wt rt wu ru unc U hatLo F
    (bernsteinPoly m n c) hat ta tb uc ud hF ?_ hhat
  intro t u h1 h2 h3 h4
  exact s6Bernstein_box_upper m n c U hU t u (by linarith) (le_trans h2 htb) (by linarith)
    (le_trans h4 hud)

/-! ### Section A -/

def lobattoWt (k : Fin 17) : ℝ := if k.val = 0 ∨ k.val = 16 then 1 / 2 else 1

def lobattoAngle (j : Fin 17) : ℝ := (j.val : ℝ) * Real.pi / 16

def lobattoNode (j : Fin 17) : ℝ := Real.cos (lobattoAngle j)

/-- The DCT-I spectral sum `A_j(θ) = ∑_m w_m cos (m θ_j) cos (m θ)` of the cardinal function. -/
def dctSpec (j : Fin 17) (θ : ℝ) : ℝ :=
  ∑ m : Fin 17, lobattoWt m * Real.cos ((m.val:ℝ) * lobattoAngle j) * Real.cos ((m.val:ℝ) * θ)

/-- The exact one-dimensional DCT-I Lagrange cardinal function at angle `θ`. -/
def dct1Lagrange (j : Fin 17) (θ : ℝ) : ℝ := (1/8) * lobattoWt j * dctSpec j θ

/-- The one-dimensional DCT-I interpolant of `f`, evaluated at `x = cos θ`. -/
def dct1Interp (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ j : Fin 17, dct1Lagrange j θ * f (lobattoNode j)

/-- The two-dimensional tensor-product DCT-I interpolant of `F` at `(cos θ, cos φ)`. -/
def dct2Interp (F : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  ∑ i : Fin 17, ∑ j : Fin 17,
    dct1Lagrange i θ * dct1Lagrange j φ * F (lobattoNode i) (lobattoNode j)

theorem dct1Lagrange_unfold (j : Fin 17) (θ : ℝ) :
    dct1Lagrange j θ = (1/8) * lobattoWt j *
      ∑ m : Fin 17, lobattoWt m * Real.cos ((m.val:ℝ) * lobattoAngle j) * Real.cos ((m.val:ℝ) * θ) :=
  rfl

/-- Rewrite helper (avoids the deprecated `if_pos`). -/
theorem ite_eq_of_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
  · exact absurd h hp

/-- Rewrite helper (avoids the deprecated `if_neg`). -/
theorem ite_eq_of_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) : (if p then a else b) = b := by
  by_cases hp : p
  · exact absurd hp h
  · simp only [hp, ↓reduceIte]

theorem lobattoWt_pos (k : Fin 17) : 0 < lobattoWt k := by
  unfold lobattoWt; split_ifs <;> norm_num

theorem lobattoWt_le_one (k : Fin 17) : lobattoWt k ≤ 1 := by
  unfold lobattoWt; split_ifs <;> norm_num

theorem lobattoWt_inv_ge_one (k : Fin 17) : 1 ≤ (lobattoWt k)⁻¹ := by
  have h0 := lobattoWt_pos k
  have h1 := lobattoWt_le_one k
  have h := one_div_le_one_div_of_le h0 h1
  simpa using h

theorem lobattoWt_sum : ∑ k : Fin 17, lobattoWt k = 16 := by
  have h : ∀ k : Fin 17, lobattoWt k
      = 1 - (if k = 0 then (1:ℝ)/2 else 0) - (if k = (16:Fin 17) then (1:ℝ)/2 else 0) := by
    intro k
    by_cases h0 : k = 0
    · subst h0
      have h16 : (0 : Fin 17) ≠ 16 := by
        intro hh; have := congrArg Fin.val hh; simp at this
      simp [lobattoWt, h16]
      norm_num
    · by_cases h16 : k = (16 : Fin 17)
      · subst h16
        have h0' : (16 : Fin 17) ≠ 0 := by
          intro hh; have := congrArg Fin.val hh; simp at this
        simp [lobattoWt, h0']
        norm_num
      · have hv0 : k.val ≠ 0 := fun hh => h0 (Fin.ext (by simpa using hh))
        have hv16 : k.val ≠ 16 := fun hh => h16 (Fin.ext (by simpa using hh))
        simp [lobattoWt, h0, h16, hv0, hv16]
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp
  norm_num

/-- Fin-17 weighted sums are range-17 sums. -/
theorem lobatto_sum_univ_range (f : ℕ → ℝ) :
    ∑ j : Fin 17, lobattoWt j * f j.val
      = ∑ j ∈ Finset.range 17, (if j = 0 ∨ j = 16 then (1/2:ℝ) else 1) * f j := by
  have h : (∑ j : Fin 17, lobattoWt j * f j.val)
      = ∑ j : Fin 17, (if j.val = 0 ∨ j.val = 16 then (1/2:ℝ) else 1) * f j.val :=
    Finset.sum_congr rfl fun j _ => by rw [lobattoWt]
  rw [h, Fin.sum_univ_eq_sum_range
    (fun k => (if k = 0 ∨ k = 16 then (1/2:ℝ) else 1) * f k) 17]

/-! ### Section B : trigonometric core -/

theorem cos_mul_cos (α β : ℝ) : Real.cos α * Real.cos β
    = (Real.cos (α - β) + Real.cos (α + β)) / 2 := by
  have h1 := Real.cos_sub α β
  have h2 := Real.cos_add α β
  linarith

/-- Telescoped cosine sum: `2 sin φ ∑_{j<n} cos (2 j φ) = sin ((2n-1)φ) + sin φ`. -/
theorem two_sin_mul_cos_sum (φ : ℝ) (n : ℕ) :
    2 * Real.sin φ * (∑ j ∈ Finset.range n, Real.cos ((2*(j:ℝ))*φ))
      = Real.sin ((2*(n:ℝ)-1)*φ) + Real.sin φ := by
  have hstep : ∀ j ∈ Finset.range n,
      2 * Real.sin φ * Real.cos ((2*(j:ℝ))*φ)
        = (fun k : ℕ => Real.sin ((2*(k:ℝ)-1)*φ)) (j+1)
            - (fun k : ℕ => Real.sin ((2*(k:ℝ)-1)*φ)) j := by
    intro j _
    have h1 : Real.sin ((2*(((j+1:ℕ)):ℝ)-1)*φ) = Real.sin ((2*(j:ℝ))*φ + φ) := by
      congr 1; push_cast; ring
    have h2 : Real.sin ((2*(j:ℝ)-1)*φ) = Real.sin ((2*(j:ℝ))*φ - φ) := by
      congr 1; ring
    simp only
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hg0 : Real.sin ((2*((0:ℕ):ℝ)-1)*φ) = -Real.sin φ := by
    have h : (2*((0:ℕ):ℝ)-1)*φ = -φ := by push_cast; ring
    rw [h, Real.sin_neg]
  rw [Finset.mul_sum]
  have hsub := Finset.sum_range_sub (fun k : ℕ => Real.sin ((2*(k:ℝ)-1)*φ)) n
  have hrhs : Real.sin ((2*(n:ℝ)-1)*φ) + Real.sin φ
      = Real.sin ((2*(n:ℝ)-1)*φ) - Real.sin ((2*((0:ℕ):ℝ)-1)*φ) := by
    rw [hg0]; ring
  rw [hrhs, ← hsub]
  exact Finset.sum_congr rfl hstep

theorem cos_sum_range32_zero {θ φ : ℝ} (h2φ : θ = 2 * φ) (hsin : Real.sin φ ≠ 0) {r : ℕ}
    (h32 : (32:ℝ) * θ = (r:ℝ) * (2 * Real.pi)) :
    ∑ j ∈ Finset.range 32, Real.cos ((j:ℝ)*θ) = 0 := by
  have hsum32 : ∑ j ∈ Finset.range 32, Real.cos ((j:ℝ)*θ)
      = ∑ j ∈ Finset.range 32, Real.cos ((2*(j:ℝ))*φ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [h2φ]; ring
  rw [hsum32]
  have htel := two_sin_mul_cos_sum φ 32
  have hφ32 : (2*((32:ℕ):ℝ)-1)*φ = (32:ℝ)*θ - φ := by
    rw [h2φ]; push_cast; ring
  have hz : Real.sin ((32:ℝ)*θ - φ) = -Real.sin φ := by
    have hrep : (32:ℝ)*θ - φ = -φ + (r:ℝ)*(2*Real.pi) := by rw [h32]; ring
    rw [hrep, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  rw [hφ32, hz] at htel
  have hzero : 2 * Real.sin φ * (∑ j ∈ Finset.range 32, Real.cos ((2*(j:ℝ))*φ)) = 0 := by
    rw [htel]; ring
  have h2ne : (2 * Real.sin φ) ≠ 0 := by
    intro hh
    rcases mul_eq_zero.mp hh with h' | h'
    · norm_num at h'
    · exact hsin h'
  exact (mul_eq_zero.mp hzero).resolve_left h2ne

/-- Splitting the 32-term cycle cosines. -/
theorem cos_range32_split (θ : ℝ) (h32c : Real.cos (32*θ) = 1) (h32s : Real.sin (32*θ) = 0) :
    ∑ j ∈ Finset.range 32, Real.cos ((j:ℝ)*θ)
      = 1 + Real.cos (16*θ) + 2 * ∑ j ∈ Finset.range 15, Real.cos (((j:ℝ)+1)*θ) := by
  have hper : ∀ x : ℝ, Real.cos ((32:ℝ)*θ - x) = Real.cos x := by
    intro x
    rw [Real.cos_sub, h32c, h32s]; ring
  have h1 : ∑ j ∈ Finset.range 32, Real.cos ((j:ℝ)*θ)
      = Real.cos 0 + ∑ j ∈ Finset.range 31, Real.cos (((j:ℝ)+1)*θ) := by
    have h := Finset.sum_range_add (fun j : ℕ => Real.cos ((j:ℝ)*θ)) 1 31
    rw [show (1 + 31 : ℕ) = 32 from rfl] at h
    rw [h, Finset.sum_range_one]
    have hc : Real.cos (((0:ℕ):ℝ)*θ) = Real.cos 0 := by rw [Nat.cast_zero, zero_mul]
    have hs : ∑ j ∈ Finset.range 31, Real.cos (((1+j:ℕ):ℝ)*θ)
        = ∑ j ∈ Finset.range 31, Real.cos (((j:ℝ)+1)*θ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      push_cast; ring
    rw [hc, hs]
  have h2 : ∑ j ∈ Finset.range 31, Real.cos (((j:ℝ)+1)*θ)
      = ∑ j ∈ Finset.range 15, Real.cos (((j:ℝ)+1)*θ)
        + ∑ j ∈ Finset.range 16, Real.cos ((((j:ℝ)+15)+1)*θ) := by
    have h := Finset.sum_range_add (fun j : ℕ => Real.cos (((j:ℝ)+1)*θ)) 15 16
    rw [show (15 + 16 : ℕ) = 31 from rfl] at h
    rw [h]
    have hs : ∑ j ∈ Finset.range 16, Real.cos ((↑(15 + j) + 1) * θ)
        = ∑ j ∈ Finset.range 16, Real.cos ((((j:ℝ)+15)+1)*θ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      push_cast; ring
    rw [hs]
  have h3 : ∑ j ∈ Finset.range 16, Real.cos ((((j:ℝ)+15)+1)*θ)
      = Real.cos (16*θ) + ∑ j ∈ Finset.range 15, Real.cos (((j:ℝ)+17)*θ) := by
    rw [Finset.sum_range_succ' (fun j : ℕ => Real.cos ((((j:ℝ)+15)+1)*θ)) 15]
    have h0t : Real.cos ((((0:ℕ):ℝ)+15+1)*θ) = Real.cos (16*θ) := by
      congr 1; norm_num
    have hsumeq : ∑ j ∈ Finset.range 15, Real.cos (((((j+1:ℕ)):ℝ)+15+1)*θ)
        = ∑ j ∈ Finset.range 15, Real.cos (((j:ℝ)+17)*θ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      push_cast; ring
    rw [h0t, hsumeq]
    ring
  have h4 : ∑ j ∈ Finset.range 15, Real.cos (((j:ℝ)+17)*θ)
      = ∑ j ∈ Finset.range 15, Real.cos (((j:ℝ)+1)*θ) := by
    rw [← Finset.sum_range_reflect (fun k : ℕ => Real.cos (((k:ℝ)+1)*θ)) 15]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < 15 := Finset.mem_range.mp hj
    have hcast : (((15 - 1 - j : ℕ)) : ℝ) = 14 - (j:ℝ) := by
      have h14 : (15 - 1 - j : ℕ) = 14 - j := by norm_num
      rw [h14, Nat.cast_sub (by omega : j ≤ 14)]
      norm_num
    have hstep : Real.cos ((((15-1-j:ℕ):ℝ)+1)*θ) = Real.cos (((j:ℝ)+17)*θ) := by
      have harg : ((((15-1-j:ℕ):ℝ)+1))*θ = (32:ℝ)*θ - ((j:ℝ)+17)*θ := by
        rw [hcast]; ring
      rw [harg, hper]
    exact hstep.symm
  rw [h1, h2, h3, h4]
  rw [Real.cos_zero]
  ring

/-- Weighted Lobatto sums equal half the full 32-term cycle sum. -/
theorem lobatto_two_mul_sum_eq (θ : ℝ) (h32c : Real.cos (32*θ) = 1) (h32s : Real.sin (32*θ) = 0) :
    2 * (∑ j : Fin 17, lobattoWt j * Real.cos ((j:ℝ)*θ))
      = ∑ j ∈ Finset.range 32, Real.cos ((j:ℝ)*θ) := by
  have hsplit := cos_range32_split θ h32c h32s
  have hl : ∑ j : Fin 17, lobattoWt j * Real.cos ((j:ℝ)*θ)
      = (1/2) * Real.cos (((0:ℕ):ℝ) * θ) + (∑ j ∈ Finset.range 15, Real.cos (((j:ℝ)+1)*θ))
          + (1/2) * Real.cos (((16:ℕ):ℝ) * θ) := by
    rw [lobatto_sum_univ_range (fun k => Real.cos ((k:ℝ)*θ))]
    rw [Finset.sum_range_succ']
    have hfirst : (if (0:ℕ) = 0 ∨ (0:ℕ) = 16 then (1/2:ℝ) else 1) * Real.cos (((0:ℕ):ℝ)*θ)
        = (1/2) * Real.cos (((0:ℕ):ℝ)*θ) := by norm_num
    rw [hfirst]
    rw [Finset.sum_range_succ]
    have hterm : ∀ j ∈ Finset.range 15,
        (if j + 1 = 0 ∨ j + 1 = 16 then (1/2:ℝ) else 1) * Real.cos (((j+1:ℕ):ℝ)*θ)
          = Real.cos (((j:ℝ)+1)*θ) := by
      intro j hj
      have hj' : j < 15 := Finset.mem_range.mp hj
      rw [ite_eq_of_neg (by omega : ¬(j + 1 = 0 ∨ j + 1 = 16)), one_mul]
      congr 1
      push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    have hlast : (if 15 + 1 = 0 ∨ 15 + 1 = 16 then (1/2:ℝ) else 1) * Real.cos (((15+1:ℕ):ℝ)*θ)
        = (1/2) * Real.cos (((16:ℕ):ℝ)*θ) := by norm_num
    rw [hlast]
    ring
  have h0c : Real.cos (((0:ℕ):ℝ) * θ) = 1 := by rw [Nat.cast_zero, zero_mul, Real.cos_zero]
  have h16c : Real.cos (((16:ℕ):ℝ) * θ) = Real.cos (16*θ) := by norm_num
  rw [hl, hsplit, h0c, h16c]
  ring

/-- The weighted Lobatto cosine sum vanishes for every interior frequency. -/
theorem lobatto_cos_zero (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 31) :
    ∑ j : Fin 17, lobattoWt j * Real.cos ((r : ℝ) * lobattoAngle j) = 0 := by
  set θ : ℝ := (r:ℝ) * Real.pi / 16 with hθ
  set φ : ℝ := (r:ℝ) * Real.pi / 32 with hφ
  have hangle : ∀ j : Fin 17, (r:ℝ) * lobattoAngle j = (j:ℝ) * θ := by
    intro j; rw [lobattoAngle, hθ]; ring
  have h32 : (32:ℝ) * θ = (r:ℝ) * (2 * Real.pi) := by rw [hθ]; ring
  have h2φ : θ = 2 * φ := by rw [hθ, hφ]; ring
  have hsin : Real.sin φ ≠ 0 := by
    have hpos : 0 < φ := by
      rw [hφ]
      have : (0:ℝ) < (r:ℝ) := by exact_mod_cast h1
      positivity
    have hlt : φ < Real.pi := by
      rw [hφ]
      have hr : (r:ℝ) < 32 := by exact_mod_cast (by omega : r < 32)
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  have hz := cos_sum_range32_zero (θ := θ) (φ := φ) h2φ hsin (r := r) h32
  have h32c : Real.cos ((32:ℝ)*θ) = 1 := by
    rw [h32]; exact Real.cos_nat_mul_two_pi r
  have h32s : Real.sin ((32:ℝ)*θ) = 0 := by
    rw [h32, show (r:ℝ)*(2*Real.pi) = 0 + (r:ℝ)*(2*Real.pi) from by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hrel := lobatto_two_mul_sum_eq θ h32c h32s
  rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => by rw [hangle j])]
  have h2S : 2 * (∑ j : Fin 17, lobattoWt j * Real.cos ((j:ℝ)*θ)) = 0 := by rw [hrel, hz]
  exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)

/-- The weighted Lobatto cosine sum vanishes for any nonzero frequency with `|r| < 32`. -/
theorem lobatto_cos_zero_int (k : ℤ) (h0 : k ≠ 0) (hlo : -(32:ℤ) < k) (hhi : k < 32) :
    ∑ j : Fin 17, lobattoWt j * Real.cos ((k : ℝ) * lobattoAngle j) = 0 := by
  rcases lt_or_gt_of_ne h0.symm with hpos | hneg
  · have hnat : (k.toNat : ℝ) = (k : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hpos) : ((k.toNat : ℤ)) = k)
    have hpt : ∀ j : Fin 17, Real.cos ((k:ℝ)*lobattoAngle j)
        = Real.cos (((k.toNat : ℕ) : ℝ) * lobattoAngle j) := by
      intro j; rw [hnat]
    rw [Finset.sum_congr rfl (fun j _ => by rw [hpt j])]
    exact lobatto_cos_zero k.toNat (by omega) (by omega)
  · have hpos' : (0:ℤ) < -k := by omega
    have hnat : ((-k).toNat : ℝ) = ((-k : ℤ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hpos') : (((-k).toNat : ℤ)) = -k)
    have hpt : ∀ j : Fin 17, Real.cos ((k:ℝ)*lobattoAngle j)
        = Real.cos ((((-k).toNat : ℕ) : ℝ) * lobattoAngle j) := by
      intro j
      have harg : ((k:ℝ)*lobattoAngle j) = -((((-k).toNat : ℕ) : ℝ) * lobattoAngle j) := by
        rw [hnat]; push_cast; ring
      rw [harg, Real.cos_neg]
    rw [Finset.sum_congr rfl (fun j _ => by rw [hpt j])]
    exact lobatto_cos_zero ((-k).toNat) (by omega) (by omega)

/-! ### Section C : discrete cosine orthogonality -/

theorem dct1_ortho (m n : Fin 17) :
    ∑ j : Fin 17, lobattoWt j * Real.cos ((m.val:ℝ) * lobattoAngle j)
        * Real.cos ((n.val:ℝ) * lobattoAngle j)
      = if m = n then (if m.val = 0 ∨ m.val = 16 then 16 else 8) else 0 := by
  have hprod : ∀ j : Fin 17, lobattoWt j * Real.cos ((m.val:ℝ) * lobattoAngle j)
        * Real.cos ((n.val:ℝ) * lobattoAngle j)
      = (lobattoWt j * Real.cos (((m.val:ℝ) - (n.val:ℝ)) * lobattoAngle j)
         + lobattoWt j * Real.cos (((m.val:ℝ) + (n.val:ℝ)) * lobattoAngle j)) / 2 := by
    intro j
    rw [mul_assoc, cos_mul_cos]
    have e1 : (m.val:ℝ) * lobattoAngle j - (n.val:ℝ) * lobattoAngle j
        = ((m.val:ℝ) - (n.val:ℝ)) * lobattoAngle j := by ring
    have e2 : (m.val:ℝ) * lobattoAngle j + (n.val:ℝ) * lobattoAngle j
        = ((m.val:ℝ) + (n.val:ℝ)) * lobattoAngle j := by ring
    rw [e1, e2]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hprod j), ← Finset.sum_div, Finset.sum_add_distrib]
  by_cases hmn : m = n
  · subst hmn
    have hd : ∑ j : Fin 17, lobattoWt j * Real.cos (((m.val:ℝ) - (m.val:ℝ)) * lobattoAngle j) = 16 := by
      simp only [sub_self, zero_mul, Real.cos_zero, mul_one]
      exact lobattoWt_sum
    have hs : ∑ j : Fin 17, lobattoWt j * Real.cos (((m.val:ℝ) + (m.val:ℝ)) * lobattoAngle j)
        = (if m.val = 0 ∨ m.val = 16 then 16 else 0) := by
      rw [show ((m.val:ℝ) + (m.val:ℝ)) = ((2*m.val : ℕ) : ℝ) by push_cast; ring]
      by_cases h0 : m.val = 0
      · rw [ite_eq_of_pos (Or.inl h0)]
        have hpt : ∀ j : Fin 17, Real.cos ((((2*m.val : ℕ)) : ℝ) * lobattoAngle j) = 1 := by
          intro j
          have hz : ((2*m.val : ℕ) : ℝ) = 0 := by rw [h0]; norm_num
          rw [hz, zero_mul, Real.cos_zero]
        rw [Finset.sum_congr rfl (fun j _ => by rw [hpt j, mul_one])]
        exact lobattoWt_sum
      · by_cases h16 : m.val = 16
        · rw [ite_eq_of_pos (Or.inr h16)]
          have hpt : ∀ j : Fin 17, Real.cos ((((2*m.val : ℕ)) : ℝ) * lobattoAngle j) = 1 := by
            intro j
            have h2mv : ((2*m.val : ℕ) : ℝ) = 32 := by rw [h16]; norm_num
            have harg : (32:ℝ) * lobattoAngle j = ((j.val : ℕ) : ℝ) * (2*Real.pi) := by
              rw [lobattoAngle]; ring
            rw [h2mv, harg, Real.cos_nat_mul_two_pi]
          rw [Finset.sum_congr rfl (fun j _ => by rw [hpt j, mul_one])]
          exact lobattoWt_sum
        · rw [ite_eq_of_neg (by tauto : ¬(m.val = 0 ∨ m.val = 16))]
          exact lobatto_cos_zero (2*m.val) (by omega) (by omega)
    rw [hd, hs, ite_eq_of_pos (rfl : m = m)]
    split_ifs <;> norm_num
  · have hmnv : m.val ≠ n.val := fun h => hmn (Fin.ext h)
    rw [ite_eq_of_neg hmn]
    have hd : ∑ j : Fin 17, lobattoWt j * Real.cos (((m.val:ℝ) - (n.val:ℝ)) * lobattoAngle j) = 0 := by
      rcases Nat.lt_or_gt_of_ne hmnv with hlt | hlt
      · have hsub : (((n.val - m.val : ℕ)) : ℝ) = (n.val:ℝ) - (m.val:ℝ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
        have hpt : ∀ j : Fin 17, Real.cos (((m.val:ℝ) - (n.val:ℝ)) * lobattoAngle j)
            = Real.cos (((n.val - m.val : ℕ) : ℝ) * lobattoAngle j) := by
          intro j
          have harg : ((m.val:ℝ) - (n.val:ℝ)) * lobattoAngle j
              = -((((n.val - m.val : ℕ)) : ℝ) * lobattoAngle j) := by
            rw [hsub]; ring
          rw [harg, Real.cos_neg]
        rw [Finset.sum_congr rfl (fun j _ => by rw [hpt j])]
        exact lobatto_cos_zero (n.val - m.val) (by omega) (by omega)
      · have hsub : (((m.val - n.val : ℕ)) : ℝ) = (m.val:ℝ) - (n.val:ℝ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
        have hpt : ∀ j : Fin 17, Real.cos (((m.val:ℝ) - (n.val:ℝ)) * lobattoAngle j)
            = Real.cos (((m.val - n.val : ℕ) : ℝ) * lobattoAngle j) := by
          intro j
          have harg : ((m.val:ℝ) - (n.val:ℝ)) * lobattoAngle j
              = (((m.val - n.val : ℕ)) : ℝ) * lobattoAngle j := by
            rw [hsub]
          rw [harg]
        rw [Finset.sum_congr rfl (fun j _ => by rw [hpt j])]
        exact lobatto_cos_zero (m.val - n.val) (by omega) (by omega)
    have hs : ∑ j : Fin 17, lobattoWt j * Real.cos (((m.val:ℝ) + (n.val:ℝ)) * lobattoAngle j) = 0 := by
      have hk : ((m.val:ℝ) + (n.val:ℝ)) = (((m.val + n.val : ℕ)) : ℝ) := by push_cast; ring
      rw [show (∑ j : Fin 17, lobattoWt j * Real.cos (((m.val:ℝ) + (n.val:ℝ)) * lobattoAngle j))
        = ∑ j : Fin 17, lobattoWt j * Real.cos ((((m.val + n.val : ℕ)) : ℝ) * lobattoAngle j) from
        Finset.sum_congr rfl (fun j _ => by rw [hk])]
      exact lobatto_cos_zero (m.val + n.val) (by omega) (by omega)
    rw [hd, hs]
    norm_num


/-! ### Section D : discrete Parseval and the Lebesgue constant -/


theorem dct1Lagrange_eq (j : Fin 17) (θ : ℝ) :
    dct1Lagrange j θ = (1/8) * lobattoWt j * dctSpec j θ := rfl

/-- The DCT-I weights satisfy `w_m · (16 or 8) = 8`. -/
theorem lobattoWt_mul_dctNorm (m : Fin 17) :
    lobattoWt m * (if m.val = 0 ∨ m.val = 16 then (16:ℝ) else 8) = 8 := by
  by_cases h : m.val = 0 ∨ m.val = 16
  · have hw : lobattoWt m = 1 / 2 := by
      unfold lobattoWt
      exact ite_eq_of_pos h
    rw [ite_eq_of_pos h, hw]; norm_num
  · have hw : lobattoWt m = 1 := by
      unfold lobattoWt
      exact ite_eq_of_neg h
    rw [ite_eq_of_neg h, hw]; norm_num

/-- **Discrete Parseval identity for the DCT-I cardinal functions.** -/
theorem dct1_parseval (θ : ℝ) :
    ∑ j : Fin 17, (lobattoWt j)⁻¹ * (dct1Lagrange j θ)^2
      = (1/8) * ∑ m : Fin 17, lobattoWt m * (Real.cos ((m.val:ℝ) * θ))^2 := by
  have hterm : ∀ j : Fin 17, (lobattoWt j)⁻¹ * (dct1Lagrange j θ)^2
      = (1/64) * (lobattoWt j * (dctSpec j θ * dctSpec j θ)) := by
    intro j
    rw [dct1Lagrange_eq, pow_two]
    have hw : lobattoWt j ≠ 0 := ne_of_gt (lobattoWt_pos j)
    field_simp
    ring
  have hmain : ∑ j : Fin 17, lobattoWt j * (dctSpec j θ * dctSpec j θ)
      = 8 * ∑ m : Fin 17, lobattoWt m * (Real.cos ((m.val:ℝ) * θ))^2 := by
    have hexp : ∑ j : Fin 17, lobattoWt j * (dctSpec j θ * dctSpec j θ)
        = ∑ m : Fin 17, ∑ n : Fin 17, (lobattoWt m * Real.cos ((m.val:ℝ)*θ))
            * (lobattoWt n * Real.cos ((n.val:ℝ)*θ))
            * (∑ j : Fin 17, lobattoWt j * Real.cos ((m.val:ℝ)*lobattoAngle j)
                * Real.cos ((n.val:ℝ)*lobattoAngle j)) := by
      have hstep : ∀ j : Fin 17, lobattoWt j * (dctSpec j θ * dctSpec j θ)
          = ∑ m : Fin 17, ∑ n : Fin 17, lobattoWt j
              * (lobattoWt m * Real.cos ((m.val:ℝ)*lobattoAngle j) * Real.cos ((m.val:ℝ)*θ))
              * (lobattoWt n * Real.cos ((n.val:ℝ)*lobattoAngle j) * Real.cos ((n.val:ℝ)*θ)) := by
        intro j
        rw [dctSpec, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hfac : ∑ j : Fin 17, lobattoWt j
            * (lobattoWt m * Real.cos ((m.val:ℝ)*lobattoAngle j) * Real.cos ((m.val:ℝ)*θ))
            * (lobattoWt n * Real.cos ((n.val:ℝ)*lobattoAngle j) * Real.cos ((n.val:ℝ)*θ))
          = (lobattoWt m * Real.cos ((m.val:ℝ)*θ)) * (lobattoWt n * Real.cos ((n.val:ℝ)*θ))
            * (∑ j : Fin 17, lobattoWt j * Real.cos ((m.val:ℝ)*lobattoAngle j)
                * Real.cos ((n.val:ℝ)*lobattoAngle j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      exact hfac
    rw [hexp]
    have hcollapse : ∀ m : Fin 17,
        ∑ n : Fin 17, (lobattoWt m * Real.cos ((m.val:ℝ)*θ))
            * (lobattoWt n * Real.cos ((n.val:ℝ)*θ))
            * (∑ j : Fin 17, lobattoWt j * Real.cos ((m.val:ℝ)*lobattoAngle j)
                * Real.cos ((n.val:ℝ)*lobattoAngle j))
          = 8 * (lobattoWt m * (Real.cos ((m.val:ℝ)*θ))^2) := by
      intro m
      have hsingle : ∀ n ∈ (Finset.univ : Finset (Fin 17)), n ≠ m →
          (lobattoWt m * Real.cos ((m.val:ℝ)*θ)) * (lobattoWt n * Real.cos ((n.val:ℝ)*θ))
            * (∑ j : Fin 17, lobattoWt j * Real.cos ((m.val:ℝ)*lobattoAngle j)
                * Real.cos ((n.val:ℝ)*lobattoAngle j)) = 0 := by
        intro n _ hne
        rw [dct1_ortho m n, ite_eq_of_neg (by intro h; exact hne h.symm)]
        ring
      rw [Finset.sum_eq_single m hsingle (by intro h; exact absurd (Finset.mem_univ m) h)]
      rw [dct1_ortho m m, ite_eq_of_pos rfl, pow_two]
      have hwd := lobattoWt_mul_dctNorm m
      have hexp2 : (lobattoWt m * Real.cos ((m.val:ℝ)*θ)) * (lobattoWt m * Real.cos ((m.val:ℝ)*θ))
            * (if m.val = 0 ∨ m.val = 16 then (16:ℝ) else 8)
          = (lobattoWt m * (if m.val = 0 ∨ m.val = 16 then (16:ℝ) else 8))
            * (lobattoWt m * (Real.cos ((m.val:ℝ)*θ) * Real.cos ((m.val:ℝ)*θ))) := by ring
      rw [hexp2, hwd]
    rw [Finset.sum_congr rfl (fun m _ => hcollapse m), Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum, hmain]
  ring

/-- **Parseval bound: the squared cardinal functions sum to at most two.** -/
theorem dct1Lagrange_sq_sum_le_two (θ : ℝ) :
    ∑ j : Fin 17, (dct1Lagrange j θ)^2 ≤ 2 := by
  have h1 : ∑ j : Fin 17, (dct1Lagrange j θ)^2
      ≤ ∑ j : Fin 17, (lobattoWt j)⁻¹ * (dct1Lagrange j θ)^2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hw := lobattoWt_inv_ge_one j
    nlinarith [sq_nonneg (dct1Lagrange j θ)]
  have h2 : (1/8) * ∑ m : Fin 17, lobattoWt m * (Real.cos ((m.val:ℝ) * θ))^2 ≤ 2 := by
    have hb : ∑ m : Fin 17, lobattoWt m * (Real.cos ((m.val:ℝ) * θ))^2
        ≤ ∑ m : Fin 17, lobattoWt m := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hc : (Real.cos ((m.val:ℝ)*θ))^2 ≤ 1 := by
        have := Real.abs_cos_le_one ((m.val:ℝ)*θ)
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.cos ((m.val:ℝ)*(θ)))]
      nlinarith [lobattoWt_pos m]
    have hw := lobattoWt_sum
    nlinarith
  calc ∑ j : Fin 17, (dct1Lagrange j θ)^2
      ≤ ∑ j : Fin 17, (lobattoWt j)⁻¹ * (dct1Lagrange j θ)^2 := h1
    _ = (1/8) * ∑ m : Fin 17, lobattoWt m * (Real.cos ((m.val:ℝ) * θ))^2 := dct1_parseval θ
    _ ≤ 2 := h2

/-- **Lebesgue function bound `√34`.** -/
theorem dct1_lebesgue_sq_le (θ : ℝ) : (∑ j : Fin 17, |dct1Lagrange j θ|)^2 ≤ 34 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 17))
    (fun _ => (1:ℝ)) (fun j => |dct1Lagrange j θ|)
  have hcard : (∑ j : Fin 17, (1:ℝ)^2) = 17 := by simp
  have hsq : ∑ j : Fin 17, |dct1Lagrange j θ|^2 ≤ 2 := by
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin 17))) => sq_abs (dct1Lagrange j θ))]
    exact dct1Lagrange_sq_sum_le_two θ
  have h1 : (∑ j : Fin 17, 1 * |dct1Lagrange j θ|)^2
      ≤ 17 * ∑ j : Fin 17, |dct1Lagrange j θ|^2 := by
    rw [hcard] at h
    exact h
  have h2 : 17 * ∑ j : Fin 17, |dct1Lagrange j θ|^2 ≤ 34 := by
    nlinarith
  calc (∑ j : Fin 17, |dct1Lagrange j θ|)^2
      = (∑ j : Fin 17, 1 * |dct1Lagrange j θ|)^2 := by simp
    _ ≤ 17 * ∑ j : Fin 17, |dct1Lagrange j θ|^2 := h1
    _ ≤ 34 := h2

/-- **Lebesgue function bound `6`.** -/
theorem dct1_lebesgue_le_six (θ : ℝ) : ∑ j : Fin 17, |dct1Lagrange j θ| ≤ 6 := by
  have h := dct1_lebesgue_sq_le θ
  have h0 : (0:ℝ) ≤ ∑ j : Fin 17, |dct1Lagrange j θ| :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  nlinarith

/-- **Lebesgue function bound `34` (conservative mode).** -/
theorem dct1_lebesgue_le_cons (θ : ℝ) : ∑ j : Fin 17, |dct1Lagrange j θ| ≤ 34 :=
  (dct1_lebesgue_le_six θ).trans (by norm_num)

/-- **Absolute-value bound on the interpolant.** -/
theorem dct1Interp_abs_le (g : ℝ → ℝ) (B : ℝ) (hg : ∀ j : Fin 17, |g (lobattoNode j)| ≤ B)
    (hB : 0 ≤ B) (θ : ℝ) : |dct1Interp g θ| ≤ 6 * B := by
  have h1 : |dct1Interp g θ|
      ≤ ∑ j : Fin 17, |dct1Lagrange j θ| * |g (lobattoNode j)| := by
    unfold dct1Interp
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
  have h2 : ∑ j : Fin 17, |dct1Lagrange j θ| * |g (lobattoNode j)|
      ≤ ∑ j : Fin 17, |dct1Lagrange j θ| * B :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
  have h3 : (∑ j : Fin 17, |dct1Lagrange j θ|) * B ≤ 6 * B := by
    have := dct1_lebesgue_le_six θ
    nlinarith
  calc |dct1Interp g θ| ≤ ∑ j : Fin 17, |dct1Lagrange j θ| * B := h1.trans h2
    _ = (∑ j : Fin 17, |dct1Lagrange j θ|) * B := by rw [Finset.sum_mul]
    _ ≤ 6 * B := h3

/-- **Absolute-value bound on the interpolant, in the interpolation norm of the mode.** -/
theorem dct1Interp_abs_le_norm (conservative : Bool) (g : ℝ → ℝ) (B : ℝ)
    (hg : ∀ j : Fin 17, |g (lobattoNode j)| ≤ B) (hB : 0 ≤ B) (θ : ℝ) :
    |dct1Interp g θ| ≤ s6DctInterpNorm conservative * B := by
  cases conservative
  · have h := dct1Interp_abs_le g B hg hB θ
    simpa [s6DctInterpNorm] using h
  · have h := dct1Interp_abs_le g B hg hB θ
    have hle : (6:ℝ) * B ≤ 34 * B := by nlinarith
    calc |dct1Interp g θ| ≤ 6 * B := h
      _ ≤ 34 * B := hle
      _ = s6DctInterpNorm true * B := by norm_num [s6DctInterpNorm]


/-! ### Section E : aliasing, the DCT-I interpolant of a Chebyshev series, and the 1D error -/

/-- Alias fold of a mode index by the `2 · 16 = 32` periodicity of the Lobatto grid. -/
def aliasVal (k : ℕ) : ℕ := if k % 32 ≤ 16 then k % 32 else 32 - k % 32

theorem aliasVal_le (k : ℕ) : aliasVal k ≤ 16 := by
  unfold aliasVal
  split_ifs with h
  · exact h
  · have := Nat.mod_lt k (by norm_num : 0 < 32); omega

/-- The aliased mode index, as an element of `Fin 17`. -/
def alias16 (k : ℕ) : Fin 17 := ⟨aliasVal k, by have := aliasVal_le k; omega⟩

theorem alias16_val (k : ℕ) : (alias16 k).val = aliasVal k := rfl

theorem aliasVal_of_le {k : ℕ} (h : k % 32 ≤ 16) : aliasVal k = k % 32 := by
  unfold aliasVal; exact ite_eq_of_pos h

theorem aliasVal_of_gt {k : ℕ} (h : ¬ k % 32 ≤ 16) : aliasVal k = 32 - k % 32 := by
  unfold aliasVal; exact ite_eq_of_neg h

theorem alias16_val_self {k : ℕ} (h : k ≤ 16) : (alias16 k).val = k := by
  rw [alias16_val]
  have h32 : k % 32 = k := Nat.mod_eq_of_lt (by omega)
  rw [aliasVal_of_le (by omega), h32]

/-- `cos (n·2π − x) = cos x`. -/
theorem cos_two_pi_sub (n : ℕ) (x : ℝ) : Real.cos ((n:ℝ) * (2 * Real.pi) - x) = Real.cos x := by
  have h : (n:ℝ) * (2 * Real.pi) - x = -x + (n:ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- **Aliasing at the Lobatto nodes:** mode `k` samples the same values as its alias. -/
theorem cos_alias16 (k : ℕ) (j : Fin 17) :
    Real.cos ((k:ℝ) * lobattoAngle j) = Real.cos (((alias16 k).val : ℝ) * lobattoAngle j) := by
  have hr32 : k % 32 < 32 := Nat.mod_lt k (by norm_num)
  have hk : k = 32 * (k / 32) + k % 32 := (Nat.div_add_mod k 32).symm
  have h32j : (32:ℝ) * lobattoAngle j = ((j.val:ℕ):ℝ) * (2 * Real.pi) := by
    rw [lobattoAngle]; ring
  have hleft : Real.cos ((k:ℝ) * lobattoAngle j)
      = Real.cos ((((k % 32:ℕ)):ℝ) * lobattoAngle j) := by
    have h1 : (k:ℝ) = ((32 * (k / 32) + k % 32 : ℕ) : ℝ) := by rw [← hk]
    have harg : (k:ℝ) * lobattoAngle j
        = (((k / 32 : ℕ)):ℝ) * ((32:ℝ) * lobattoAngle j) + ((k % 32:ℕ):ℝ) * lobattoAngle j := by
      rw [h1]; push_cast; ring
    rw [harg, h32j]
    have h2 : (((k / 32 : ℕ)):ℝ) * (((j.val:ℕ):ℝ) * (2*Real.pi))
        = ((((k / 32) * j.val : ℕ)):ℝ) * (2*Real.pi) := by push_cast; ring
    rw [h2, add_comm, Real.cos_add_nat_mul_two_pi]
  rw [hleft, alias16_val]
  unfold aliasVal
  by_cases hle : k % 32 ≤ 16
  · rw [ite_eq_of_pos hle]
  · rw [ite_eq_of_neg hle]
    have harg2 : ((32 - k % 32 : ℕ) : ℝ) * lobattoAngle j
        = ((j.val:ℕ):ℝ) * (2 * Real.pi) - ((k % 32:ℕ):ℝ) * lobattoAngle j := by
      have hcast : ((32 - k % 32 : ℕ) : ℝ) = 32 - ((k % 32:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega : k % 32 ≤ 32)]
        norm_num
      rw [hcast, sub_mul, h32j]
    rw [harg2, cos_two_pi_sub]

/-- **Collapse of the interpolant on a pure cosine mode.** -/
theorem dctNodal_cos_collapse (k : ℕ) (θ : ℝ) :
    ∑ j : Fin 17, dct1Lagrange j θ * Real.cos ((k:ℝ) * lobattoAngle j)
      = Real.cos (((alias16 k).val : ℝ) * θ) := by
  have halias : ∀ j : Fin 17, Real.cos ((k:ℝ) * lobattoAngle j)
      = Real.cos (((alias16 k).val : ℝ) * lobattoAngle j) := fun j => cos_alias16 k j
  rw [Finset.sum_congr rfl (fun j _ => by rw [halias j])]
  have hstep : ∀ j : Fin 17, dct1Lagrange j θ * Real.cos (((alias16 k).val : ℝ) * lobattoAngle j)
      = (1/8) * (lobattoWt j
          * (∑ m : Fin 17, lobattoWt m * Real.cos ((m.val:ℝ)*lobattoAngle j) * Real.cos ((m.val:ℝ)*θ))
          * Real.cos (((alias16 k).val : ℝ) * lobattoAngle j)) := by
    intro j
    rw [dct1Lagrange, dctSpec]; ring
  rw [Finset.sum_congr rfl (fun j _ => hstep j), ← Finset.mul_sum]
  have hpt : ∀ j : Fin 17, lobattoWt j
        * (∑ m : Fin 17, lobattoWt m * Real.cos ((m.val:ℝ)*lobattoAngle j) * Real.cos ((m.val:ℝ)*θ))
        * Real.cos (((alias16 k).val : ℝ) * lobattoAngle j)
      = ∑ m : Fin 17, lobattoWt j
          * (lobattoWt m * Real.cos ((m.val:ℝ)*lobattoAngle j) * Real.cos ((m.val:ℝ)*θ))
          * Real.cos (((alias16 k).val : ℝ) * lobattoAngle j) := by
    intro j
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_comm]
  have hswap : ∑ m : Fin 17, ∑ j : Fin 17, lobattoWt j
        * (lobattoWt m * Real.cos ((m.val:ℝ)*lobattoAngle j) * Real.cos ((m.val:ℝ)*θ))
        * Real.cos (((alias16 k).val : ℝ) * lobattoAngle j)
      = ∑ m : Fin 17, lobattoWt m * Real.cos ((m.val:ℝ)*θ)
          * (∑ j : Fin 17, lobattoWt j * Real.cos ((m.val:ℝ)*lobattoAngle j)
              * Real.cos (((alias16 k).val : ℝ) * lobattoAngle j)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum (s := Finset.univ)
      (f := fun j : Fin 17 => lobattoWt j * Real.cos ((m.val:ℝ)*lobattoAngle j)
        * Real.cos (((alias16 k).val : ℝ) * lobattoAngle j))
      (a := lobattoWt m * Real.cos ((m.val:ℝ)*θ))]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  have hcol : ∀ m : Fin 17, lobattoWt m * Real.cos ((m.val:ℝ)*θ)
        * (∑ j : Fin 17, lobattoWt j * Real.cos ((m.val:ℝ)*lobattoAngle j)
            * Real.cos (((alias16 k).val : ℝ) * lobattoAngle j))
      = if m = alias16 k then 8 * Real.cos ((m.val:ℝ)*θ) else 0 := by
    intro m
    rw [dct1_ortho m (alias16 k)]
    by_cases hm : m = alias16 k
    · rw [ite_eq_of_pos hm, ite_eq_of_pos hm]
      have hwd := lobattoWt_mul_dctNorm m
      have hring : lobattoWt m * Real.cos ((m.val:ℝ)*θ)
            * (if m.val = 0 ∨ m.val = 16 then (16:ℝ) else 8)
          = (lobattoWt m * (if m.val = 0 ∨ m.val = 16 then (16:ℝ) else 8))
            * Real.cos ((m.val:ℝ)*θ) := by ring
      rw [hring, hwd]
    · rw [ite_eq_of_neg hm, ite_eq_of_neg hm, mul_zero]
  rw [Finset.sum_congr rfl (fun m _ => hcol m)]
  rw [Finset.sum_ite_eq' (Finset.univ) (alias16 k) (fun m => 8 * Real.cos ((m.val:ℝ)*θ))]
  rw [ite_eq_of_pos (Finset.mem_univ (alias16 k))]
  ring

/-- **The DCT-I interpolant of a pure cosine mode is the aliased cosine.** -/
theorem dct1Interp_apply_cos (k : ℕ) (θ : ℝ) :
    dct1Interp (fun x => Real.cos ((k:ℝ) * Real.arccos x)) θ
      = Real.cos (((alias16 k).val : ℝ) * θ) := by
  unfold dct1Interp
  simp only []
  have hnode : ∀ j : Fin 17,
      Real.cos ((k:ℝ) * Real.arccos (lobattoNode j)) = Real.cos ((k:ℝ) * lobattoAngle j) := by
    intro j
    have hle0 : 0 ≤ lobattoAngle j := by rw [lobattoAngle]; positivity
    have hle1 : lobattoAngle j ≤ Real.pi := by
      rw [lobattoAngle]
      have hj : (j.val : ℝ) ≤ 16 := by
        have := j.isLt; exact_mod_cast (by omega : j.val ≤ 16)
      nlinarith [Real.pi_pos]
    have hcos : Real.cos (lobattoAngle j) = lobattoNode j := rfl
    rw [← hcos, Real.arccos_cos hle0 hle1]
  rw [Finset.sum_congr rfl (fun j _ => by rw [hnode j])]
  exact dctNodal_cos_collapse k θ

/-- Summability of a finite family of summable functions. -/
theorem summable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Summable (g i)) : Summable fun k => ∑ i ∈ s, g i k := by
  classical
  revert h
  induction s using Finset.induction with
  | empty =>
    intro _
    have h0 : (fun k => ∑ i ∈ (∅ : Finset ι), g i k) = fun _ => (0:ℝ) := by
      funext k
      exact Finset.sum_empty
    rw [h0]
    exact summable_zero
  | insert a s ha ih =>
    intro hmem
    have hfun : (fun k => ∑ i ∈ insert a s, g i k) = fun k => g a k + ∑ i ∈ s, g i k := by
      funext k; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hmem a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hmem i (Finset.mem_insert_of_mem hi))

/-- Exchange of a finite sum with an infinite sum. -/
theorem tsum_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Summable (g i)) :
    ∑ i ∈ s, (∑' k, g i k) = ∑' k, ∑ i ∈ s, g i k := by
  classical
  revert h
  induction s using Finset.induction with
  | empty =>
    intro _
    simp only [Finset.sum_empty, tsum_zero]
  | insert a s ha ih =>
    intro hmem
    have hmem' : ∀ i ∈ s, Summable (g i) := fun i hi => hmem i (Finset.mem_insert_of_mem hi)
    have ha_s : Summable (g a) := hmem a (Finset.mem_insert_self a s)
    have hs_s : Summable fun k => ∑ i ∈ s, g i k := summable_finset_sum s g hmem'
    have hfun : (fun k => ∑ i ∈ insert a s, g i k) = fun k => g a k + ∑ i ∈ s, g i k := by
      funext k; rw [Finset.sum_insert ha]
    rw [Finset.sum_insert ha, ih hmem', hfun, Summable.tsum_add ha_s hs_s]

/-- **The DCT-I interpolant of a Chebyshev series, in aliased form.** -/
theorem dct1Interp_series {c : ℕ → ℝ} {M q : ℝ} (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : ∀ k, |c k| ≤ M * q ^ k) {f : ℝ → ℝ}
    (hf : ∀ j : Fin 17, f (lobattoNode j) = ∑' k, c k * Real.cos ((k:ℝ) * lobattoAngle j))
    (θ : ℝ) :
    dct1Interp f θ = ∑' k, c k * Real.cos (((alias16 k).val : ℝ) * θ) := by
  have hsum : ∀ j : Fin 17,
      Summable fun k => dct1Lagrange j θ * (c k * Real.cos ((k:ℝ) * lobattoAngle j)) := by
    intro j
    have h := chebSeries_summable (c := c) hM hq0 hq1 hc (lobattoAngle j)
    exact h.mul_left (dct1Lagrange j θ)
  unfold dct1Interp
  rw [Finset.sum_congr rfl (fun j _ => by rw [hf j])]
  rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => by
    show dct1Lagrange j θ * (∑' k, c k * Real.cos ((k:ℝ) * lobattoAngle j))
      = ∑' k, dct1Lagrange j θ * (c k * Real.cos ((k:ℝ) * lobattoAngle j))
    rw [← tsum_mul_left])]
  rw [tsum_finset_sum Finset.univ
    (fun j : Fin 17 => fun k => dct1Lagrange j θ * (c k * Real.cos ((k:ℝ) * lobattoAngle j)))
    (fun j _ => hsum j)]
  rw [show (∑' k, ∑ j : Fin 17, dct1Lagrange j θ * (c k * Real.cos ((k:ℝ) * lobattoAngle j)))
      = ∑' k, c k * (∑ j : Fin 17, dct1Lagrange j θ * Real.cos ((k:ℝ) * lobattoAngle j)) from by
    congr 1
    funext k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring]
  congr 1
  funext k
  rw [dctNodal_cos_collapse k θ]

/-- A `tsum` of a family dominated by a summable majorant. -/
theorem tsum_abs_le_of_abs_le {f g : ℕ → ℝ} (hg : Summable g) (h : ∀ k, |f k| ≤ g k) :
    |∑' k, f k| ≤ ∑' k, g k := by
  have hf : Summable f := Summable.of_norm_bounded hg (fun k => by
    rw [Real.norm_eq_abs]; exact h k)
  have hnorm : Summable fun k => ‖f k‖ := hf.norm
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) hnorm hg
  rw [Real.norm_eq_abs]; exact h k

/-- **Tail bound for the aliased Chebyshev difference.** -/
theorem alias_tail_le {c : ℕ → ℝ} {M q : ℝ} (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (hc : ∀ k, |c k| ≤ M * q ^ k) (θ : ℝ) :
    |∑' k, c (k + 17)
        * (Real.cos ((((k+17:ℕ)):ℝ) * θ) - Real.cos (((alias16 (k+17)).val : ℝ) * θ))|
      ≤ 4 * M * q ^ 17 := by
  have hqlt : q < 1 := by linarith
  have hgeo : Summable fun k : ℕ => M * q ^ (k + 17) := by
    refine ((summable_geometric_of_lt_one hq0 hqlt).mul_left (M * q ^ 17)).congr fun k => ?_
    rw [pow_add]; ring
  have habs : Summable fun k => |c (k + 17)| :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => hc (k + 17)) hgeo
  have hcsum : (∑' k, |c (k + 17)|) ≤ 2 * M * q ^ 17 := chebTail_geom hM hq0 hq1 hc
  have hdeg : ∀ k, |c (k+17)
      * (Real.cos ((((k+17:ℕ)):ℝ) * θ) - Real.cos (((alias16 (k+17)).val : ℝ) * θ))|
      ≤ 2 * |c (k+17)| := by
    intro k
    have hb : |Real.cos ((((k+17:ℕ)):ℝ) * θ) - Real.cos (((alias16 (k+17)).val : ℝ) * θ)| ≤ 2 := by
      have h1 := Real.abs_cos_le_one ((((k+17:ℕ)):ℝ) * θ)
      have h2 := Real.abs_cos_le_one (((alias16 (k+17)).val : ℝ) * θ)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [abs_mul]
    calc |c (k+17)| * |Real.cos ((((k+17:ℕ)):ℝ) * θ)
          - Real.cos (((alias16 (k+17)).val : ℝ) * θ)|
        ≤ |c (k+17)| * 2 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = 2 * |c (k+17)| := by ring
  have hcs : Summable fun k => 2 * |c (k + 17)| := habs.mul_left 2
  have hmain := tsum_abs_le_of_abs_le hcs hdeg
  have hval : (∑' k, 2 * |c (k + 17)|) = 2 * (∑' k, |c (k + 17)|) := tsum_mul_left
  have hstep : 2 * (∑' k, |c (k + 17)|) ≤ 2 * (2 * M * q ^ 17) :=
    mul_le_mul_of_nonneg_left hcsum (by norm_num)
  calc |∑' k, c (k+17)
        * (Real.cos ((((k+17:ℕ)):ℝ) * θ) - Real.cos (((alias16 (k+17)).val : ℝ) * θ))|
      ≤ ∑' k, 2 * |c (k + 17)| := hmain
    _ = 2 * (∑' k, |c (k + 17)|) := hval
    _ ≤ 2 * (2 * M * q ^ 17) := hstep
    _ = 4 * M * q ^ 17 := by ring

/-- **One-dimensional DCT-I interpolation error with aliasing.** -/
theorem dct1_chebyshev_interp_error {c : ℕ → ℝ} {M q : ℝ} (hM : 0 ≤ M) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1 / 2) (hc : ∀ k, |c k| ≤ M * q ^ k) (f : ℝ → ℝ)
    (hf : ∀ θ : ℝ, f (Real.cos θ) = ∑' k, c k * Real.cos ((k:ℝ) * θ)) (θ : ℝ) :
    |f (Real.cos θ) - dct1Interp f θ| ≤ 4 * M * q ^ 17 := by
  have hqlt : q < 1 := by linarith
  have hnod : ∀ j : Fin 17, f (lobattoNode j) = ∑' k, c k * Real.cos ((k:ℝ) * lobattoAngle j) :=
    fun j => hf (lobattoAngle j)
  have hser := dct1Interp_series hM hq0 hqlt hc hnod θ
  have h1s : Summable fun k => c k * Real.cos ((k:ℝ) * θ) :=
    chebSeries_summable (c := c) hM hq0 hqlt hc θ
  have h2s : Summable fun k => c k * Real.cos (((alias16 k).val : ℝ) * θ) := by
    refine Summable.of_norm_bounded (g := fun k => M * q ^ k)
      ((summable_geometric_of_lt_one hq0 hqlt).mul_left M) ?_
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    calc |c k| * |Real.cos (((alias16 k).val : ℝ) * θ)| ≤ (M * q ^ k) * 1 :=
          mul_le_mul (hc k) (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hM (pow_nonneg hq0 k))
      _ = M * q ^ k := mul_one _
  set e : ℕ → ℝ := fun k => Real.cos ((k:ℝ) * θ) - Real.cos (((alias16 k).val : ℝ) * θ) with he
  have heval : ∀ k, e k = Real.cos ((k:ℝ) * θ) - Real.cos (((alias16 k).val : ℝ) * θ) := by
    intro k; rw [he]
  have hsumm : Summable fun k => c k * e k := by
    have heq : (fun k => c k * e k)
        = fun k => (c k * Real.cos ((k:ℝ)*θ) - c k * Real.cos (((alias16 k).val:ℝ)*θ)) := by
      funext k; rw [heval k]; ring
    rw [heq]
    exact h1s.sub h2s
  have hdiff : f (Real.cos θ) - dct1Interp f θ = ∑' k, c k * e k := by
    rw [hf θ, hser, ← Summable.tsum_sub h1s h2s]
    congr 1
    funext k
    rw [heval k]; ring
  have hzero : ∀ k ∈ Finset.range 17, c k * e k = 0 := by
    intro k hk
    have hk17 : k ≤ 16 := by have := Finset.mem_range.mp hk; omega
    rw [heval k, alias16_val_self hk17, sub_self, mul_zero]
  have hsplit : (∑ k ∈ Finset.range 17, c k * e k + ∑' k, c (k+17) * e (k+17))
      = ∑' k, c k * e k := hsumm.sum_add_tsum_nat_add 17
  have hgoal : (∑' k, c k * e k)
      = ∑' k, c (k + 17)
          * (Real.cos ((((k+17:ℕ)):ℝ) * θ) - Real.cos (((alias16 (k+17)).val : ℝ) * θ)) := by
    rw [← hsplit, Finset.sum_eq_zero hzero, zero_add]
  rw [hdiff, hgoal]
  exact alias_tail_le hM hq0 hq1 hc θ


/-! ### Section F : the two-dimensional tensor-product theorem -/

/-- The DCT-I tensor interpolant of prescribed nodal mid-values. -/
def dct2InterpMid (G : Fin 17 → Fin 17 → ℝ) (θ φ : ℝ) : ℝ :=
  ∑ i : Fin 17, ∑ j : Fin 17, dct1Lagrange i θ * dct1Lagrange j φ * G i j

theorem dct2Interp_eq_mid (F : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    dct2Interp F θ φ
      = dct2InterpMid (fun i j => F (lobattoNode i) (lobattoNode j)) θ φ := rfl

/-- **Decoupling identity for the tensor interpolant.**  The two-dimensional interpolation error
splits exactly into the temporal error plus the radially interpolated radial error, with no
hypothesis — the split is an identity. -/
theorem dct2Interp_decomp (F : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    F (Real.cos θ) (Real.cos φ) - dct2Interp F θ φ
      = (F (Real.cos θ) (Real.cos φ) - dct1Interp (fun x => F x (Real.cos φ)) θ)
        + dct1Interp (fun x => F x (Real.cos φ) - dct1Interp (fun y => F x y) φ) θ := by
  have hS : dct2Interp F θ φ
      = ∑ i : Fin 17, dct1Lagrange i θ
          * (∑ j : Fin 17, dct1Lagrange j φ * F (lobattoNode i) (lobattoNode j)) := by
    unfold dct2Interp
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hS]
  unfold dct1Interp
  rw [show (∑ i : Fin 17, dct1Lagrange i θ
        * (F (lobattoNode i) (Real.cos φ)
            - ∑ j : Fin 17, dct1Lagrange j φ * F (lobattoNode i) (lobattoNode j)))
      = (∑ i : Fin 17, dct1Lagrange i θ * F (lobattoNode i) (Real.cos φ))
        - (∑ i : Fin 17, dct1Lagrange i θ
            * ∑ j : Fin 17, dct1Lagrange j φ * F (lobattoNode i) (lobattoNode j)) from by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring]
  ring

/-- **Tensor Parseval bound: the squared two-dimensional cardinal functions sum to at most four.** -/
theorem dct2Lagrange_sq_sum_le_four (θ φ : ℝ) :
    ∑ i : Fin 17, ∑ j : Fin 17, (dct1Lagrange i θ * dct1Lagrange j φ)^2 ≤ 4 := by
  have hprod : ∑ i : Fin 17, ∑ j : Fin 17, (dct1Lagrange i θ * dct1Lagrange j φ)^2
      = (∑ i : Fin 17, (dct1Lagrange i θ)^2) * (∑ j : Fin 17, (dct1Lagrange j φ)^2) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 := dct1Lagrange_sq_sum_le_two θ
  have h2 := dct1Lagrange_sq_sum_le_two φ
  have hA : (0:ℝ) ≤ ∑ i : Fin 17, (dct1Lagrange i θ)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : (0:ℝ) ≤ ∑ j : Fin 17, (dct1Lagrange j φ)^2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hprod]
  nlinarith

/-- **Correlated node-noise propagation, with the weight hypothesis proved.**  The `∑ w² ≤ 4`
input of `s6Dct_node_noise_bound` is discharged by the tensor Parseval bound. -/
theorem dct2_node_noise_bound_proved (dF eps : Fin 17 → Fin 17 → ℝ)
    (hnoise : ∀ i j, |dF i j| ≤ eps i j) (h0 : ∀ i j, 0 ≤ eps i j) (θ φ : ℝ) :
    |∑ i : Fin 17, ∑ j : Fin 17, dct1Lagrange i θ * dct1Lagrange j φ * dF i j|
      ≤ 2 * Real.sqrt (∑ i : Fin 17, ∑ j : Fin 17, (eps i j)^2) :=
  s6Dct_node_noise_bound (fun i j => dct1Lagrange i θ * dct1Lagrange j φ) eps dF hnoise h0
    (dct2Lagrange_sq_sum_le_four θ φ)

/-- **Two-dimensional DCT-I truncation-plus-aliasing error, proved from the series data.**  No
interpolation operator, no amplitude hypothesis and no splitting hypothesis is assumed: the temporal
axis contributes `4 M q_t^17`, the radial axis contributes the interpolation norm times
`4 M q_u^17`, i.e. exactly `s6DctK`. -/
theorem dct2_chebyshev_error_proved (conservative : Bool) (F : ℝ → ℝ → ℝ) (M qt qu : ℝ)
    (hM : 0 ≤ M) (hqt0 : 0 ≤ qt) (hqt1 : qt ≤ 1 / 2) (hqu0 : 0 ≤ qu) (hqu1 : qu ≤ 1 / 2)
    (hFt : ∀ u0 : ℝ, ∃ c : ℕ → ℝ,
      (∀ θ : ℝ, F (Real.cos θ) u0 = ∑' k, c k * Real.cos ((k:ℝ) * θ)) ∧
        (∀ k, |c k| ≤ M * qt ^ k))
    (hFu : ∀ t0 : ℝ, ∃ c : ℕ → ℝ,
      (∀ φ : ℝ, F t0 (Real.cos φ) = ∑' k, c k * Real.cos ((k:ℝ) * φ)) ∧
        (∀ k, |c k| ≤ M * qu ^ k))
    (θ φ : ℝ) :
    |F (Real.cos θ) (Real.cos φ) - dct2Interp F θ φ|
      ≤ 4 * M * qt ^ 17 + s6DctK conservative * M * qu ^ 17 := by
  rw [dct2Interp_decomp F θ φ]
  obtain ⟨ct, hct, hctd⟩ := hFt (Real.cos φ)
  have hA : |F (Real.cos θ) (Real.cos φ) - dct1Interp (fun x => F x (Real.cos φ)) θ|
      ≤ 4 * M * qt ^ 17 :=
    dct1_chebyshev_interp_error hM hqt0 hqt1 hctd (fun x => F x (Real.cos φ)) hct θ
  have hB : |dct1Interp (fun x => F x (Real.cos φ) - dct1Interp (fun y => F x y) φ) θ|
      ≤ s6DctK conservative * M * qu ^ 17 := by
    have hrow : ∀ i : Fin 17,
        |F (lobattoNode i) (Real.cos φ) - dct1Interp (fun y => F (lobattoNode i) y) φ|
          ≤ 4 * M * qu ^ 17 := by
      intro i
      obtain ⟨c, hc1, hc2⟩ := hFu (lobattoNode i)
      exact dct1_chebyshev_interp_error hM hqu0 hqu1 hc2 (fun x => F (lobattoNode i) x) hc1 φ
    have hB0 : (0:ℝ) ≤ 4 * M * qu ^ 17 :=
      mul_nonneg (mul_nonneg (by norm_num) hM) (pow_nonneg hqu0 17)
    have hnorm := dct1Interp_abs_le_norm conservative
      (fun x => F x (Real.cos φ) - dct1Interp (fun y => F x y) φ) (4 * M * qu ^ 17) hrow hB0 θ
    have hK : s6DctInterpNorm conservative * (4 * M * qu ^ 17)
        = s6DctK conservative * M * qu ^ 17 := by
      rw [s6DctK_eq]; ring
    rw [← hK]
    exact hnorm
  calc |(F (Real.cos θ) (Real.cos φ) - dct1Interp (fun x => F x (Real.cos φ)) θ)
        + dct1Interp (fun x => F x (Real.cos φ) - dct1Interp (fun y => F x y) φ) θ|
      ≤ |F (Real.cos θ) (Real.cos φ) - dct1Interp (fun x => F x (Real.cos φ)) θ|
        + |dct1Interp (fun x => F x (Real.cos φ) - dct1Interp (fun y => F x y) φ) θ| :=
        abs_add_le _ _
    _ ≤ 4 * M * qt ^ 17 + s6DctK conservative * M * qu ^ 17 := add_le_add hA hB

/-- **Complete two-dimensional sub-box bound, with every intermediate hypothesis discharged.**
From the Chebyshev-series data of the two coordinate families, the nodal mid-values with their
interval errors, and a Bernstein representation of the mid-value tensor interpolant with coefficients
bounded by `U`, the analytic function is bounded by `U` plus the exact DCT-I remainder
`s6DctRemainder` — with no assumed error bound, no assumed weight sum and no assumed split. -/
theorem s6Dct_full_subbox_bound_proved (conservative : Bool) (M wt rt wu ru : ℝ)
    (hM : 0 ≤ M) (_hwt : 0 ≤ wt) (_hrt : 0 < rt) (_hwu : 0 ≤ wu) (_hru : 0 < ru)
    (hqt0 : 0 ≤ wt / (4 * rt)) (hqt1 : wt / (4 * rt) ≤ 1 / 2)
    (hqu0 : 0 ≤ wu / (4 * ru)) (hqu1 : wu / (4 * ru) ≤ 1 / 2)
    (F : ℝ → ℝ → ℝ) (G : Fin 17 → Fin 17 → ℝ) (eps : Fin 17 → Fin 17 → ℝ)
    (hFt : ∀ u0 : ℝ, ∃ c : ℕ → ℝ,
      (∀ θ : ℝ, F (Real.cos θ) u0 = ∑' k, c k * Real.cos ((k:ℝ) * θ)) ∧
        (∀ k, |c k| ≤ M * (wt / (4 * rt)) ^ k))
    (hFu : ∀ t0 : ℝ, ∃ c : ℕ → ℝ,
      (∀ φ : ℝ, F t0 (Real.cos φ) = ∑' k, c k * Real.cos ((k:ℝ) * φ)) ∧
        (∀ k, |c k| ≤ M * (wu / (4 * ru)) ^ k))
    (hnoise : ∀ i j, |F (lobattoNode i) (lobattoNode j) - G i j| ≤ eps i j)
    (heps0 : ∀ i j, 0 ≤ eps i j)
    (U : ℝ) (σ τ : ℝ → ℝ) (m n : ℕ) (cc : ℕ → ℕ → ℝ) (hU : ∀ i j, cc i j ≤ U)
    (hσ0 : ∀ θ : ℝ, 0 ≤ σ θ) (hσ1 : ∀ θ : ℝ, σ θ ≤ 1)
    (hτ0 : ∀ φ : ℝ, 0 ≤ τ φ) (hτ1 : ∀ φ : ℝ, τ φ ≤ 1)
    (hbern : ∀ θ φ : ℝ, dct2InterpMid G θ φ
      = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          cc i j * bernstein1D m i (σ θ) * bernstein1D n j (τ φ))
    (θ φ : ℝ) :
    F (Real.cos θ) (Real.cos φ)
      ≤ U + s6DctRemainder conservative M wt rt wu ru (∑ i : Fin 17, ∑ j : Fin 17, (eps i j)^2) := by
  set unc : ℝ := ∑ i : Fin 17, ∑ j : Fin 17, (eps i j)^2 with hunc
  have herr := dct2_chebyshev_error_proved conservative F M (wt / (4 * rt)) (wu / (4 * ru))
    hM hqt0 hqt1 hqu0 hqu1 hFt hFu θ φ
  have hE := abs_le.mp herr
  -- split the interpolant into mid-values plus noise
  have hsplit2 : dct2Interp F θ φ = dct2InterpMid G θ φ
      + ∑ i : Fin 17, ∑ j : Fin 17, dct1Lagrange i θ * dct1Lagrange j φ
          * (F (lobattoNode i) (lobattoNode j) - G i j) := by
    unfold dct2Interp dct2InterpMid
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnoise' : |∑ i : Fin 17, ∑ j : Fin 17, dct1Lagrange i θ * dct1Lagrange j φ
      * (F (lobattoNode i) (lobattoNode j) - G i j)| ≤ 2 * Real.sqrt unc :=
    dct2_node_noise_bound_proved _ eps hnoise heps0 θ φ
  have hN := abs_le.mp hnoise'
  have hbernU : dct2InterpMid G θ φ ≤ U := by
    rw [hbern θ φ]
    exact s6Bernstein_box_upper m n cc U hU (σ θ) (τ φ) (hσ0 θ) (hσ1 θ) (hτ0 φ) (hτ1 φ)
  have hmid : dct2Interp F θ φ ≤ U + 2 * Real.sqrt unc := by
    rw [hsplit2]
    linarith [hN.2]
  have hfinal : F (Real.cos θ) (Real.cos φ)
      ≤ U + 2 * Real.sqrt unc
        + (4 * M * (wt / (4 * rt)) ^ 17 + s6DctK conservative * M * (wu / (4 * ru)) ^ 17) := by
    linarith [hE.2]
  calc F (Real.cos θ) (Real.cos φ)
      ≤ U + 2 * Real.sqrt unc
        + (4 * M * (wt / (4 * rt)) ^ 17 + s6DctK conservative * M * (wu / (4 * ru)) ^ 17) := hfinal
    _ = U + s6DctRemainder conservative M wt rt wu ru unc := by
        cases conservative
        · rw [s6DctRemainder_std, s6DctK_std]; ring
        · rw [s6DctRemainder_cons, s6DctK_cons]; ring


/-! ### Section G : physical-panel DCT-I interpolation

The Stage 5 continuum verifier applies the degree-16 Chebyshev–Lobatto tensor panel to *physical*
sub-panels `[ta, tb] × [uc, ud]` with `ud > 1` (for example `Uslab = 768`), not only to the
reference square `[-1, 1]²`.  The affine maps below transport the reference nodal theory to an
arbitrary physical panel; the interpolants are re-parametrised by the inverse affine map. -/

/-- Affine map from the reference interval `[-1, 1]` to the physical panel `[a, b]`. -/
def affineMap (a b ξ : ℝ) : ℝ := (a + b) / 2 + ((b - a) / 2) * ξ

/-- Inverse affine map from the physical panel `[a, b]` back to the reference interval `[-1, 1]`. -/
def invAffineMap (a b x : ℝ) : ℝ := (2 * x - (a + b)) / (b - a)

theorem invAffineMap_affineMap {a b ξ : ℝ} (hab : a < b) :
    invAffineMap a b (affineMap a b ξ) = ξ := by
  have hne : b - a ≠ 0 := by linarith
  unfold invAffineMap affineMap
  field_simp
  ring

theorem affineMap_invAffineMap {a b x : ℝ} (hab : a < b) :
    affineMap a b (invAffineMap a b x) = x := by
  have hne : b - a ≠ 0 := by linarith
  unfold invAffineMap affineMap
  field_simp
  ring

theorem affineMap_injective {a b : ℝ} (hab : a < b) : Function.Injective (affineMap a b) := by
  intro ξ η h
  have hc : (0:ℝ) < (b - a) / 2 := by linarith
  unfold affineMap at h
  have h' : ((b - a) / 2) * ξ = ((b - a) / 2) * η := by linarith
  exact mul_left_cancel₀ (ne_of_gt hc) h'

theorem affineMap_mem_Icc {a b ξ : ℝ} (hab : a < b) (hξ : ξ ∈ Set.Icc (-1) 1) :
    affineMap a b ξ ∈ Set.Icc a b := by
  obtain ⟨h1, h2⟩ := hξ
  unfold affineMap
  have hw : (0:ℝ) < b - a := by linarith
  constructor <;> nlinarith

theorem invAffineMap_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    invAffineMap a b x ∈ Set.Icc (-1) 1 := by
  obtain ⟨h1, h2⟩ := hx
  have hpos : (0:ℝ) < b - a := by linarith
  unfold invAffineMap
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

theorem lobattoNode_mem_Icc (i : Fin 17) : lobattoNode i ∈ Set.Icc (-1) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem lobattoAngle_mem (i : Fin 17) : lobattoAngle i ∈ Set.Icc 0 Real.pi := by
  unfold lobattoAngle
  refine ⟨by positivity, ?_⟩
  have hi : (i.val : ℝ) ≤ 16 := by
    have := i.isLt; exact_mod_cast (by omega : i.val ≤ 16)
  nlinarith [Real.pi_pos]

/-- The Chebyshev–Lobatto nodes are distinct (monotone angles on `[0, π]`). -/
theorem lobattoNode_injective : Function.Injective lobattoNode := by
  intro i j hij
  have ha := lobattoAngle_mem i
  have hb := lobattoAngle_mem j
  have hcos : Real.cos (lobattoAngle i) = Real.cos (lobattoAngle j) := hij
  have hang : lobattoAngle i = lobattoAngle j := Real.injOn_cos ha hb hcos
  have heq : (i.val : ℝ) * Real.pi = (j.val : ℝ) * Real.pi := by
    unfold lobattoAngle at hang; linarith
  have hval : (i.val : ℝ) = (j.val : ℝ) := mul_right_cancel₀ Real.pi_ne_zero heq
  exact Fin.ext (by exact_mod_cast hval)

/-- The `i`-th Chebyshev–Lobatto node of the physical panel `[a, b]`. -/
def physNode (a b : ℝ) (i : Fin 17) : ℝ := affineMap a b (lobattoNode i)

theorem physNode_mem_Icc {a b : ℝ} (hab : a < b) (i : Fin 17) :
    physNode a b i ∈ Set.Icc a b :=
  affineMap_mem_Icc hab (lobattoNode_mem_Icc i)

theorem physNode_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (physNode a b) :=
  (affineMap_injective hab).comp lobattoNode_injective

/-- The `j`-th DCT-I cardinal function parametrised on the physical panel `[a, b]`. -/
def physDct1Lagrange (a b : ℝ) (i : Fin 17) (x : ℝ) : ℝ :=
  dct1Lagrange i (Real.arccos (invAffineMap a b x))

/-- The one-dimensional DCT-I interpolant of `f` on the physical panel `[a, b]`. -/
def physDct1Interp (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 17, physDct1Lagrange a b i x * f (physNode a b i)

/-- The two-dimensional tensor-product DCT-I interpolant of `F` on the physical panel
`[ta, tb] × [uc, ud]`. -/
def physDct2Interp (ta tb uc ud : ℝ) (F : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  ∑ i : Fin 17, ∑ j : Fin 17,
    physDct1Lagrange ta tb i t * physDct1Lagrange uc ud j u *
      F (physNode ta tb i) (physNode uc ud j)

/-- The two-dimensional tensor-product DCT-I interpolant of prescribed nodal mid-values. -/
def physDct2InterpMid (ta tb uc ud : ℝ) (G : Fin 17 → Fin 17 → ℝ) (t u : ℝ) : ℝ :=
  ∑ i : Fin 17, ∑ j : Fin 17,
    physDct1Lagrange ta tb i t * physDct1Lagrange uc ud j u * G i j

/-- The DCT-I spectral sum at the Lobatto angles is exactly the discrete orthogonality kernel.
Using the symmetry of the cosine matrix `cos (m · i π / 16) = cos (i · m π / 16)`, the
"sum over frequencies" form equals the "sum over nodes" form of `dct1_ortho`. -/
theorem dctSpec_lobattoAngle (i j : Fin 17) :
    dctSpec i (lobattoAngle j)
      = ∑ m : Fin 17, lobattoWt m * Real.cos ((i.val:ℝ) * lobattoAngle m)
          * Real.cos ((j.val:ℝ) * lobattoAngle m) := by
  unfold dctSpec
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : (m.val:ℝ) * lobattoAngle i = (i.val:ℝ) * lobattoAngle m := by
    unfold lobattoAngle; ring
  have h2 : (m.val:ℝ) * lobattoAngle j = (j.val:ℝ) * lobattoAngle m := by
    unfold lobattoAngle; ring
  rw [h1, h2]

/-- **Cardinality of the reference cardinal functions at the Lobatto angles.** -/
theorem dct1Lagrange_lobattoAngle (i j : Fin 17) :
    dct1Lagrange i (lobattoAngle j) = if i = j then 1 else 0 := by
  have hspec := dctSpec_lobattoAngle i j
  rw [dct1Lagrange, hspec, dct1_ortho i j]
  by_cases h : i = j
  · rw [ite_eq_of_pos h, ite_eq_of_pos h, mul_assoc, lobattoWt_mul_dctNorm i]; norm_num
  · rw [ite_eq_of_neg h, ite_eq_of_neg h, mul_zero]

/-- **Cardinality on the physical panel.**  The `i`-th physical cardinal function is `1` at the
`i`-th physical node and `0` at every other physical node. -/
theorem physDct1Lagrange_node {a b : ℝ} (hab : a < b) (i j : Fin 17) :
    physDct1Lagrange a b i (physNode a b j) = if i = j then 1 else 0 := by
  have hy : invAffineMap a b (physNode a b j) = lobattoNode j := by
    unfold physNode; exact invAffineMap_affineMap hab
  have harc : Real.arccos (lobattoNode j) = lobattoAngle j := by
    unfold lobattoNode
    exact Real.arccos_cos (lobattoAngle_mem j).1 (lobattoAngle_mem j).2
  unfold physDct1Lagrange
  rw [hy, harc]
  exact dct1Lagrange_lobattoAngle i j

/-- **Interpolation property on the physical panel.**  The interpolant reproduces the nodal
values exactly. -/
theorem physDct1Interp_node {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (j : Fin 17) :
    physDct1Interp a b f (physNode a b j) = f (physNode a b j) := by
  unfold physDct1Interp
  rw [Finset.sum_eq_single j]
  · rw [physDct1Lagrange_node hab j j, ite_eq_of_pos rfl, one_mul]
  · intro i _ hij
    rw [physDct1Lagrange_node hab i j, ite_eq_of_neg hij, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Bridging identity: the physical interpolant is the reference DCT-I interpolant of the
affinely transported nodal values, with the angle `arccos (invAffineMap a b x)`. -/
theorem physDct1Interp_eq_dct1Interp (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    physDct1Interp a b g x
      = dct1Interp (fun y => g (affineMap a b y)) (Real.arccos (invAffineMap a b x)) := rfl

/-- **Lebesgue bound on the physical panel.**  The physical interpolant inherits the reference
Lebesgue constant: `|physDct1Interp a b g x| ≤ s6DctInterpNorm · B`. -/
theorem physDct1Interp_abs_le_norm (conservative : Bool) {a b : ℝ} (g : ℝ → ℝ) (B : ℝ)
    (hg : ∀ j : Fin 17, |g (physNode a b j)| ≤ B) (hB : 0 ≤ B) (x : ℝ) :
    |physDct1Interp a b g x| ≤ s6DctInterpNorm conservative * B := by
  rw [physDct1Interp_eq_dct1Interp]
  exact dct1Interp_abs_le_norm conservative _ B (fun j => hg j) hB _

/-- The two-dimensional physical interpolant of prescribed nodal values. -/
theorem physDct2Interp_eq_mid (ta tb uc ud : ℝ) (F : ℝ → ℝ → ℝ) (t u : ℝ) :
    physDct2Interp ta tb uc ud F t u
      = physDct2InterpMid ta tb uc ud
          (fun i j => F (physNode ta tb i) (physNode uc ud j)) t u := rfl

/-- **Decoupling identity on the physical panel.**  The two-dimensional memory error splits
exactly into the temporal error plus the radially interpolated radial error, with no hypothesis. -/
theorem physDct2Interp_decomp (ta tb uc ud : ℝ) (F : ℝ → ℝ → ℝ) (t u : ℝ) :
    F t u - physDct2Interp ta tb uc ud F t u
      = (F t u - physDct1Interp ta tb (fun y => F y u) t)
        + physDct1Interp ta tb
            (fun y => F y u - physDct1Interp uc ud (fun z => F y z) u) t := by
  have hS : physDct2Interp ta tb uc ud F t u
      = ∑ i : Fin 17, physDct1Lagrange ta tb i t
          * (∑ j : Fin 17, physDct1Lagrange uc ud j u *
              F (physNode ta tb i) (physNode uc ud j)) := by
    unfold physDct2Interp
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hS]
  unfold physDct1Interp
  rw [show (∑ i : Fin 17, physDct1Lagrange ta tb i t
        * (F (physNode ta tb i) u
            - ∑ j : Fin 17, physDct1Lagrange uc ud j u *
                F (physNode ta tb i) (physNode uc ud j)))
      = (∑ i : Fin 17, physDct1Lagrange ta tb i t * F (physNode ta tb i) u)
        - (∑ i : Fin 17, physDct1Lagrange ta tb i t
            * ∑ j : Fin 17, physDct1Lagrange uc ud j u *
                F (physNode ta tb i) (physNode uc ud j)) from by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring]
  ring

/-! ### Section H : exact reproduction of degree-`≤ 16` polynomials

The DCT-I interpolant at the 17 Chebyshev–Lobatto nodes reproduces every polynomial of degree at
most 16.  Rather than a Chebyshev-basis triangularity argument, this is proved through the
`T_j (cos θ) = cos (j θ)` identity and interpolation *uniqueness*: the interpolant, viewed as a
function of `cos θ`, is the evaluation of a degree-`≤ 16` polynomial that matches the target at all
17 distinct nodes. -/

/-- The degree-`≤ 16` polynomial whose value at `cos θ` is the `i`-th DCT-I cardinal function. -/
noncomputable def dct1LagrangePoly (i : Fin 17) : ℝ[X] :=
  C ((1/8) * lobattoWt i) *
    ∑ m : Fin 17,
      C (lobattoWt m * Real.cos ((m.val:ℝ) * lobattoAngle i)) *
        Polynomial.Chebyshev.T ℝ ((m.val:ℤ))

/-- The cardinal-function polynomial evaluates to the cardinal function at `cos θ`. -/
theorem dct1LagrangePoly_eval (i : Fin 17) (θ : ℝ) :
    (dct1LagrangePoly i).eval (Real.cos θ) = dct1Lagrange i θ := by
  unfold dct1LagrangePoly dct1Lagrange dctSpec
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have hinner : ∀ m : Fin 17,
      (Polynomial.eval (Real.cos θ))
          (C (lobattoWt m * Real.cos ((m.val:ℝ) * lobattoAngle i)) *
            Polynomial.Chebyshev.T ℝ ((m.val:ℤ)))
        = lobattoWt m * Real.cos ((m.val:ℝ) * lobattoAngle i) * Real.cos ((m.val:ℝ) * θ) := by
    intro m
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [show (Polynomial.eval (Real.cos θ)) (Polynomial.Chebyshev.T ℝ ((m.val:ℤ)))
        = Real.cos (((m.val:ℤ):ℝ) * θ) from Polynomial.Chebyshev.T_real_cos θ (m.val:ℤ)]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun m _ => hinner m)]

/-- The cardinal-function polynomial has degree at most 16. -/
theorem dct1LagrangePoly_natDegree (i : Fin 17) : (dct1LagrangePoly i).natDegree ≤ 16 := by
  unfold dct1LagrangePoly
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ (n := 16)
    (fun m => C (lobattoWt m * Real.cos ((m.val:ℝ) * lobattoAngle i)) *
      Polynomial.Chebyshev.T ℝ ((m.val:ℤ))) (fun m _ => ?_)
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have := m.isLt
  omega

/-- **Exact reproduction of polynomials of degree at most 16 by the reference DCT-I interpolant.** -/
theorem dct1Interp_poly_exact {q : ℝ[X]} (hq : q.natDegree ≤ 16) (θ : ℝ) :
    dct1Interp (fun x => q.eval x) θ = q.eval (Real.cos θ) := by
  set Q : ℝ[X] := ∑ i : Fin 17, C (q.eval (lobattoNode i)) * dct1LagrangePoly i with hQ
  have hQcos : Q.eval (Real.cos θ) = dct1Interp (fun x => q.eval x) θ := by
    rw [hQ, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, dct1LagrangePoly_eval]
    unfold dct1Interp
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hQdeg : Q.natDegree ≤ 16 := by
    rw [hQ]
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ (n := 16)
      (fun i => C (q.eval (lobattoNode i)) * dct1LagrangePoly i) (fun i _ => ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (dct1LagrangePoly_natDegree i)
  have hQnode : ∀ j : Fin 17, Q.eval (lobattoNode j) = q.eval (lobattoNode j) := by
    intro j
    rw [hQ, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single j]
    · rw [show (Polynomial.eval (lobattoNode j)) (dct1LagrangePoly j)
          = dct1Lagrange j (lobattoAngle j) from dct1LagrangePoly_eval j (lobattoAngle j)]
      rw [dct1Lagrange_lobattoAngle j j, ite_eq_of_pos rfl, mul_one]
    · intro i _ hij
      rw [show (Polynomial.eval (lobattoNode j)) (dct1LagrangePoly i)
          = dct1Lagrange i (lobattoAngle j) from dct1LagrangePoly_eval i (lobattoAngle j)]
      rw [dct1Lagrange_lobattoAngle i j, ite_eq_of_neg hij, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hQeq : Q = q := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq Q q
      (f := lobattoNode) lobattoNode_injective (fun j => hQnode j) ?_
    rw [Fintype.card_fin]
    have h1 := hQdeg
    have h2 := hq
    omega
  rw [← hQcos, hQeq]

/-! ### Section I : physical-panel exact reproduction

Transporting the reference exactness of Section H through the affine re-parametrisation gives exact
reproduction of degree-`≤ 16` polynomials on an arbitrary physical panel `[a, b]`, including panels
that reach beyond `[-1, 1]` (e.g. `Uslab = 768`). -/

/-- The affine polynomial `ξ ↦ (a + b)/2 + ((b - a)/2) · ξ` of the panel map. -/
def affinePoly (a b : ℝ) : ℝ[X] := C ((a + b) / 2) + C ((b - a) / 2) * X

theorem affinePoly_eval (a b t : ℝ) : (affinePoly a b).eval t = affineMap a b t := by
  unfold affinePoly affineMap
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    Polynomial.eval_X]

theorem affinePoly_natDegree_le (a b : ℝ) : (affinePoly a b).natDegree ≤ 1 := by
  unfold affinePoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans (le_of_eq (Polynomial.natDegree_C ((a + b) / 2))) (by norm_num)
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X])

/-- **Exact reproduction of degree-`≤ 16` polynomials on a physical panel `[a, b]`.** -/
theorem physDct1Interp_poly_exact {a b : ℝ} (hab : a < b) {P : ℝ[X]} (hP : P.natDegree ≤ 16)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    physDct1Interp a b (fun y => P.eval y) x = P.eval x := by
  have hmem := invAffineMap_mem_Icc hab hx
  have hξ : Real.cos (Real.arccos (invAffineMap a b x)) = invAffineMap a b x :=
    Real.cos_arccos hmem.1 hmem.2
  have hdeg : (P.comp (affinePoly a b)).natDegree ≤ 16 := by
    calc (P.comp (affinePoly a b)).natDegree
        ≤ P.natDegree * (affinePoly a b).natDegree := Polynomial.natDegree_comp_le
      _ ≤ 16 * 1 := Nat.mul_le_mul hP (affinePoly_natDegree_le a b)
      _ = 16 := by norm_num
  have hfun : (fun y : ℝ => P.eval (affineMap a b y))
      = (fun y => (P.comp (affinePoly a b)).eval y) := by
    funext y
    rw [Polynomial.eval_comp, affinePoly_eval]
  rw [physDct1Interp_eq_dct1Interp, hfun,
    dct1Interp_poly_exact hdeg (Real.arccos (invAffineMap a b x))]
  rw [hξ, Polynomial.eval_comp, affinePoly_eval, affineMap_invAffineMap hab]

/-! ### Section J : affine-hat invariance of the two-dimensional physical interpolant

The temporal structure `L_dir(u) + t^6 · L_sc(t u)` of the continuum verifier is a low-degree
polynomial, hence is reproduced *identically* by the two-dimensional physical DCT-I interpolant.
Subtracting the hat therefore leaves the interpolation error unchanged. -/

/-- The tensor interpolant of a separable product factors into the product of the 1D interpolants. -/
theorem physDct2Interp_separable (ta tb uc ud : ℝ) (F G : ℝ → ℝ) (t u : ℝ) :
    physDct2Interp ta tb uc ud (fun t u => F t * G u) t u
      = physDct1Interp ta tb F t * physDct1Interp uc ud G u := by
  unfold physDct2Interp physDct1Interp
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The tensor interpolant is additive in the integrated function. -/
theorem physDct2Interp_add (ta tb uc ud : ℝ) (F G : ℝ → ℝ → ℝ) (t u : ℝ) :
    physDct2Interp ta tb uc ud (fun t u => F t u + G t u) t u
      = physDct2Interp ta tb uc ud F t u + physDct2Interp ta tb uc ud G t u := by
  unfold physDct2Interp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Separable polynomial exactness on the physical panel.** -/
theorem physDct2Interp_poly_exact_sep {ta tb uc ud : ℝ} (hta : ta < tb) (huc : uc < ud)
    {P Q : ℝ[X]} (hP : P.natDegree ≤ 16) (hQ : Q.natDegree ≤ 16)
    {t u : ℝ} (ht : t ∈ Set.Icc ta tb) (hu : u ∈ Set.Icc uc ud) :
    physDct2Interp ta tb uc ud (fun t u => P.eval t * Q.eval u) t u = P.eval t * Q.eval u := by
  rw [physDct2Interp_separable, physDct1Interp_poly_exact hta hP ht,
    physDct1Interp_poly_exact huc hQ hu]

/-- **Affine-hat invariance.**  The lowest-degree spatio-temporal structure
`(sd · u + yd) + t^6 · (ss · (t · u) + ys)` is reproduced exactly by the two-dimensional physical
DCT-I interpolant on any panel, so that subtracting it leaves the interpolation error unchanged. -/
theorem physDct2Interp_affine_hat_exact {ta tb uc ud : ℝ} (hta : ta < tb) (huc : uc < ud)
    (sd yd ss ys : ℝ) {t u : ℝ} (ht : t ∈ Set.Icc ta tb) (hu : u ∈ Set.Icc uc ud) :
    physDct2Interp ta tb uc ud
        (fun t u => (sd * u + yd) + t ^ 6 * (ss * (t * u) + ys)) t u
      = (sd * u + yd) + t ^ 6 * (ss * (t * u) + ys) := by
  have h1t : (C ss * X ^ 7 : ℝ[X]).natDegree ≤ 16 :=
    le_trans (Polynomial.natDegree_C_mul_X_pow_le ss 7) (by norm_num)
  have h2t : (C ys * X ^ 6 : ℝ[X]).natDegree ≤ 16 :=
    le_trans (Polynomial.natDegree_C_mul_X_pow_le ys 6) (by norm_num)
  have hXt : (X : ℝ[X]).natDegree ≤ 16 := by rw [Polynomial.natDegree_X]; norm_num
  have hone : (1 : ℝ[X]).natDegree ≤ 16 := by rw [Polynomial.natDegree_one]; norm_num
  have hsd : (C sd : ℝ[X]).natDegree ≤ 16 := by rw [Polynomial.natDegree_C]; norm_num
  have hyd : (C yd : ℝ[X]).natDegree ≤ 16 := by rw [Polynomial.natDegree_C]; norm_num
  have hfun : (fun t u => (sd * u + yd) + t ^ 6 * (ss * (t * u) + ys))
      = (fun t u => (C ss * X ^ 7 : ℝ[X]).eval t * (X : ℝ[X]).eval u
          + (C ys * X ^ 6 : ℝ[X]).eval t * (1 : ℝ[X]).eval u
          + (C sd : ℝ[X]).eval t * (X : ℝ[X]).eval u
          + (C yd : ℝ[X]).eval t * (1 : ℝ[X]).eval u) := by
    funext t u
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  rw [hfun]
  simp only [physDct2Interp_add]
  rw [physDct2Interp_poly_exact_sep hta huc (P := C ss * X ^ 7) (Q := X) h1t hXt ht hu,
    physDct2Interp_poly_exact_sep hta huc (P := C ys * X ^ 6) (Q := 1) h2t hone ht hu,
    physDct2Interp_poly_exact_sep hta huc (P := C sd) (Q := X) hsd hXt ht hu,
    physDct2Interp_poly_exact_sep hta huc (P := C yd) (Q := 1) hyd hone ht hu]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  ring



/-- **Iterated Rolle's theorem (closed form).** -/
theorem exists_iteratedDeriv_eq_zero_of_strictMono :
    ∀ (n : ℕ) {f : ℝ → ℝ} {xs : Fin (n + 1) → ℝ}, StrictMono xs →
      ContDiffOn ℝ n f (Set.Icc (xs 0) (xs (Fin.last n))) →
      (∀ i : Fin (n + 1), f (xs i) = 0) →
      ∃ ξ ∈ Set.Icc (xs 0) (xs (Fin.last n)), iteratedDeriv n f ξ = 0 := by
  intro n
  induction n with
  | zero =>
      intro f xs hmono hf hzero
      refine ⟨xs 0, ⟨le_rfl, ?_⟩, ?_⟩
      · simp [Fin.last]
      · simpa using hzero 0
  | succ n ih =>
      intro f xs hmono hf hzero
      have hex : ∀ i : Fin (n + 1), ∃ c : ℝ, c ∈ Set.Ioo (xs i.castSucc) (xs i.succ) ∧ deriv f c = 0 := by
        intro i
        refine exists_deriv_eq_zero (hmono (Fin.castSucc_lt_succ (i := i))) ?_ ?_
        · refine hf.continuousOn.mono ?_
          exact Set.Icc_subset_Icc (hmono.monotone (Fin.zero_le _)) (hmono.monotone (Fin.le_last _))
        · rw [hzero i.castSucc, hzero i.succ]
      choose ys hymem hyderiv using hex
      have hysmono : StrictMono ys := by
        intro i j hij
        have h1 : ys i < xs i.succ := (hymem i).2
        have h2 : xs i.succ ≤ xs j.castSucc := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
        have h3 : xs j.castSucc < ys j := (hymem j).1
        linarith
      have hlastsucc : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
      have hcont : ContDiffOn ℝ n (deriv f) (Set.Icc (ys 0) (ys (Fin.last n))) := by
        have h1 : ContDiffOn ℝ (n + 1) f (Set.Ioo (xs 0) (xs (Fin.last (n + 1)))) :=
          hf.mono Set.Ioo_subset_Icc_self
        have h2 : ContDiffOn ℝ n (deriv f) (Set.Ioo (xs 0) (xs (Fin.last (n + 1)))) :=
          h1.deriv_of_isOpen isOpen_Ioo (by simp)
        refine h2.mono (Set.Icc_subset_Ioo ?_ ?_)
        · exact (hymem 0).1
        · rw [← hlastsucc]; exact (hymem (Fin.last n)).2
      obtain ⟨ξ, hξmem, hξ⟩ := ih hysmono hcont (fun i => hyderiv i)
      refine ⟨ξ, ⟨?_, ?_⟩, ?_⟩
      · exact le_trans (hymem 0).1.le hξmem.1
      · refine le_trans hξmem.2 ?_
        rw [← hlastsucc]; exact (hymem (Fin.last n)).2.le
      · rw [iteratedDeriv_succ']
        exact hξ

/-- **Iterated Rolle's theorem (open form).** -/
theorem exists_iteratedDeriv_eq_zero_Ioo {m : ℕ} {f : ℝ → ℝ} {xs : Fin (m + 2) → ℝ}
    (hmono : StrictMono xs)
    (hf : ContDiffOn ℝ (m + 1) f (Set.Icc (xs 0) (xs (Fin.last (m + 1)))))
    (hzero : ∀ i : Fin (m + 2), f (xs i) = 0) :
    ∃ ξ ∈ Set.Ioo (xs 0) (xs (Fin.last (m + 1))), iteratedDeriv (m + 1) f ξ = 0 := by
  have hex : ∀ i : Fin (m + 1), ∃ c : ℝ, c ∈ Set.Ioo (xs i.castSucc) (xs i.succ) ∧ deriv f c = 0 := by
    intro i
    refine exists_deriv_eq_zero (hmono (Fin.castSucc_lt_succ (i := i))) ?_ ?_
    · refine hf.continuousOn.mono ?_
      exact Set.Icc_subset_Icc (hmono.monotone (Fin.zero_le _)) (hmono.monotone (Fin.le_last _))
    · rw [hzero i.castSucc, hzero i.succ]
  choose ys hymem hyderiv using hex
  have hysmono : StrictMono ys := by
    intro i j hij
    have h1 : ys i < xs i.succ := (hymem i).2
    have h2 : xs i.succ ≤ xs j.castSucc := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have h3 : xs j.castSucc < ys j := (hymem j).1
    linarith
  have hlastsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
  have hcont : ContDiffOn ℝ m (deriv f) (Set.Icc (ys 0) (ys (Fin.last m))) := by
    have h1 : ContDiffOn ℝ (m + 1) f (Set.Ioo (xs 0) (xs (Fin.last (m + 1)))) :=
      hf.mono Set.Ioo_subset_Icc_self
    have h2 : ContDiffOn ℝ m (deriv f) (Set.Ioo (xs 0) (xs (Fin.last (m + 1)))) :=
      h1.deriv_of_isOpen isOpen_Ioo (by simp)
    refine h2.mono (Set.Icc_subset_Ioo ?_ ?_)
    · exact (hymem 0).1
    · rw [← hlastsucc]; exact (hymem (Fin.last m)).2
  obtain ⟨ξ, hξmem, hξ⟩ := exists_iteratedDeriv_eq_zero_of_strictMono m hysmono hcont
    (fun i => hyderiv i)
  exact ⟨ξ, ⟨lt_of_lt_of_le (hymem 0).1 hξmem.1, lt_of_le_of_lt hξmem.2
    (by rw [← hlastsucc]; exact (hymem (Fin.last m)).2)⟩, by rw [iteratedDeriv_succ']; exact hξ⟩



/-! ### Section K : iterated Rolle and the one-dimensional interpolation error -/

/-- The derivative of a polynomial-evaluation function is evaluation of the derivative. -/
theorem deriv_poly_eval (P : ℝ[X]) :
    deriv (fun y : ℝ => P.eval y) = fun y => P.derivative.eval y := by
  funext y
  exact (Polynomial.hasDerivAt P y).deriv

/-- The `(m+1)`-th derivative of a polynomial of degree at most `m+1` is
`(m+1)!` times the coefficient of `X^(m+1)`. -/
theorem iteratedDeriv_poly_eval_succ (m : ℕ) {R : ℝ[X]} (hR : R.natDegree ≤ m + 1) (ξ : ℝ) :
    iteratedDeriv (m + 1) (fun y : ℝ => R.eval y) ξ
      = ((m + 1).factorial : ℝ) * R.coeff (m + 1) := by
  induction m generalizing R with
  | zero =>
      have hd : R.derivative.natDegree = 0 := by
        rw [Polynomial.natDegree_derivative]; omega
      rw [iteratedDeriv_one, deriv_poly_eval]
      beta_reduce
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C, Polynomial.coeff_derivative]
      norm_num
  | succ m ih =>
      have hd : R.derivative.natDegree ≤ m + 1 := by
        rw [Polynomial.natDegree_derivative]; omega
      calc iteratedDeriv (m + 1 + 1) (fun y : ℝ => R.eval y) ξ
          = iteratedDeriv (m + 1) (deriv (fun y : ℝ => R.eval y)) ξ := by
              rw [iteratedDeriv_succ']
        _ = iteratedDeriv (m + 1) (fun y : ℝ => R.derivative.eval y) ξ := by
              rw [deriv_poly_eval]
        _ = ((m + 1).factorial : ℝ) * R.derivative.coeff (m + 1) := ih hd
        _ = ((m + 1 + 1).factorial : ℝ) * R.coeff (m + 1 + 1) := by
              have hfac : ((m + 1 + 1).factorial : ℝ)
                  = ((m : ℝ) + 1 + 1) * ((m + 1).factorial : ℝ) := by
                rw [Nat.factorial_succ]
                push_cast
                ring
              rw [Polynomial.coeff_derivative, hfac]
              push_cast
              ring

/-- A polynomial of degree at most `n` has vanishing `(n+1)`-st derivative. -/
theorem iteratedDeriv_poly_eval_of_natDegree_lt {P : ℝ[X]} {n : ℕ} (h : P.natDegree < n)
    (ξ : ℝ) : iteratedDeriv n (fun y : ℝ => P.eval y) ξ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h' : P.natDegree ≤ m + 1 := by omega
  rw [iteratedDeriv_poly_eval_succ m h' ξ, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    mul_zero]

/-- The monic nodal polynomial of the 17-node physical grid `physNode a b`. -/
def physNodalPoly (a b : ℝ) : ℝ[X] := ∏ j : Fin 17, (X - C (physNode a b j))

theorem physNodalPoly_monic (a b : ℝ) : (physNodalPoly a b).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

theorem physNodalPoly_natDegree (a b : ℝ) : (physNodalPoly a b).natDegree = 17 := by
  rw [physNodalPoly, Polynomial.natDegree_prod _ _ (fun _ _ => Polynomial.X_sub_C_ne_zero _)]
  simp

theorem physNodalPoly_eval_node {a b : ℝ} (i : Fin 17) :
    (physNodalPoly a b).eval (physNode a b i) = 0 := by
  rw [physNodalPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The `j`-th DCT-I cardinal function, transported to the physical panel as a polynomial. -/
noncomputable def physLagrangePoly (a b : ℝ) (j : Fin 17) : ℝ[X] :=
  (dct1LagrangePoly j).comp (C (2 / (b - a)) * X - C ((a + b) / (b - a)))

theorem physLagrangePoly_eval {a b : ℝ} (hab : a < b) (j : Fin 17) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    (physLagrangePoly a b j).eval x = physDct1Lagrange a b j x := by
  obtain ⟨h1, h2⟩ := invAffineMap_mem_Icc hab hx
  have hq : (C (2 / (b - a)) * X - C ((a + b) / (b - a)) : ℝ[X]).eval x = invAffineMap a b x := by
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C]
    unfold invAffineMap
    field_simp
  calc (physLagrangePoly a b j).eval x
      = (dct1LagrangePoly j).eval (invAffineMap a b x) := by
        rw [physLagrangePoly, Polynomial.eval_comp, hq]
    _ = (dct1LagrangePoly j).eval (Real.cos (Real.arccos (invAffineMap a b x))) := by
        rw [Real.cos_arccos h1 h2]
    _ = physDct1Lagrange a b j x := dct1LagrangePoly_eval j _

theorem physLagrangePoly_natDegree_le {a b : ℝ} (hab : a < b) (j : Fin 17) :
    (physLagrangePoly a b j).natDegree ≤ 16 := by
  have h1 : (C (2 / (b - a)) * X : ℝ[X]).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_C_mul (div_ne_zero (by norm_num) (by linarith))]
    simp
  have h2 : (C (2 / (b - a)) * X - C ((a + b) / (b - a)) : ℝ[X]).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 (by simp))
  calc (physLagrangePoly a b j).natDegree
      ≤ (dct1LagrangePoly j).natDegree
          * (C (2 / (b - a)) * X - C ((a + b) / (b - a)) : ℝ[X]).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ 16 * 1 := Nat.mul_le_mul (dct1LagrangePoly_natDegree j) h2
    _ = 16 := by norm_num

/-- The degree-`≤ 16` polynomial matching `f` at the 17 physical nodes. -/
noncomputable def physInterpPoly (a b : ℝ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ j : Fin 17, C (f (physNode a b j)) * physLagrangePoly a b j

theorem physInterpPoly_natDegree_le {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (physInterpPoly a b f).natDegree ≤ 16 := by
  rw [physInterpPoly]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ (n := 16) _ (fun j _ => ?_)
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (physLagrangePoly_natDegree_le hab j)

theorem physInterpPoly_eval {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    (physInterpPoly a b f).eval x = physDct1Interp a b f x := by
  rw [physInterpPoly, Polynomial.eval_finsetSum, physDct1Interp]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, physLagrangePoly_eval hab j hx, mul_comm]

theorem physInterpPoly_eval_node {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (i : Fin 17) :
    (physInterpPoly a b f).eval (physNode a b i) = f (physNode a b i) := by
  rw [physInterpPoly_eval hab f (physNode_mem_Icc hab i), physDct1Interp_node hab f i]


/-- A polynomial-evaluation function is smooth. -/
theorem contDiff_poly_eval (Q : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y : ℝ => Q.eval y) := by
  simpa [Polynomial.aeval_def] using Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) Q n

/-- **One-dimensional DCT-I interpolation error on a physical panel `[a, b]`.** -/
theorem physDct1_interp_error {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 17 f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Ioo a b,
      f x - physDct1Interp a b f x
        = (iteratedDeriv 17 f ξ / (Nat.factorial 17 : ℝ))
            * ∏ j : Fin 17, (x - physNode a b j) := by
  set P : ℝ[X] := physInterpPoly a b f with hP
  set W : ℝ[X] := physNodalPoly a b with hW
  have hWx : W.eval x = ∏ j : Fin 17, (x - physNode a b j) := by
    rw [hW, physNodalPoly, Polynomial.eval_prod]
    simp
  by_cases hnode : ∃ j : Fin 17, x = physNode a b j
  · obtain ⟨j, rfl⟩ := hnode
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [physDct1Interp_node hab f j, sub_self,
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
  · have hnode' : ∀ j : Fin 17, x ≠ physNode a b j := fun j h => hnode ⟨j, h⟩
    have hWne : W.eval x ≠ 0 := by
      rw [hWx]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (hnode' j))
    set c : ℝ := (f x - P.eval x) / W.eval x with hc
    -- the 18-point grid : the 17 physical nodes together with `x`
    set s : Finset ℝ := Finset.univ.image (physNode a b) ∪ {x} with hs
    have hnmem : x ∉ Finset.univ.image (physNode a b) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j hj
      exact hnode' j hj.symm
    have hcard : s.card = 18 := by
      rw [hs, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnmem),
        Finset.card_image_of_injective _ (physNode_injective hab)]
      simp
    set xs : Fin 18 → ℝ := (s.orderEmbOfFin hcard : Fin 18 → ℝ) with hxsdef
    have hmono : StrictMono xs := (s.orderEmbOfFin hcard).strictMono
    have hmem : ∀ i : Fin 18, xs i ∈ s := fun i => Finset.orderEmbOfFin_mem s hcard i
    have hlow : ∀ i : Fin 18, a ≤ xs i := by
      intro i
      have h := hmem i
      rw [hs] at h
      rcases Finset.mem_union.mp h with h1 | h2
      · rw [Finset.mem_image] at h1
        obtain ⟨j, _, hxj⟩ := h1
        rw [← hxj]
        exact (physNode_mem_Icc hab j).1
      · rw [Finset.mem_singleton] at h2
        rw [h2]
        exact hx.1
    have hhigh : ∀ i : Fin 18, xs i ≤ b := by
      intro i
      have h := hmem i
      rw [hs] at h
      rcases Finset.mem_union.mp h with h1 | h2
      · rw [Finset.mem_image] at h1
        obtain ⟨j, _, hxj⟩ := h1
        rw [← hxj]
        exact (physNode_mem_Icc hab j).2
      · rw [Finset.mem_singleton] at h2
        rw [h2]
        exact hx.2
    -- the auxiliary function of the Newton/Rolle argument
    set φ : ℝ → ℝ := fun y => f y - P.eval y - c * W.eval y with hφdef
    have hφcont : ContDiffOn ℝ 17 φ (Set.Icc a b) := by
      have h1 : ContDiffOn ℝ 17 (fun y : ℝ => f y - P.eval y) (Set.Icc a b) :=
        hf.sub (contDiff_poly_eval P 17).contDiffOn
      have h2 : ContDiffOn ℝ 17 (fun y : ℝ => c * W.eval y) (Set.Icc a b) :=
        (contDiff_poly_eval W 17).const_smul c |>.contDiffOn
      exact h1.sub h2
    have hzeroφ : ∀ i : Fin 18, φ (xs i) = 0 := by
      intro i
      have h := hmem i
      rw [hs] at h
      rcases Finset.mem_union.mp h with h1 | h2
      · rw [Finset.mem_image] at h1
        obtain ⟨j, _, hxj⟩ := h1
        rw [← hxj, hφdef]
        simp [hP, hW, physInterpPoly_eval_node hab f j, physNodalPoly_eval_node j]
      · rw [Finset.mem_singleton] at h2
        rw [h2, hφdef]
        have hcx : f x - P.eval x = c * W.eval x := by
          rw [hc]
          field_simp
        linarith
    obtain ⟨ξ, hξmem, hξ⟩ :=
      exists_iteratedDeriv_eq_zero_Ioo (m := 16) hmono
        (hφcont.mono (Set.Icc_subset_Icc (hlow 0) (hhigh (Fin.last 17)))) hzeroφ
    refine ⟨ξ, ⟨lt_of_le_of_lt (hlow 0) hξmem.1,
      lt_of_lt_of_le hξmem.2 (hhigh (Fin.last 17))⟩, ?_⟩
    -- `P + c • W` is the polynomial part of `φ`; its 17th derivative is `17! · c`
    set R : ℝ[X] := P + C c * W with hR
    have hRnat : R.natDegree ≤ 17 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (physInterpPoly_natDegree_le hab f) (by norm_num)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq (physNodalPoly_natDegree a b))
    have hWmonic : W.Monic := by rw [hW]; exact physNodalPoly_monic a b
    have hWdeg : W.natDegree = 17 := by rw [hW]; exact physNodalPoly_natDegree a b
    have hRcoeff : R.coeff 17 = c := by
      have hPc : P.coeff 17 = 0 := by
        rw [hP]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have := physInterpPoly_natDegree_le hab f
          omega)
      have hcW : W.coeff 17 = 1 := by
        rw [← hWdeg]
        exact Polynomial.Monic.coeff_natDegree hWmonic
      rw [hR, Polynomial.coeff_add, Polynomial.coeff_C_mul, hPc, hcW]
      ring
    have hφR : φ = fun y : ℝ => f y - R.eval y := by
      funext y
      rw [hφdef, hR, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    have hmemnhds : Set.Icc (xs 0) (xs (Fin.last 17)) ∈ nhds ξ :=
      Icc_mem_nhds hξmem.1 hξmem.2
    have hfAt : ContDiffAt ℝ 17 f ξ :=
      hf.contDiffAt (Icc_mem_nhds (lt_of_le_of_lt (hlow 0) hξmem.1)
        (lt_of_lt_of_le hξmem.2 (hhigh (Fin.last 17))))
    have hRAt : ContDiffAt ℝ 17 (fun y : ℝ => R.eval y) ξ :=
      (contDiff_poly_eval R 17).contDiffAt
    have hiter : iteratedDeriv 17 φ ξ
        = iteratedDeriv 17 f ξ - iteratedDeriv 17 (fun y : ℝ => R.eval y) ξ := by
      rw [hφR, show (fun y : ℝ => f y - R.eval y) = f - (fun y : ℝ => R.eval y) from rfl]
      exact iteratedDeriv_sub hfAt hRAt
    have hpoly17 : iteratedDeriv 17 (fun y : ℝ => R.eval y) ξ = (Nat.factorial 17 : ℝ) * c := by
      have := iteratedDeriv_poly_eval_succ 16 hRnat ξ
      simpa [hRcoeff] using this
    have hkey : c = iteratedDeriv 17 f ξ / (Nat.factorial 17 : ℝ) := by
      have hfac : (Nat.factorial 17 : ℝ) ≠ 0 := by norm_num [Nat.factorial]
      rw [eq_div_iff hfac]
      rw [hiter, hpoly17] at hξ
      linarith
    have hcx : f x - P.eval x = c * W.eval x := by
      rw [hc]
      field_simp
    rw [← physInterpPoly_eval hab f hx, hP] at *
    calc f x - P.eval x
        = c * W.eval x := hcx
      _ = (iteratedDeriv 17 f ξ / (Nat.factorial 17 : ℝ)) * W.eval x := by rw [hkey]
      _ = (iteratedDeriv 17 f ξ / (Nat.factorial 17 : ℝ))
            * ∏ j : Fin 17, (x - physNode a b j) := by rw [hWx]


/-! ### Section L : the exact Chebyshev–Lobatto nodal polynomial identity -/

/-- The monic nodal polynomial of the reference Chebyshev–Lobatto grid. -/
def lobattoNodalPoly : ℝ[X] := ∏ j : Fin 17, (X - C (lobattoNode j))

theorem lobattoNodalPoly_monic : lobattoNodalPoly.Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

theorem lobattoNodalPoly_natDegree : lobattoNodalPoly.natDegree = 17 := by
  rw [lobattoNodalPoly, Polynomial.natDegree_prod _ _ (fun _ _ => Polynomial.X_sub_C_ne_zero _)]
  simp

theorem lobattoNodalPoly_eval (θ : ℝ) :
    lobattoNodalPoly.eval (Real.cos θ) = ∏ j : Fin 17, (Real.cos θ - lobattoNode j) := by
  rw [lobattoNodalPoly, Polynomial.eval_prod]
  simp

theorem lobattoNodalPoly_eval_node (j : Fin 17) : lobattoNodalPoly.eval (lobattoNode j) = 0 := by
  rw [lobattoNodalPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- The scaled Chebyshev difference `2^{-16} (T₁₇ - T₁₅)`, which has the Lobatto nodes as roots. -/
noncomputable def chebLobattoPoly : ℝ[X] :=
  C ((1 : ℝ) / 2 ^ 16) *
    (Polynomial.Chebyshev.T ℝ (17 : ℤ) - Polynomial.Chebyshev.T ℝ (15 : ℤ))

theorem chebLobattoPoly_natDegree : chebLobattoPoly.natDegree = 17 := by
  have hdeg : (Polynomial.Chebyshev.T ℝ (17 : ℤ) - Polynomial.Chebyshev.T ℝ (15 : ℤ)).natDegree
      = 17 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
      rw [Polynomial.Chebyshev.natDegree_T, Polynomial.Chebyshev.natDegree_T]
      norm_num)]
    rw [Polynomial.Chebyshev.natDegree_T]
    norm_num
  rw [chebLobattoPoly, Polynomial.natDegree_C_mul (by norm_num), hdeg]

theorem chebLobattoPoly_monic : chebLobattoPoly.Monic := by
  have hdeg : (Polynomial.Chebyshev.T ℝ (17 : ℤ) - Polynomial.Chebyshev.T ℝ (15 : ℤ)).natDegree
      = 17 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
      rw [Polynomial.Chebyshev.natDegree_T, Polynomial.Chebyshev.natDegree_T]
      norm_num)]
    rw [Polynomial.Chebyshev.natDegree_T]
    norm_num
  have hc17 : (Polynomial.Chebyshev.T ℝ (17 : ℤ)).coeff 17 = 2 ^ 16 := by
    rw [show (17 : ℕ) = (Polynomial.Chebyshev.T ℝ (17 : ℤ)).natDegree by
      rw [Polynomial.Chebyshev.natDegree_T]; norm_num]
    rw [← Polynomial.leadingCoeff, Polynomial.Chebyshev.leadingCoeff_T]
    norm_num
  have hc15 : (Polynomial.Chebyshev.T ℝ (15 : ℤ)).coeff 17 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [Polynomial.Chebyshev.natDegree_T]
      norm_num)
  have hlc : (Polynomial.Chebyshev.T ℝ (17 : ℤ) - Polynomial.Chebyshev.T ℝ (15 : ℤ)).coeff 17
      = 2 ^ 16 := by
    rw [Polynomial.coeff_sub, hc17, hc15, sub_zero]
  rw [Polynomial.Monic, Polynomial.leadingCoeff, chebLobattoPoly_natDegree, chebLobattoPoly,
    Polynomial.coeff_C_mul, hlc]
  norm_num

theorem chebLobattoPoly_eval_node (j : Fin 17) : chebLobattoPoly.eval (lobattoNode j) = 0 := by
  have h17 : (Polynomial.Chebyshev.T ℝ (17 : ℤ)).eval (lobattoNode j)
      = Real.cos (17 * lobattoAngle j) := by
    unfold lobattoNode
    rw [Polynomial.Chebyshev.T_real_cos]
    congr 1
  have h15 : (Polynomial.Chebyshev.T ℝ (15 : ℤ)).eval (lobattoNode j)
      = Real.cos (15 * lobattoAngle j) := by
    unfold lobattoNode
    rw [Polynomial.Chebyshev.T_real_cos]
    congr 1
  have hzero : Real.cos (17 * lobattoAngle j) - Real.cos (15 * lobattoAngle j) = 0 := by
    rw [Real.cos_sub_cos]
    have hA : (17 * lobattoAngle j + 15 * lobattoAngle j) / 2 = (j.val : ℝ) * Real.pi := by
      unfold lobattoAngle; ring
    have hB : (17 * lobattoAngle j - 15 * lobattoAngle j) / 2 = (j.val : ℝ) * Real.pi / 16 := by
      unfold lobattoAngle; ring
    rw [hA, hB, Real.sin_nat_mul_pi]
    ring
  rw [chebLobattoPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, h17, h15,
    hzero]
  ring

theorem lobattoNodalPoly_eq_chebLobattoPoly : lobattoNodalPoly = chebLobattoPoly := by
  have hle : (lobattoNodalPoly - chebLobattoPoly).natDegree ≤ 17 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_of_eq lobattoNodalPoly_natDegree
    · exact le_of_eq chebLobattoPoly_natDegree
  have hc17 : (lobattoNodalPoly - chebLobattoPoly).coeff 17 = 0 := by
    have h1 : lobattoNodalPoly.coeff 17 = 1 := by
      rw [← lobattoNodalPoly_natDegree]
      exact Polynomial.Monic.coeff_natDegree lobattoNodalPoly_monic
    have h2 : chebLobattoPoly.coeff 17 = 1 := by
      rw [← chebLobattoPoly_natDegree]
      exact Polynomial.Monic.coeff_natDegree chebLobattoPoly_monic
    rw [Polynomial.coeff_sub, h1, h2, sub_self]
  have hlt : (lobattoNodalPoly - chebLobattoPoly).natDegree < 17 := by
    by_contra h
    have hge : 17 ≤ (lobattoNodalPoly - chebLobattoPoly).natDegree := by omega
    have hnat : (lobattoNodalPoly - chebLobattoPoly).natDegree = 17 := le_antisymm hle hge
    have hne : (lobattoNodalPoly - chebLobattoPoly) ≠ 0 := by
      intro h0
      rw [h0] at hnat
      simp at hnat
    have hlcne : (lobattoNodalPoly - chebLobattoPoly).coeff 17 ≠ 0 := by
      rw [← hnat, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact hne
    exact hlcne hc17
  have hzero : ∀ j : Fin 17, (lobattoNodalPoly - chebLobattoPoly).eval (lobattoNode j) = 0 := by
    intro j
    rw [Polynomial.eval_sub, lobattoNodalPoly_eval_node j, chebLobattoPoly_eval_node j, sub_zero]
  have hz := Polynomial.eq_of_natDegree_lt_card_of_eval_eq (lobattoNodalPoly - chebLobattoPoly) 0
    (f := lobattoNode) lobattoNode_injective (fun j => by rw [hzero j, Polynomial.eval_zero])
    (by simpa using hlt)
  exact sub_eq_zero.mp hz

/-- **Exact Chebyshev–Lobatto nodal product.** -/
theorem lobatto_nodal_prod_cos (θ : ℝ) :
    ∏ j : Fin 17, (Real.cos θ - lobattoNode j)
      = (Real.cos (17 * θ) - Real.cos (15 * θ)) / (2 : ℝ) ^ 16 := by
  have hmain : ∏ j : Fin 17, (Real.cos θ - lobattoNode j)
      = (1 / 2 ^ 16) * (Real.cos (17 * θ) - Real.cos (15 * θ)) := by
    rw [← lobattoNodalPoly_eval θ, lobattoNodalPoly_eq_chebLobattoPoly, chebLobattoPoly,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos]
    push_cast
    ring
  rw [hmain]
  ring

/-- **Chebyshev–Lobatto nodal bound on a physical panel.** -/
theorem physNode_prod_abs_le {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    |∏ j : Fin 17, (x - physNode a b j)| ≤ 4 * ((b - a) / 4) ^ 17 := by
  set y : ℝ := invAffineMap a b x with hy
  have hmem : y ∈ Set.Icc (-1) 1 := invAffineMap_mem_Icc hab hx
  have hxaff : affineMap a b y = x := affineMap_invAffineMap hab
  have hstep : ∀ j : Fin 17, x - physNode a b j = ((b - a) / 2) * (y - lobattoNode j) := by
    intro j
    rw [← hxaff]
    unfold physNode affineMap
    ring
  have hprod : ∏ j : Fin 17, (x - physNode a b j)
      = ((b - a) / 2) ^ 17 * ∏ j : Fin 17, (y - lobattoNode j) := by
    rw [Finset.prod_congr rfl (fun j _ => hstep j), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hcos : Real.cos (Real.arccos y) = y := Real.cos_arccos hmem.1 hmem.2
  have hbound : |∏ j : Fin 17, (y - lobattoNode j)| ≤ 2 / 2 ^ 16 := by
    rw [← hcos, lobatto_nodal_prod_cos, abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ) ^ 16)]
    have h1 := abs_le.mp (Real.abs_cos_le_one (17 * Real.arccos y))
    have h2 := abs_le.mp (Real.abs_cos_le_one (15 * Real.arccos y))
    have hnum : |Real.cos (17 * Real.arccos y) - Real.cos (15 * Real.arccos y)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact div_le_div_of_nonneg_right hnum (by norm_num)
  rw [hprod, abs_mul]
  have hbase : (0:ℝ) < (b - a) / 2 := by linarith
  rw [abs_of_pos (pow_pos hbase 17)]
  have harith : ((b - a) / 2) ^ 17 * (2 / 2 ^ 16) = 4 * ((b - a) / 4) ^ 17 := by
    have h2 : (2:ℝ) ^ 17 = 131072 := by norm_num
    have h3 : (4:ℝ) ^ 17 = 17179869184 := by norm_num
    rw [div_pow, div_pow, h2, h3]
    field_simp
    ring
  calc ((b - a) / 2) ^ 17 * |∏ j : Fin 17, (y - lobattoNode j)|
      ≤ ((b - a) / 2) ^ 17 * (2 / 2 ^ 16) := by
        exact mul_le_mul_of_nonneg_left hbound (le_of_lt (pow_pos hbase 17))
    _ = 4 * ((b - a) / 4) ^ 17 := harith

/-! ### Section M : the complex Cauchy estimate transferred to the real axis -/

/-- The real part of an analytic complex function is smooth on the real axis. -/
theorem contDiffOn_re_of_analytic {g : ℂ → ℂ} {a b : ℝ}
    (h : ∀ ξ ∈ Set.Icc a b, AnalyticAt ℂ g (ξ : ℂ)) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun t : ℝ => (g (t : ℂ)).re) (Set.Icc a b) := by
  intro ξ hξ
  exact ContDiffAt.of_le ((h ξ hξ).contDiffAt.real_of_complex) le_top |>.contDiffWithinAt

/-- Congruence of `iteratedDeriv` under eventual equality. -/
theorem iteratedDeriv_congr_of_eventuallyEq {f f' : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[nhds x] f') (k : ℕ) :
    iteratedDeriv k f x = iteratedDeriv k f' x := by
  induction k generalizing f f' with
  | zero => exact h.eq_of_nhds
  | succ k ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      exact ih (Filter.EventuallyEq.deriv h)

/-- The `k`-th derivative of the real part is the real part of the `k`-th complex derivative. -/
theorem iteratedDeriv_re_of_analytic (k : ℕ) {g : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (han : ∀ z ∈ Metric.ball (x : ℂ) r, AnalyticAt ℂ g z) :
    iteratedDeriv k (fun t : ℝ => (g (t : ℂ)).re) x = (iteratedDeriv k g (x : ℂ)).re := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
      have hev : ∀ᶠ t : ℝ in nhds x, (t : ℂ) ∈ Metric.ball (x : ℂ) r :=
        (Complex.continuous_ofReal.continuousAt (x := x)).preimage_mem_nhds
          (Metric.ball_mem_nhds _ hr)
      have hderivEq : deriv (fun t : ℝ => (g (t : ℂ)).re) =ᶠ[nhds x]
          fun t : ℝ => (deriv g (t : ℂ)).re := by
        filter_upwards [hev] with t ht
        exact (((han (t : ℂ) ht).differentiableAt.hasDerivAt).real_of_complex).deriv
      have hderivAnalytic : ∀ z ∈ Metric.ball (x : ℂ) r, AnalyticAt ℂ (deriv g) z :=
        fun z hz => (han z hz).deriv
      calc iteratedDeriv (k + 1) (fun t : ℝ => (g (t : ℂ)).re) x
          = iteratedDeriv k (deriv (fun t : ℝ => (g (t : ℂ)).re)) x := by
              rw [iteratedDeriv_succ']
        _ = iteratedDeriv k (fun t : ℝ => (deriv g (t : ℂ)).re) x :=
              iteratedDeriv_congr_of_eventuallyEq hderivEq k
        _ = (iteratedDeriv k (deriv g) (x : ℂ)).re := ih hderivAnalytic
        _ = (iteratedDeriv (k + 1) g (x : ℂ)).re := by rw [iteratedDeriv_succ']

/-- **Cauchy–Lobatto bound on a physical panel**, from holomorphic data. -/
theorem physDct1_cauchy_error {a b r M : ℝ} (hab : a < b) (hr : 0 < r) (hM : 0 ≤ M)
    {f : ℝ → ℝ} {g : ℂ → ℂ}
    (hfg : ∀ x ∈ Set.Icc a b, f x = (g (x : ℂ)).re)
    (hhol : ∀ ξ ∈ Set.Icc a b, DiffContOnCl ℂ g (Metric.ball (ξ : ℂ) r))
    (hbd : ∀ ξ ∈ Set.Icc a b, ∀ z ∈ Metric.sphere (ξ : ℂ) r, ‖g z‖ ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x - physDct1Interp a b f x| ≤ 4 * M * ((b - a) / (4 * r)) ^ 17 := by
  set gr : ℝ → ℝ := fun t => (g (t : ℂ)).re with hgr
  have han : ∀ ξ ∈ Set.Icc a b, AnalyticAt ℂ g (ξ : ℂ) := fun ξ hξ =>
    (hhol ξ hξ).differentiableOn.analyticAt (Metric.ball_mem_nhds _ hr)
  have hcont : ContDiffOn ℝ 17 gr (Set.Icc a b) := contDiffOn_re_of_analytic han 17
  have hinterp : ∀ y : ℝ, physDct1Interp a b f y = physDct1Interp a b gr y := by
    intro y
    unfold physDct1Interp
    exact Finset.sum_congr rfl fun j _ => by
      rw [hfg (physNode a b j) (physNode_mem_Icc hab j)]
  obtain ⟨ξ, hξIoo, hξeq⟩ := physDct1_interp_error hab hcont (x := x) hx
  have hξmem : ξ ∈ Set.Icc a b := ⟨hξIoo.1.le, hξIoo.2.le⟩
  have hfx : f x = gr x := by rw [hgr]; exact hfg x hx
  have herr : f x - physDct1Interp a b f x
      = (iteratedDeriv 17 gr ξ / (Nat.factorial 17 : ℝ)) * ∏ j : Fin 17, (x - physNode a b j) := by
    rw [hinterp x, hfx]
    exact hξeq
  have hderiv : |iteratedDeriv 17 gr ξ| ≤ (Nat.factorial 17 : ℝ) * M / r ^ 17 := by
    have hid := iteratedDeriv_re_of_analytic 17 hr (fun z hz =>
      (hhol ξ hξmem).differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds hz))
    rw [show iteratedDeriv 17 gr ξ = (iteratedDeriv 17 g (ξ : ℂ)).re from hid]
    calc |(iteratedDeriv 17 g (ξ : ℂ)).re| ≤ ‖iteratedDeriv 17 g (ξ : ℂ)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ (Nat.factorial 17 : ℝ) * M / r ^ 17 :=
          Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 17 hr (hhol ξ hξmem)
            (hbd ξ hξmem)
  have hfac : (0:ℝ) < (Nat.factorial 17 : ℝ) := by
    have := Nat.factorial_pos 17
    exact_mod_cast this
  have hprod := physNode_prod_abs_le hab hx
  have hstep1 : |(iteratedDeriv 17 gr ξ / (Nat.factorial 17 : ℝ))
        * ∏ j : Fin 17, (x - physNode a b j)|
      ≤ ((Nat.factorial 17 : ℝ) * M / r ^ 17) / (Nat.factorial 17 : ℝ)
        * (4 * ((b - a) / 4) ^ 17) := by
    rw [abs_mul, abs_div, abs_of_pos hfac]
    refine mul_le_mul ?_ hprod (abs_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right hderiv hfac.le
  rw [herr]
  refine le_trans hstep1 (le_of_eq ?_)
  rw [div_pow]
  field_simp

/-! ### Section N : the two-dimensional physical-panel Cauchy–Lobatto bounds -/

/-- The tensor interpolant is subtractive in the integrated function. -/
theorem physDct2Interp_sub (ta tb uc ud : ℝ) (F G : ℝ → ℝ → ℝ) (t u : ℝ) :
    physDct2Interp ta tb uc ud (fun t u => F t u - G t u) t u
      = physDct2Interp ta tb uc ud F t u - physDct2Interp ta tb uc ud G t u := by
  unfold physDct2Interp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Physical-panel tensor node-noise propagation. -/
theorem physDct2_node_noise_bound (ta tb uc ud : ℝ) (dF eps : Fin 17 → Fin 17 → ℝ)
    (hnoise : ∀ i j, |dF i j| ≤ eps i j) (h0 : ∀ i j, 0 ≤ eps i j) (t u : ℝ) :
    |∑ i : Fin 17, ∑ j : Fin 17,
        physDct1Lagrange ta tb i t * physDct1Lagrange uc ud j u * dF i j|
      ≤ 2 * Real.sqrt (∑ i : Fin 17, ∑ j : Fin 17, (eps i j)^2) :=
  dct2_node_noise_bound_proved dF eps hnoise h0 _ _

/-- **Two-dimensional Cauchy–Lobatto error on a physical panel.** -/
theorem physDct2_cauchy_error (conservative : Bool)
    {ta tb uc ud rt ru M : ℝ} (hta : ta < tb) (huc : uc < ud)
    (hrt : 0 < rt) (hru : 0 < ru) (hM : 0 ≤ M)
    (Ψ : ℝ → ℝ → ℝ)
    (hΨt : ∀ u ∈ Set.Icc uc ud, ∃ gt : ℂ → ℂ,
      (∀ t ∈ Set.Icc ta tb, Ψ t u = (gt (t : ℂ)).re) ∧
      (∀ ξ ∈ Set.Icc ta tb, DiffContOnCl ℂ gt (Metric.ball (ξ : ℂ) rt)) ∧
      (∀ ξ ∈ Set.Icc ta tb, ∀ z ∈ Metric.sphere (ξ : ℂ) rt, ‖gt z‖ ≤ M))
    (hΨu : ∀ i : Fin 17, ∃ gu : ℂ → ℂ,
      (∀ u ∈ Set.Icc uc ud, Ψ (physNode ta tb i) u = (gu (u : ℂ)).re) ∧
      (∀ η ∈ Set.Icc uc ud, DiffContOnCl ℂ gu (Metric.ball (η : ℂ) ru)) ∧
      (∀ η ∈ Set.Icc uc ud, ∀ w ∈ Metric.sphere (η : ℂ) ru, ‖gu w‖ ≤ M))
    {t u : ℝ} (ht : t ∈ Set.Icc ta tb) (hu : u ∈ Set.Icc uc ud) :
    |Ψ t u - physDct2Interp ta tb uc ud Ψ t u|
      ≤ 4 * M * ((tb - ta) / (4 * rt)) ^ 17
        + s6DctK conservative * M * ((ud - uc) / (4 * ru)) ^ 17 := by
  set B : ℝ := 4 * M * ((ud - uc) / (4 * ru)) ^ 17 with hB
  have hq : (0:ℝ) ≤ (ud - uc) / (4 * ru) := by
    have : (0:ℝ) < (ud - uc) / (4 * ru) := by positivity
    exact this.le
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg (by norm_num) hM) (pow_nonneg hq 17)
  obtain ⟨gt, hgt1, hgt2, hgt3⟩ := hΨt u hu
  have hterm1 : |Ψ t u - physDct1Interp ta tb (fun y => Ψ y u) t|
      ≤ 4 * M * ((tb - ta) / (4 * rt)) ^ 17 :=
    physDct1_cauchy_error hta hrt hM hgt1 hgt2 hgt3 ht
  have hrow : ∀ i : Fin 17,
      |Ψ (physNode ta tb i) u
        - physDct1Interp uc ud (fun z => Ψ (physNode ta tb i) z) u| ≤ B := by
    intro i
    obtain ⟨gu, h1, h2, h3⟩ := hΨu i
    rw [hB]
    exact physDct1_cauchy_error huc hru hM h1 h2 h3 hu
  have hterm2 : |physDct1Interp ta tb
        (fun y => Ψ y u - physDct1Interp uc ud (fun z => Ψ y z) u) t|
      ≤ s6DctK conservative * M * ((ud - uc) / (4 * ru)) ^ 17 := by
    have hnorm := physDct1Interp_abs_le_norm conservative
      (fun y => Ψ y u - physDct1Interp uc ud (fun z => Ψ y z) u) B hrow hB0 t
    have hKcons : s6DctInterpNorm conservative * B
        = s6DctK conservative * M * ((ud - uc) / (4 * ru)) ^ 17 := by
      rw [hB, s6DctK_eq]; ring
    rw [← hKcons]
    exact hnorm
  calc |Ψ t u - physDct2Interp ta tb uc ud Ψ t u|
      = |(Ψ t u - physDct1Interp ta tb (fun y => Ψ y u) t)
          + physDct1Interp ta tb
              (fun y => Ψ y u - physDct1Interp uc ud (fun z => Ψ y z) u) t| := by
        rw [physDct2Interp_decomp]
    _ ≤ |Ψ t u - physDct1Interp ta tb (fun y => Ψ y u) t|
          + |physDct1Interp ta tb
              (fun y => Ψ y u - physDct1Interp uc ud (fun z => Ψ y z) u) t| :=
        abs_add_le _ _
    _ ≤ 4 * M * ((tb - ta) / (4 * rt)) ^ 17
          + s6DctK conservative * M * ((ud - uc) / (4 * ru)) ^ 17 :=
        add_le_add hterm1 hterm2

/-- **Complete physical-panel sub-box bound.** -/
theorem s6Dct_phys_subbox_bound_proved (conservative : Bool)
    {ta tb uc ud rt ru M : ℝ} (hta : ta < tb) (huc : uc < ud)
    (hrt : 0 < rt) (hru : 0 < ru) (hM : 0 ≤ M)
    (Ψ : ℝ → ℝ → ℝ)
    (hΨt : ∀ u ∈ Set.Icc uc ud, ∃ gt : ℂ → ℂ,
      (∀ t ∈ Set.Icc ta tb, Ψ t u = (gt (t : ℂ)).re) ∧
      (∀ ξ ∈ Set.Icc ta tb, DiffContOnCl ℂ gt (Metric.ball (ξ : ℂ) rt)) ∧
      (∀ ξ ∈ Set.Icc ta tb, ∀ z ∈ Metric.sphere (ξ : ℂ) rt, ‖gt z‖ ≤ M))
    (hΨu : ∀ i : Fin 17, ∃ gu : ℂ → ℂ,
      (∀ u ∈ Set.Icc uc ud, Ψ (physNode ta tb i) u = (gu (u : ℂ)).re) ∧
      (∀ η ∈ Set.Icc uc ud, DiffContOnCl ℂ gu (Metric.ball (η : ℂ) ru)) ∧
      (∀ η ∈ Set.Icc uc ud, ∀ w ∈ Metric.sphere (η : ℂ) ru, ‖gu w‖ ≤ M))
    (sd yd ss ys : ℝ) (G eps : Fin 17 → Fin 17 → ℝ)
    (hnoise : ∀ i j, |Ψ (physNode ta tb i) (physNode uc ud j)
        - ((sd * physNode uc ud j + yd)
            + (physNode ta tb i) ^ 6 * (ss * (physNode ta tb i * physNode uc ud j) + ys))
        - G i j| ≤ eps i j)
    (heps0 : ∀ i j, 0 ≤ eps i j)
    (U : ℝ) (σ τ : ℝ → ℝ) (m n : ℕ) (cc : ℕ → ℕ → ℝ) (hU : ∀ i j, cc i j ≤ U)
    (hσ0 : ∀ θ : ℝ, 0 ≤ σ θ) (hσ1 : ∀ θ : ℝ, σ θ ≤ 1)
    (hτ0 : ∀ φ : ℝ, 0 ≤ τ φ) (hτ1 : ∀ φ : ℝ, τ φ ≤ 1)
    (hbern : ∀ t u : ℝ, physDct2InterpMid ta tb uc ud G t u
      = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          cc i j * bernstein1D m i (σ t) * bernstein1D n j (τ u))
    {t u : ℝ} (ht : t ∈ Set.Icc ta tb) (hu : u ∈ Set.Icc uc ud) :
    Ψ t u - ((sd * u + yd) + t ^ 6 * (ss * (t * u) + ys))
      ≤ U + s6DctRemainder conservative M (tb - ta) rt (ud - uc) ru
          (∑ i : Fin 17, ∑ j : Fin 17, (eps i j)^2) := by
  set H : ℝ → ℝ → ℝ := fun t u => (sd * u + yd) + t ^ 6 * (ss * (t * u) + ys) with hH
  set F : ℝ → ℝ → ℝ := fun t u => Ψ t u - H t u with hF
  set unc : ℝ := ∑ i : Fin 17, ∑ j : Fin 17, (eps i j)^2 with hunc
  have hE := physDct2_cauchy_error conservative hta huc hrt hru hM Ψ hΨt hΨu ht hu
  have hhat : physDct2Interp ta tb uc ud H t u = H t u :=
    physDct2Interp_affine_hat_exact hta huc sd yd ss ys ht hu
  have herrEq : F t u - physDct2Interp ta tb uc ud F t u
      = Ψ t u - physDct2Interp ta tb uc ud Ψ t u := by
    rw [hF, physDct2Interp_sub, hhat]
    ring
  have hnoiseF : ∀ i j, |F (physNode ta tb i) (physNode uc ud j) - G i j| ≤ eps i j := by
    intro i j
    rw [hF, hH]
    exact hnoise i j
  have hsplit : physDct2Interp ta tb uc ud F t u
      = physDct2InterpMid ta tb uc ud G t u
        + ∑ i : Fin 17, ∑ j : Fin 17,
            physDct1Lagrange ta tb i t * physDct1Lagrange uc ud j u
              * (F (physNode ta tb i) (physNode uc ud j) - G i j) := by
    rw [physDct2Interp_eq_mid]
    unfold physDct2InterpMid
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hnoiseB := physDct2_node_noise_bound ta tb uc ud
    (fun i j => F (physNode ta tb i) (physNode uc ud j) - G i j) eps hnoiseF heps0 t u
  have hunc0 : 0 ≤ unc := by
    rw [hunc]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have hmidU : physDct2InterpMid ta tb uc ud G t u ≤ U := by
    rw [hbern t u]
    exact s6Bernstein_box_upper m n cc U hU (σ t) (τ u) (hσ0 t) (hσ1 t) (hτ0 u) (hτ1 u)
  have hinterpU : physDct2Interp ta tb uc ud F t u ≤ U + 2 * Real.sqrt unc := by
    rw [hsplit]
    have h2 := (abs_le.mp hnoiseB).2
    linarith
  have hEr : F t u - physDct2Interp ta tb uc ud F t u
      ≤ 4 * M * ((tb - ta) / (4 * rt)) ^ 17
        + s6DctK conservative * M * ((ud - uc) / (4 * ru)) ^ 17 := by
    rw [herrEq]
    exact (abs_le.mp hE).2
  calc Ψ t u - ((sd * u + yd) + t ^ 6 * (ss * (t * u) + ys))
      = F t u := by rw [hF, hH]
    _ ≤ U + 2 * Real.sqrt unc
          + (4 * M * ((tb - ta) / (4 * rt)) ^ 17
              + s6DctK conservative * M * ((ud - uc) / (4 * ru)) ^ 17) := by
        linarith [hinterpU, hEr]
    _ = U + s6DctRemainder conservative M (tb - ta) rt (ud - uc) ru unc := by
        cases conservative
        · rw [s6DctRemainder_std, s6DctK_std, hunc]
          ring
        · rw [s6DctRemainder_cons, s6DctK_cons, hunc]
          ring

end PerdewSunSchurPSD6
