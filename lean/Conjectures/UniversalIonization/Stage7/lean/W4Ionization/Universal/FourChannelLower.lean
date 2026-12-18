import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.FourChannelArith

namespace W4Ionization.Universal

open MeasureTheory
open scoped InnerProductSpace ENNReal

set_option maxHeartbeats 1500000

private def dirToPos' (x : Direction) : Position := WithLp.toLp 2 x

private theorem dirToPos'_inner (x y : Direction) :
    ⟪dirToPos' x, dirToPos' y⟫_ℝ = directionDot x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dirToPos', directionDot, dotProduct, mul_comm]

private theorem dirToPos'_norm (x : Direction) (hx : directionDot x x = 1) :
    ‖dirToPos' x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, one_pow]
  simpa [dirToPos', directionDot, sq] using hx

private theorem radial_legendre_psd {ι : Type*} [Fintype ι] {R : ι → ι → ℝ}
    (hR : FinitePSD R) (x : ι → Direction)
    (hx : ∀ i, directionDot (x i) (x i) = 1) (l : ℕ) :
    FinitePSD (fun i j => R i j * legendre l (directionDot (x i) (x j))) := by
  intro w
  have hpos : (0 : ℝ) < 2 * (l:ℝ) + 1 := by positivity
  have hrep (i j : ι) : legendre l (directionDot (x i) (x j)) =
      (2 * (l:ℝ) + 1) * ∫ z, legendre l ⟪dirToPos' (x i), z⟫_ℝ *
        legendre l ⟪dirToPos' (x j), z⟫_ℝ ∂sphereLaw := by
    rw [← dirToPos'_inner,
      sphereLaw_legendre_reproducing l (dirToPos'_norm (x i) (hx i)) (dirToPos'_norm (x j) (hx j))]
    field_simp
  have hint (i j : ι) : Integrable (fun z : Position =>
      w i * w j * (R i j * (legendre l ⟪dirToPos' (x i), z⟫_ℝ *
        legendre l ⟪dirToPos' (x j), z⟫_ℝ))) sphereLaw := by
    have hcont : Continuous (fun z : Position =>
        w i * w j * (R i j * (legendre l ⟪dirToPos' (x i), z⟫_ℝ *
          legendre l ⟪dirToPos' (x j), z⟫_ℝ))) :=
      continuous_const.mul (continuous_const.mul
        (((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).mul
          ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id))))
    obtain ⟨M, hM⟩ := (isCompact_sphere (0:Position) 1).exists_bound_of_continuousOn hcont.continuousOn
    refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [sphereLaw_unit] with z hz
    exact hM z (by simpa [Metric.mem_sphere] using hz)
  have hterm (i j : ι) :
      w i * w j * (R i j * legendre l (directionDot (x i) (x j))) =
      (2 * (l:ℝ) + 1) * ∫ z, w i * w j * (R i j * (legendre l ⟪dirToPos' (x i), z⟫_ℝ *
        legendre l ⟪dirToPos' (x j), z⟫_ℝ)) ∂sphereLaw := by
    rw [hrep i j]
    have hpull : (fun z : Position => w i * w j * (R i j * (legendre l ⟪dirToPos' (x i), z⟫_ℝ *
        legendre l ⟪dirToPos' (x j), z⟫_ℝ))) =
        fun z => (w i * w j * R i j) * (legendre l ⟪dirToPos' (x i), z⟫_ℝ *
          legendre l ⟪dirToPos' (x j), z⟫_ℝ) := by funext z; ring
    rw [hpull, integral_const_mul]
    ring
  change 0 ≤ ∑ i, ∑ j, w i * w j * (R i j * legendre l (directionDot (x i) (x j)))
  simp_rw [hterm, ← Finset.mul_sum]
  apply mul_nonneg hpos.le
  simp_rw [← integral_finsetSum _ (fun j _ => hint _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  apply integral_nonneg
  intro z
  change (0 : ℝ) ≤ ∑ i, ∑ j, w i * w j * (R i j * (legendre l ⟪dirToPos' (x i), z⟫_ℝ *
    legendre l ⟪dirToPos' (x j), z⟫_ℝ))
  exact scale_psd hR (fun i => legendre l ⟪dirToPos' (x i), z⟫_ℝ) w

private theorem factored_four_residual (s κ : ℚ) (ds : List FourTerm) (u t : ℝ) :
    scaledFourResidual s κ ds u t = Real.exp (-((s:ℝ)-1)*u)*
      (fourChannelKernel s u t - (κ:ℝ)*Real.cosh (((s:ℝ)-1)*u) -
        (ds.map (fun d => d.value u t)).sum) := by
  let G := Real.exp (-((s:ℝ)-1)*u)
  have shift (d : FourTerm) :
      ({d with rate := d.rate+(s-1), coefficient := -d.coefficient} : FourTerm).value u t =
        -G*d.value u t := by
    dsimp [FourTerm.value,G]
    push_cast
    rw [show -((d.rate:ℝ)+((s:ℝ)-1))*u = -((s:ℝ)-1)*u+(-(d.rate:ℝ)*u) by ring,
      Real.exp_add]
    ring
  have shifted : ((ds.map (fun d => {d with rate := d.rate+(s-1), coefficient := -d.coefficient})).map
      (fun d => d.value u t)).sum = -G*(ds.map (fun d => d.value u t)).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih => simp only [List.map_cons,List.sum_cons,shift,ih,mul_add]
  have factor (n : ℝ) : G * Real.exp (-n*u) * Real.cosh ((s:ℝ)*u) =
      (Real.exp (-(n-1)*u)+Real.exp (-(2*(s:ℝ)+n-1)*u))/2 := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add]
    simp only [G, ← Real.exp_add]
    congr 3 <;> ring
  have threshold : G * Real.cosh (((s:ℝ)-1)*u) =
      (1+Real.exp (-2*((s:ℝ)-1)*u))/2 := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add]
    simp only [G, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    congr 3; ring
  simp only [scaledFourResidual,fourResidualTerms,List.map_append,List.sum_append,shifted,
    List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
  simp only [FourTerm.value,
    fourChannelKernel,threeChannelKernel,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3 : Fin 4).val = 3 by rfl, legendre_zero,legendre_one,legendre_two]
  push_cast
  simp only [zero_mul,Real.cos_zero,mul_one]
  linear_combination (norm := skip) -factor 1 - t*factor 3 -
    ((3*t^2-1)/2)*factor 5 - legendre 3 t*factor 7 + (κ:ℝ)*threshold
  norm_num [G, show 2*(s:ℝ)+1-1 = 2*(s:ℝ) by ring,
    show 2*(s:ℝ)+3-1 = 2*(s:ℝ)+2 by ring,
    show 2*(s:ℝ)+5-1 = 2*(s:ℝ)+4 by ring,
    show 2*(s:ℝ)+7-1 = 2*(s:ℝ)+6 by ring]
  ring

private theorem damped_cosine_psd {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (r f : ℝ) (hr : 0 ≤ r) :
    FinitePSD (fun i j => Real.exp (-r*|u i-u j|) * Real.cos (f*(u i-u j))) := by
  intro w
  simp_rw [mul_sub,Real.cos_sub,mul_add,Finset.sum_add_distrib]
  exact add_nonneg (scale_psd (laplace_psd u r hr) (fun i => Real.cos (f*u i)) w)
    (scale_psd (laplace_psd u r hr) (fun i => Real.sin (f*u i)) w)

private theorem four_dictionary_psd {ι : Type*} [Fintype ι] (ds : List FourTerm) (u : ι → ℝ)
    (x : ι → Direction) (hx : ∀ i, directionDot (x i) (x i) = 1)
    (hd : ∀ d ∈ ds, 0 ≤ d.rate ∧ 0 ≤ d.coefficient) :
    FinitePSD (fun i j => (ds.map (fun d => d.value |u i-u j| (directionDot (x i) (x j)))).sum) := by
  induction ds with
  | nil => intro w; simp
  | cons d ds ih =>
    intro w
    have h := hd d (by simp)
    let K (i j : ι) := Real.exp (-(d.rate:ℝ)*|u i-u j|)*Real.cos ((d.frequency:ℝ)*(u i-u j))
    have hp : FinitePSD K := damped_cosine_psd u _ _ (by exact_mod_cast h.1)
    have hchan := radial_legendre_psd hp x hx d.degree.val
    have hcos (a b : ℝ) : Real.cos (a*|b|) = Real.cos (a*b) := by
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb]
      · rw [abs_of_nonpos hb,mul_neg,Real.cos_neg]
    have hv (i j : ι) :
        w i*w j*d.value |u i-u j| (directionDot (x i) (x j)) =
          (d.coefficient:ℝ)*(w i*w j*(K i j*legendre d.degree.val (directionDot (x i) (x j)))) := by
      dsimp [FourTerm.value,K]
      rw [hcos]
      ring
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,hv,← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (by exact_mod_cast h.2) (hchan w))
      (ih (fun e he => hd e (List.mem_cons_of_mem _ he)) w)

private theorem discrete_four_channel_of_residual {ι : Type*} [Fintype ι] (s κ : ℚ) (dict : List FourTerm)
    (hres : ∀ u t : ℝ, 0 ≤ u → |t| ≤ 1 → 0 ≤ scaledFourResidual s κ dict u t) (hds : ∀ d ∈ dict, 0 ≤ d.rate ∧ 0 ≤ d.coefficient)
    (u w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → Direction)
    (hx : ∀ i, directionDot (x i) (x i) = 1) :
    ∑ i, ∑ j, w i*w j*((κ:ℝ)*Real.cosh (((s:ℝ)-1)*|u i-u j|)) ≤
      ∑ i, ∑ j, w i*w j*fourChannelKernel s |u i-u j| (directionDot (x i) (x j)) := by
  have hdot (i j) : |directionDot (x i) (x j)| ≤ 1 := by
    have h₁ := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
      (fun a _ => sq_nonneg (x i a - x j a))
    have h₂ := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
      (fun a _ => sq_nonneg (x i a + x j a))
    have hi := hx i
    have hj := hx j
    simp only [directionDot, Fin.sum_univ_three] at *
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hi,hj]
  have hk (i j) := hres _ _ (abs_nonneg (u i-u j)) (hdot i j)
  have hlow (i j) := nonneg_of_mul_nonneg_right
    (factored_four_residual _ _ _ _ _ ▸ hk i j) (Real.exp_pos _)
  have hi (i j) := mul_nonneg (mul_nonneg (hw i) (hw j)) (hlow i j)
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => hi i j))
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  linarith only [h,four_dictionary_psd dict u x hx hds w]


private noncomputable def fourTruncatedDifference {α : Type*} (s κ : ℚ) (u w : α → ℝ)
    (x : α → Direction) (p : α × α) : ℝ :=
  w p.1*w p.2*(fourChannelKernel s |u p.1-u p.2| (directionDot (x p.1) (x p.2)) -
    (κ:ℝ)*Real.cosh (((s:ℝ)-1)*|u p.1-u p.2|))

private theorem measure_four_channel_of_residual {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s κ : ℚ) (dict : List FourTerm)
    (hres : ∀ u t : ℝ, 0 ≤ u → |t| ≤ 1 → 0 ≤ scaledFourResidual s κ dict u t)
    (hds : ∀ d ∈ dict, 0 ≤ d.rate ∧ 0 ≤ d.coefficient)
    (u w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (x : α → Direction)
    (hx : ∀ a, directionDot (x a) (x a) = 1)
    (hk : Integrable (fourTruncatedDifference s κ u w x) (μ.prod μ))
    (hd : Integrable (fun a => fourTruncatedDifference s κ u w x (a,a)) μ) :
    0 ≤ ∫ p, fourTruncatedDifference s κ u w x p ∂(μ.prod μ) := by
  apply pair_integral_nonneg μ _ hk hd
  intro n a
  have h := discrete_four_channel_of_residual s κ dict hres hds
    (u ∘ a) (w ∘ a) (fun i => hw (a i)) (x ∘ a) (fun i => hx (a i))
  simpa only [fourTruncatedDifference, mul_sub, Finset.sum_sub_distrib, sub_nonneg,
    Function.comp_apply] using h

private noncomputable def unitDir (x : Position) : Direction :=
  if x = 0 then (fun i => if i = 0 then 1 else 0) else fun i => (‖x‖⁻¹ • x) i

private theorem unitDir_norm (x : Position) : directionDot (unitDir x) (unitDir x) = 1 := by
  by_cases hx : x = 0
  · simp [unitDir, hx, directionDot]
  · simp only [unitDir, ite_eq_right hx, directionDot]
    have hsq := EuclideanSpace.real_norm_sq_eq x
    have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hsq ⊢
    have : (‖x‖⁻¹ * x 0) * (‖x‖⁻¹ * x 0) + (‖x‖⁻¹ * x 1) * (‖x‖⁻¹ * x 1) +
        (‖x‖⁻¹ * x 2) * (‖x‖⁻¹ * x 2) = (‖x‖⁻¹)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2) := by ring
    rw [this, ← hsq]
    field_simp

private theorem unitDir_dot_abs_le_one (x y : Position) :
    |directionDot (unitDir x) (unitDir y)| ≤ 1 := by
  have hx := unitDir_norm x
  have hy := unitDir_norm y
  have h1 := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
    (fun a _ => sq_nonneg (unitDir x a - unitDir y a))
  have h2 := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
    (fun a _ => sq_nonneg (unitDir x a + unitDir y a))
  simp only [directionDot, Fin.sum_univ_three] at *
  rw [abs_le]
  constructor <;> linarith only [h1, h2, hx, hy]

private theorem unitDir_dot_eq {x y : Position} (hx : x ≠ 0) (hy : y ≠ 0) :
    directionDot (unitDir x) (unitDir y) = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := by
  simp only [unitDir, ite_eq_right hx, ite_eq_right hy, directionDot, PiLp.smul_apply, smul_eq_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_three]
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

private theorem unitDir_measurable (i : Fin 3) : Measurable (fun x : Position => unitDir x i) := by
  have hite : (fun x : Position => unitDir x i) =
      Set.piecewise ({(0 : Position)} : Set Position) (fun _ => if i = 0 then (1:ℝ) else 0)
        (fun x => ‖x‖⁻¹ * x i) := by
    funext x
    by_cases hx : x = 0 <;> simp [unitDir, Set.piecewise, hx]
  rw [hite]
  apply Measurable.piecewise (measurableSet_singleton 0) measurable_const
  exact (measurable_norm.inv).mul ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable

private theorem unitDir_dot_measurable :
    Measurable (fun p : Position × Position => directionDot (unitDir p.1) (unitDir p.2)) := by
  unfold directionDot
  apply Finset.measurable_sum
  intro i _
  exact ((unitDir_measurable i).comp measurable_fst).mul ((unitDir_measurable i).comp measurable_snd)

private theorem dist_eq_max_mul_sqrt {x y : Position} (hx : x ≠ 0) (hy : y ≠ 0) :
    let q := min ‖x‖ ‖y‖ / max ‖x‖ ‖y‖
    let t := directionDot (unitDir x) (unitDir y)
    dist x y = max ‖x‖ ‖y‖ * Real.sqrt (1 - 2 * q * t + q^2) := by
  intro q t
  have hrx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hry : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmax : 0 < max ‖x‖ ‖y‖ := lt_of_lt_of_le hrx (le_max_left _ _)
  have hdot : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * t := by
    dsimp [t]; rw [unitDir_dot_eq hx hy]; field_simp
  have hsq_eq : (dist x y)^2 = (max ‖x‖ ‖y‖)^2 * (1 - 2 * q * t + q^2) := by
    rw [dist_eq_norm, norm_sub_sq_real, hdot]
    dsimp [q]
    have hprod : min ‖x‖ ‖y‖ * max ‖x‖ ‖y‖ = ‖x‖ * ‖y‖ := min_mul_max ‖x‖ ‖y‖
    have hsum : (min ‖x‖ ‖y‖)^2 + (max ‖x‖ ‖y‖)^2 = ‖x‖^2 + ‖y‖^2 := by
      rcases le_total ‖x‖ ‖y‖ with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    field_simp
    linear_combination 2 * t * hprod - hsum
  have hquad_nonneg : 0 ≤ 1 - 2 * q * t + q^2 := by
    have : 0 ≤ (max ‖x‖ ‖y‖)^2 * (1 - 2 * q * t + q^2) := by rw [← hsq_eq]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_right this (sq_pos_of_pos hmax)
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hmax.le (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hquad_nonneg, hsq_eq]

private theorem exp_neg_two_abs_log_div_two {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    Real.exp (-2 * |Real.log r / 2 - Real.log ρ / 2|) = min r ρ / max r ρ := by
  rcases le_total r ρ with h | h
  · rw [min_eq_left h, max_eq_right h]
    have hlog : Real.log r ≤ Real.log ρ := Real.log_le_log hr h
    rw [abs_of_nonpos (by linarith), show -2 * -(Real.log r / 2 - Real.log ρ / 2) =
        Real.log r - Real.log ρ by ring, Real.exp_sub, Real.exp_log hr, Real.exp_log hρ]
  · rw [min_eq_right h, max_eq_left h]
    have hlog : Real.log ρ ≤ Real.log r := Real.log_le_log hρ h
    rw [abs_of_nonneg (by linarith), show -2 * (Real.log r / 2 - Real.log ρ / 2) =
        Real.log ρ - Real.log r by ring, Real.exp_sub, Real.exp_log hr, Real.exp_log hρ]

private theorem monopole_factor_eq {s r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    let u1 := Real.log r / 2
    let u2 := Real.log ρ / 2
    let w1 := r ^ ((s - 1) / 2)
    let w2 := ρ ^ ((s - 1) / 2)
    w1 * w2 * Real.cosh (s * |u1 - u2|) * Real.exp (-|u1 - u2|) =
      (r^s + ρ^s) / (2 * max r ρ) := by
  intro u1 u2 w1 w2
  have hw1 : w1 = Real.exp ((s - 1) * u1) := by
    dsimp [w1, u1]; rw [Real.rpow_def_of_pos hr]; congr 1; ring
  have hw2 : w2 = Real.exp ((s - 1) * u2) := by
    dsimp [w2, u2]; rw [Real.rpow_def_of_pos hρ]; congr 1; ring
  have hrpow (a : ℝ) (ha : 0 < a) (p : ℝ) : Real.exp (2 * p * (Real.log a / 2)) = a ^ p := by
    rw [Real.rpow_def_of_pos ha]; congr 1; ring
  have heq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
      Real.exp ((s - 1) * (Real.log a / 2)) * Real.exp ((s - 1) * (Real.log b / 2)) *
        Real.cosh (s * (Real.log b / 2 - Real.log a / 2)) *
        Real.exp (-(Real.log b / 2 - Real.log a / 2)) =
      (a^s + b^s) / (2 * b) := by
    have h2b : Real.exp (2 * (Real.log b / 2)) = b := by
      rw [show 2 * (Real.log b / 2) = Real.log b by ring, Real.exp_log hb]
    apply (eq_div_iff (by positivity)).mpr
    rw [Real.cosh_eq]
    have h1 : Real.exp ((s - 1) * (Real.log a / 2)) * Real.exp ((s - 1) * (Real.log b / 2)) *
        Real.exp (s * (Real.log b / 2 - Real.log a / 2)) *
        Real.exp (-(Real.log b / 2 - Real.log a / 2)) * b = b^s := by
      conv_lhs => rhs; rw [← h2b]
      simp only [← Real.exp_add]
      rw [← hrpow b hb s]; congr 1; ring
    have h2 : Real.exp ((s - 1) * (Real.log a / 2)) * Real.exp ((s - 1) * (Real.log b / 2)) *
        Real.exp (-(s * (Real.log b / 2 - Real.log a / 2))) *
        Real.exp (-(Real.log b / 2 - Real.log a / 2)) * b = a^s := by
      conv_lhs => rhs; rw [← h2b]
      simp only [← Real.exp_add]
      rw [← hrpow a ha s]; congr 1; ring
    linarith only [h1, h2]
  rw [hw1, hw2]
  rcases le_total r ρ with h | h
  · rw [max_eq_right h, abs_of_nonpos (by dsimp [u1, u2]; linarith [Real.log_le_log hr h]), neg_sub]
    exact heq r ρ hr hρ h
  · rw [max_eq_left h, abs_of_nonneg (by dsimp [u1, u2]; linarith [Real.log_le_log hρ h])]
    have h' := heq ρ r hρ hr h
    have hswap : Real.exp ((s - 1) * u1) * Real.exp ((s - 1) * u2) =
        Real.exp ((s - 1) * u2) * Real.exp ((s - 1) * u1) := mul_comm _ _
    dsimp only [u1, u2] at hswap ⊢
    rw [hswap, h']
    ring

set_option maxHeartbeats 800000 in
/-- Annulus lower bound: for any probability measure supported on a compact annulus
    {r0 ≤ ‖x‖ ≤ R0} with 0 < r0 ≤ R0, the four-channel residual implies the full 3D Coulomb bound. -/
private theorem annulus_lower_bound {s κ : ℚ} (hs3 : (3:ℚ) ≤ s) (hs5 : s ≤ 5)
    (hκ0 : 0 ≤ κ) (dict : List FourTerm)
    (hres : ∀ u t : ℝ, 0 ≤ u → |t| ≤ 1 → 0 ≤ scaledFourResidual s κ dict u t)
    (hds : ∀ d ∈ dict, 0 ≤ d.rate ∧ 0 ≤ d.coefficient)
    {r0 R0 : ℝ} (hr0 : 0 < r0) (hR0 : r0 ≤ R0)
    (μ : Measure Position) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, r0 ≤ ‖x‖ ∧ ‖x‖ ≤ R0) :
    ENNReal.ofReal (κ:ℝ) * ∫⁻ x, radialMomentWeight (s:ℝ) x ∂μ ≤
      ∫⁻ p, coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
  by_cases htop : ∫⁻ p, coulombWeight (s:ℝ) p ∂(μ.prod μ) = ∞
  · rw [htop]; exact le_top
  have hR0_pos : 0 < R0 := lt_of_lt_of_le hr0 hR0
  have hs3R : (3:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs3
  have hs5R : (s:ℝ) ≤ 5 := by exact_mod_cast hs5
  have hκ0R : (0:ℝ) ≤ (κ:ℝ) := by exact_mod_cast hκ0
  let clamp (x : Position) : ℝ := max r0 (min R0 ‖x‖)
  have hclamp_lo (x : Position) : r0 ≤ clamp x := le_max_left _ _
  have hclamp_hi (x : Position) : clamp x ≤ R0 := max_le hR0 (min_le_left _ _)
  have hclamp_pos (x : Position) : 0 < clamp x := lt_of_lt_of_le hr0 (hclamp_lo x)
  have hclamp_ae : ∀ᵐ x ∂μ, clamp x = ‖x‖ := by
    filter_upwards [hsupp] with x ⟨hlo, hhi⟩
    dsimp [clamp]
    rw [min_eq_right hhi, max_eq_right hlo]
  let u (x : Position) : ℝ := Real.log (clamp x) / 2
  let w (x : Position) : ℝ := (clamp x) ^ (((s:ℝ) - 1) / 2)
  have hw_nonneg (x : Position) : 0 ≤ w x := Real.rpow_nonneg (hclamp_pos x).le _
  have hw_bound (x : Position) : w x ≤ R0 ^ (((s:ℝ) - 1) / 2) :=
    Real.rpow_le_rpow (hclamp_pos x).le (hclamp_hi x) (by linarith)
  have hu_bound (x y : Position) : |u x - u y| ≤ Real.log (R0 / r0) / 2 := by
    have hlo (a : Position) : Real.log r0 / 2 ≤ u a := by
      dsimp [u]; gcongr; exact hclamp_lo a
    have hhi (a : Position) : u a ≤ Real.log R0 / 2 := by
      dsimp [u]; gcongr; exact hclamp_hi a
    rw [Real.log_div (lt_of_lt_of_le hr0 hR0).ne' hr0.ne', abs_le]
    constructor <;> linarith [hlo x, hhi x, hlo y, hhi y]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_norm)
  have hu_cont : Continuous u :=
    (Real.continuousOn_log.comp_continuous hclamp_cont (fun x => (hclamp_pos x).ne')).div_const 2
  have hw_cont : Continuous w :=
    hclamp_cont.rpow_const (fun x => Or.inl (hclamp_pos x).ne')
  -- Bound for every multipole kernel K_l
  let Mbound : ℝ := (R0 ^ (((s:ℝ) - 1) / 2))^2 * Real.cosh ((s:ℝ) * (Real.log (R0 / r0) / 2))
  have hMbound_nonneg : 0 ≤ Mbound := by
    dsimp [Mbound]; exact mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le
  let K (l : ℕ) (p : Position × Position) : ℝ :=
    w p.1 * w p.2 * Real.exp (-(2 * (l:ℝ) + 1) * |u p.1 - u p.2|) *
      Real.cosh ((s:ℝ) * |u p.1 - u p.2|) * legendre l (directionDot (unitDir p.1) (unitDir p.2))
  have hK_meas (l : ℕ) : Measurable (K l) := by
    have h1 : Measurable (fun p : Position × Position => w p.1 * w p.2) :=
      (hw_cont.measurable.comp measurable_fst).mul (hw_cont.measurable.comp measurable_snd)
    have habs : Measurable (fun p : Position × Position => |u p.1 - u p.2|) :=
      ((hu_cont.measurable.comp measurable_fst).sub (hu_cont.measurable.comp measurable_snd)).abs
    have h2 : Measurable (fun p : Position × Position =>
        Real.exp (-(2 * (l:ℝ) + 1) * |u p.1 - u p.2|)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul habs)
    have h3 : Measurable (fun p : Position × Position => Real.cosh ((s:ℝ) * |u p.1 - u p.2|)) :=
      Real.continuous_cosh.measurable.comp (measurable_const.mul habs)
    have h4 : Measurable (fun p : Position × Position =>
        legendre l (directionDot (unitDir p.1) (unitDir p.2))) :=
      (legendrePoly l).continuous.measurable.comp unitDir_dot_measurable
    exact (((h1.mul h2).mul h3).mul h4)
  have hK_bound (l : ℕ) (p : Position × Position) : |K l p| ≤ Mbound := by
    dsimp [K, Mbound]
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (hw_nonneg p.1), abs_of_nonneg (hw_nonneg p.2),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.cosh_pos _)]
    have he1 : Real.exp (-(2 * (l:ℝ) + 1) * |u p.1 - u p.2|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [show (0:ℝ) ≤ 2 * (l:ℝ) + 1 by positivity]) (abs_nonneg _))
    have hc : Real.cosh ((s:ℝ) * |u p.1 - u p.2|) ≤ Real.cosh ((s:ℝ) * (Real.log (R0 / r0) / 2)) := by
      have harg : (s:ℝ) * |u p.1 - u p.2| ≤ (s:ℝ) * (Real.log (R0 / r0) / 2) :=
        mul_le_mul_of_nonneg_left (hu_bound p.1 p.2) (by linarith)
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _)),
          abs_of_nonneg (mul_nonneg (by linarith) (div_nonneg (Real.log_nonneg ((one_le_div hr0).mpr hR0)) (by norm_num)))]
        exact harg)
    have hp : |legendre l (directionDot (unitDir p.1) (unitDir p.2))| ≤ 1 :=
      abs_legendre_le_one l (unitDir_dot_abs_le_one p.1 p.2)
    have hww : w p.1 * w p.2 ≤ (R0 ^ (((s:ℝ) - 1) / 2))^2 := by
      rw [sq]
      exact mul_le_mul (hw_bound p.1) (hw_bound p.2) (hw_nonneg p.2) (Real.rpow_nonneg hR0_pos.le _)
    calc w p.1 * w p.2 * Real.exp (-(2 * (l:ℝ) + 1) * |u p.1 - u p.2|) *
          Real.cosh ((s:ℝ) * |u p.1 - u p.2|) * |legendre l (directionDot (unitDir p.1) (unitDir p.2))|
        ≤ w p.1 * w p.2 * 1 * Real.cosh ((s:ℝ) * |u p.1 - u p.2|) * 1 := by
          gcongr
      _ = w p.1 * w p.2 * Real.cosh ((s:ℝ) * |u p.1 - u p.2|) := by ring
      _ ≤ (R0 ^ (((s:ℝ) - 1) / 2))^2 * Real.cosh ((s:ℝ) * (Real.log (R0 / r0) / 2)) := by
          gcongr
  have hK_int (l : ℕ) : Integrable (K l) (μ.prod μ) :=
    (integrable_const Mbound).mono' (hK_meas l).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hK_bound l p)
  have hK_diag_int (l : ℕ) : Integrable (fun x => K l (x, x)) μ := by
    have hm : Measurable (fun x : Position => K l (x, x)) :=
      (hK_meas l).comp (measurable_id.prodMk measurable_id)
    exact (integrable_const Mbound).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hK_bound l (x, x))
  -- Every higher multipole l ≥ 4 has nonnegative pair integral
  have hK_nonneg (l : ℕ) (hl : 4 ≤ l) : 0 ≤ ∫ p, K l p ∂(μ.prod μ) := by
    apply pair_integral_nonneg μ (K l) (hK_int l) (hK_diag_int l)
    intro n a
    have hpsd := higher_multipole_l4_psd (fun i => u (a i)) (fun i => unitDir (a i))
      (fun i => unitDir_norm (a i)) hs3R hs5R hl (fun i => w (a i))
    convert hpsd using 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [K]; ring
  let C (p : Position × Position) : ℝ :=
    (κ:ℝ) * (w p.1 * w p.2 * Real.cosh (((s:ℝ) - 1) * |u p.1 - u p.2|))
  have hC_cont : Continuous C :=
    continuous_const.mul (((hw_cont.comp continuous_fst).mul (hw_cont.comp continuous_snd)).mul
      (Real.continuous_cosh.comp (continuous_const.mul
        (((hu_cont.comp continuous_fst).sub (hu_cont.comp continuous_snd)).abs))))
  have hC_int : Integrable C (μ.prod μ) := by
    refine (integrable_const ((κ:ℝ)*Mbound)).mono' hC_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have harg : ((s:ℝ) - 1) * |u p.1 - u p.2| ≤ (s:ℝ) * (Real.log (R0 / r0) / 2) :=
      (mul_le_mul_of_nonneg_right (by linarith : (s:ℝ)-1 ≤ s) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hu_bound p.1 p.2) (by linarith))
    have hc : Real.cosh (((s:ℝ) - 1) * |u p.1-u p.2|) ≤
        Real.cosh ((s:ℝ) * (Real.log (R0/r0)/2)) := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]
      exact harg.trans (le_abs_self _)
    have hww : w p.1 * w p.2 ≤ (R0 ^ (((s:ℝ)-1)/2))^2 := by
      rw [sq]
      exact mul_le_mul (hw_bound p.1) (hw_bound p.2) (hw_nonneg p.2)
        (Real.rpow_nonneg hR0_pos.le _)
    dsimp [C, Mbound]
    rw [abs_of_nonneg (mul_nonneg hκ0R
      (mul_nonneg (mul_nonneg (hw_nonneg _) (hw_nonneg _)) (Real.cosh_pos _).le))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hww hc (Real.cosh_pos _).le (sq_nonneg _)) hκ0R
  have hsplit (p : Position × Position) : fourTruncatedDifference s κ u w unitDir p =
      (∑ l ∈ Finset.range 4, K l p) - C p := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, fourTruncatedDifference,
      C, K, fourChannelKernel, threeChannelKernel, legendre_zero, legendre_one, legendre_two]
    norm_num
    ring
  have hsum_int : Integrable (fun p => ∑ l ∈ Finset.range 4, K l p) (μ.prod μ) :=
    integrable_finsetSum _ (fun l _ => hK_int l)
  have h4ch_int : Integrable (fourTruncatedDifference s κ u w unitDir) (μ.prod μ) := by
    rw [show fourTruncatedDifference s κ u w unitDir =
      (fun p => (∑ l ∈ Finset.range 4, K l p) - C p) from funext hsplit]
    exact hsum_int.sub hC_int
  have h4ch_diag_int : Integrable (fun x => fourTruncatedDifference s κ u w unitDir (x,x)) μ := by
    have hdiag (x : Position) : fourTruncatedDifference s κ u w unitDir (x,x) =
        (4-(κ:ℝ))*(w x)^2 := by
      simp [fourTruncatedDifference, fourChannelKernel_diagonal, unitDir_norm]
      ring
    simp_rw [hdiag]
    refine (integrable_const (|4-(κ:ℝ)| *(R0 ^ (((s:ℝ)-1)/2))^2)).mono'
      (continuous_const.mul (hw_cont.pow 2)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hw_nonneg x)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw_nonneg x) (hw_bound x) 2) (abs_nonneg _)
  have h4ch_nonneg : 0 ≤ ∫ p, fourTruncatedDifference s κ u w unitDir p ∂(μ.prod μ) :=
    measure_four_channel_of_residual μ s κ dict hres hds u w hw_nonneg unitDir unitDir_norm
      h4ch_int h4ch_diag_int
  -- Express ∫ w(x) w(y) cosh((s-1)|u x - u y|) = ∫ ‖x‖^(s-1) ∂μ
  let M0 : ℝ := ∫ x, (clamp x) ^ ((s:ℝ) - 1) ∂μ
  have hM0_int : Integrable (fun x : Position => (clamp x) ^ ((s:ℝ) - 1)) μ := by
    have hc : Continuous (fun x : Position => (clamp x) ^ ((s:ℝ) - 1)) :=
      hclamp_cont.rpow_const (fun x => Or.inl (hclamp_pos x).ne')
    refine (integrable_const (R0 ^ ((s:ℝ) - 1))).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hclamp_pos x).le _)]
    exact Real.rpow_le_rpow (hclamp_pos x).le (hclamp_hi x) (by linarith)
  have hM0_lintegral : ENNReal.ofReal M0 = ∫⁻ x, radialMomentWeight (s:ℝ) x ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hM0_int
      (ae_of_all _ fun x => Real.rpow_nonneg (hclamp_pos x).le _)]
    apply lintegral_congr_ae
    filter_upwards [hclamp_ae] with x hx
    simp [radialMomentWeight, hx]
  have hcosh_int_eq :
      ∫ p, w p.1 * w p.2 * Real.cosh (((s:ℝ) - 1) * |u p.1 - u p.2|) ∂(μ.prod μ) = M0 := by
    have hpt (p : Position × Position) :
        w p.1 * w p.2 * Real.cosh (((s:ℝ) - 1) * |u p.1 - u p.2|) =
          ((clamp p.1) ^ ((s:ℝ) - 1) + (clamp p.2) ^ ((s:ℝ) - 1)) / 2 := by
      have hw1 : w p.1 = Real.exp (((s:ℝ) - 1) * u p.1) := by
        dsimp [w, u]; rw [Real.rpow_def_of_pos (hclamp_pos p.1)]; congr 1; ring
      have hw2 : w p.2 = Real.exp (((s:ℝ) - 1) * u p.2) := by
        dsimp [w, u]; rw [Real.rpow_def_of_pos (hclamp_pos p.2)]; congr 1; ring
      have he1 : Real.exp (2 * ((s:ℝ) - 1) * u p.1) = (clamp p.1) ^ ((s:ℝ) - 1) := by
        dsimp [u]; rw [Real.rpow_def_of_pos (hclamp_pos p.1)]; congr 1; ring
      have he2 : Real.exp (2 * ((s:ℝ) - 1) * u p.2) = (clamp p.2) ^ ((s:ℝ) - 1) := by
        dsimp [u]; rw [Real.rpow_def_of_pos (hclamp_pos p.2)]; congr 1; ring
      rw [hw1, hw2, weighted_cosh_moment, he1, he2]
    simp_rw [hpt, integral_div]
    have h1 : Integrable (fun p : Position × Position => (clamp p.1) ^ ((s:ℝ) - 1)) (μ.prod μ) :=
      hM0_int.comp_fst μ
    have h2 : Integrable (fun p : Position × Position => (clamp p.2) ^ ((s:ℝ) - 1)) (μ.prod μ) :=
      hM0_int.comp_snd μ
    rw [integral_add h1 h2]
    have hi1 : ∫ p : Position × Position, (clamp p.1) ^ ((s:ℝ) - 1) ∂(μ.prod μ) = M0 := by
      rw [integral_prod _ h1]; simp [M0]
    have hi2 : ∫ p : Position × Position, (clamp p.2) ^ ((s:ℝ) - 1) ∂(μ.prod μ) = M0 := by
      rw [integral_prod_symm _ h2]; simp [M0]
    rw [hi1, hi2]; ring
  have hK_lower : (κ:ℝ) * M0 ≤ ∑ l ∈ Finset.range 4, ∫ p, K l p ∂(μ.prod μ) := by
    simp_rw [hsplit] at h4ch_nonneg
    rw [integral_sub hsum_int hC_int,
      integral_finsetSum _ (fun l _ => hK_int l)] at h4ch_nonneg
    dsimp [C] at h4ch_nonneg
    rw [integral_const_mul, hcosh_int_eq] at h4ch_nonneg
    exact sub_nonneg.mp h4ch_nonneg
  -- Now compare with the Abel-damped Coulomb kernel for every z ∈ (0, 1)
  let E : ℝ := (∫⁻ p, coulombWeight (s:ℝ) p ∂(μ.prod μ)).toReal
  have hE_eq : ENNReal.ofReal E = ∫⁻ p, coulombWeight (s:ℝ) p ∂(μ.prod μ) :=
    ENNReal.ofReal_toReal htop
  have hAbel (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
      (κ:ℝ) * M0 - 6 * (1 - z) * Mbound ≤ (1 / Real.sqrt z) * E := by
    let Fz (p : Position × Position) : ℝ := ∑' l : ℕ, z^l * K l p
    have hFz_sum : HasSum (fun l : ℕ => ∫ p, z^l * K l p ∂(μ.prod μ)) (∫ p, Fz p ∂(μ.prod μ)) := by
      apply hasSum_integral_of_dominated_convergence (bound := fun l _ => z^l * Mbound)
      · intro l; exact ((hK_int l).const_mul (z^l)).aestronglyMeasurable
      · intro l; refine ae_of_all _ fun p => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_mul_of_nonneg_left (hK_bound l p) (pow_nonneg hz0.le l)
      · refine ae_of_all _ fun _ => (summable_geometric_of_lt_one hz0.le hz1).mul_right Mbound
      · exact integrable_const _
      · refine ae_of_all _ fun p => ?_
        have hs : Summable (fun l : ℕ => z^l * K l p) := by
          refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hz0.le hz1).mul_right Mbound) ?_
          intro l
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
          exact mul_le_mul_of_nonneg_left (hK_bound l p) (pow_nonneg hz0.le l)
        exact hs.hasSum
    -- Compare the retained multipoles before taking the Abel limit.
    have hFz_lower : (κ:ℝ) * M0 - 6 * (1 - z) * Mbound ≤ ∫ p, Fz p ∂(μ.prod μ) := by
      have htail_sum : HasSum (fun l : ℕ => ∫ p, z^(l+4) * K (l+4) p ∂(μ.prod μ))
          ((∫ p, Fz p ∂(μ.prod μ)) - ∑ l ∈ Finset.range 4, ∫ p, z^l * K l p ∂(μ.prod μ)) :=
        (hasSum_nat_add_iff' 4).mpr hFz_sum
      have htail := htail_sum.nonneg (fun l => by
        rw [integral_const_mul]
        exact mul_nonneg (pow_nonneg hz0.le _) (hK_nonneg (l+4) (by omega)))
      simp_rw [integral_const_mul] at htail
      have herr (l : ℕ) : (1-z^l) * (∫ p, K l p ∂(μ.prod μ)) ≤ l*(1-z)*Mbound := by
        have hpow : 1-z^l ≤ l*(1-z) := by
          induction l with
          | zero => simp
          | succ l ih =>
            rw [pow_succ, Nat.cast_succ]
            have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hz0.le hz1.le (n := l))
              (sub_nonneg.mpr hz1.le)
            nlinarith only [h, ih]
        have hI : (∫ p, K l p ∂(μ.prod μ)) ≤ Mbound :=
          ((le_abs_self _).trans abs_integral_le_integral_abs).trans (by
            simpa using integral_mono (hK_int l).abs (integrable_const Mbound) (fun p => hK_bound l p))
        exact (mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr (pow_le_one₀ hz0.le hz1.le))).trans
          (mul_le_mul_of_nonneg_right hpow hMbound_nonneg)
      have h := Finset.sum_le_sum (s := Finset.range 4) (fun l _ => herr l)
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at h
      have hsum : (∑ l ∈ Finset.range 4, (l:ℝ)*(1-z)*Mbound) = 6*(1-z)*Mbound := by
        simp [Finset.sum_range_succ]
        ring
      rw [hsum] at h
      linarith only [h, htail, hK_lower]
    -- Upper bound: Fz p ≤ (1/√z) * coulombWeight s p a.e. in ℝ≥0∞
    have hFz_int : Integrable Fz (μ.prod μ) := by
      have hm : Measurable Fz := by
        unfold Fz
        exact Measurable.tsum (fun l => measurable_const.mul (hK_meas l))
      refine (integrable_const (∑' l : ℕ, z^l * Mbound)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs]
      dsimp [Fz]
      have hs : Summable (fun l : ℕ => z^l * Mbound) :=
        (summable_geometric_of_lt_one hz0.le hz1).mul_right Mbound
      have hterm_le (l : ℕ) : ‖z^l * K l p‖ ≤ z^l * Mbound := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_mul_of_nonneg_left (hK_bound l p) (pow_nonneg hz0.le l)
      have hsn : Summable (fun l : ℕ => ‖z^l * K l p‖) :=
        hs.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm_le hs)
    have hFz_ae_both : ∀ᵐ p ∂(μ.prod μ),
        0 ≤ Fz p ∧ ENNReal.ofReal (Fz p) ≤ ENNReal.ofReal (1 / Real.sqrt z) * coulombWeight (s:ℝ) p := by
      have hae1 : ∀ᵐ p ∂(μ.prod μ), r0 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ R0 :=
        Measure.quasiMeasurePreserving_fst.ae hsupp
      have hae2 : ∀ᵐ p ∂(μ.prod μ), r0 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ R0 :=
        Measure.quasiMeasurePreserving_snd.ae hsupp
      filter_upwards [hae1, hae2] with ⟨x, y⟩ ⟨hxlo, hxhi⟩ ⟨hylo, hyhi⟩
      have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr0 hxlo)
      have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr0 hylo)
      have hrx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hry : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hcx : clamp x = ‖x‖ := by dsimp [clamp]; rw [min_eq_right hxhi, max_eq_right hxlo]
      have hcy : clamp y = ‖y‖ := by dsimp [clamp]; rw [min_eq_right hyhi, max_eq_right hylo]
      let q := min ‖x‖ ‖y‖ / max ‖x‖ ‖y‖
      let t := directionDot (unitDir x) (unitDir y)
      have hq0 : 0 ≤ q := div_nonneg (le_min hrx.le hry.le) (le_trans hrx.le (le_max_left _ _))
      have hq1 : q ≤ 1 := (div_le_one (lt_of_lt_of_le hrx (le_max_left _ _))).mpr (min_le_max)
      have hzq : |z * q| < 1 := by
        rw [abs_of_nonneg (mul_nonneg hz0.le hq0)]
        exact (mul_le_of_le_one_right hz0.le hq1).trans_lt hz1
      have ht : |t| ≤ 1 := unitDir_dot_abs_le_one x y
      have hgen := hasSum_legendre_generating hzq ht
      have hterm_eq (l : ℕ) : z^l * K l (x, y) =
          ((‖x‖^(s:ℝ) + ‖y‖^(s:ℝ)) / (2 * max ‖x‖ ‖y‖)) * ((z * q)^l * legendre l t) := by
        dsimp [K, q, t]
        have hu1 : u x = Real.log ‖x‖ / 2 := by simp [u, hcx]
        have hu2 : u y = Real.log ‖y‖ / 2 := by simp [u, hcy]
        have hw1 : w x = ‖x‖ ^ (((s:ℝ) - 1) / 2) := by simp [w, hcx]
        have hw2 : w y = ‖y‖ ^ (((s:ℝ) - 1) / 2) := by simp [w, hcy]
        rw [hu1, hu2, hw1, hw2]
        have hexp_split : Real.exp (-(2 * (l:ℝ) + 1) * |Real.log ‖x‖ / 2 - Real.log ‖y‖ / 2|) =
            Real.exp (-|Real.log ‖x‖ / 2 - Real.log ‖y‖ / 2|) *
              (Real.exp (-2 * |Real.log ‖x‖ / 2 - Real.log ‖y‖ / 2|))^l := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        rw [hexp_split, exp_neg_two_abs_log_div_two hrx hry, mul_pow]
        have hm := monopole_factor_eq (s := (s:ℝ)) hrx hry
        dsimp only at hm
        calc z^l * (‖x‖^(((s:ℝ) - 1)/2) * ‖y‖^(((s:ℝ) - 1)/2) *
              (Real.exp (-|Real.log ‖x‖ / 2 - Real.log ‖y‖ / 2|) * (min ‖x‖ ‖y‖ / max ‖x‖ ‖y‖)^l) *
              Real.cosh ((s:ℝ) * |Real.log ‖x‖ / 2 - Real.log ‖y‖ / 2|) * legendre l t)
            = (‖x‖^(((s:ℝ) - 1)/2) * ‖y‖^(((s:ℝ) - 1)/2) *
              Real.cosh ((s:ℝ) * |Real.log ‖x‖ / 2 - Real.log ‖y‖ / 2|) *
              Real.exp (-|Real.log ‖x‖ / 2 - Real.log ‖y‖ / 2|)) *
              (z^l * (min ‖x‖ ‖y‖ / max ‖x‖ ‖y‖)^l * legendre l t) := by ring
          _ = _ := by rw [hm]
      have hFz_val : Fz (x, y) =
          ((‖x‖^(s:ℝ) + ‖y‖^(s:ℝ)) / (2 * max ‖x‖ ‖y‖)) *
            (1 / Real.sqrt (1 - 2 * (z * q) * t + (z * q)^2)) := by
        dsimp [Fz]
        simp_rw [hterm_eq]
        rw [tsum_mul_left, hgen.tsum_eq]
      rw [hFz_val]
      have hmax_pos : 0 < max ‖x‖ ‖y‖ := lt_of_lt_of_le hrx (le_max_left _ _)
      have hfactor_nonneg : 0 ≤ (‖x‖^(s:ℝ) + ‖y‖^(s:ℝ)) / (2 * max ‖x‖ ‖y‖) := by positivity
      refine ⟨mul_nonneg hfactor_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), ?_⟩
      by_cases hxy : x = y
      · subst y
        have hv : ENNReal.ofReal ((‖x‖^(s:ℝ) + ‖x‖^(s:ℝ)) / 2) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        unfold coulombWeight
        rw [dist_self, ENNReal.ofReal_zero, ENNReal.div_zero hv,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
        exact le_top
      · have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
        have hdist_eq : dist x y = max ‖x‖ ‖y‖ * Real.sqrt (1 - 2 * q * t + q^2) :=
          dist_eq_max_mul_sqrt hx0 hy0
        have hquad_pos : 0 < 1 - 2 * q * t + q^2 := by
          have hsq : Real.sqrt (1 - 2 * q * t + q^2) > 0 := by
            have : 0 < max ‖x‖ ‖y‖ * Real.sqrt (1 - 2 * q * t + q^2) := by rwa [← hdist_eq]
            exact pos_of_mul_pos_right this hmax_pos.le
          exact Real.sqrt_pos.mp hsq
        have hdom := abel_coulomb_domination hq0 hq1 hz0 hz1.le hquad_pos
        have hreal : ((‖x‖^(s:ℝ) + ‖y‖^(s:ℝ)) / (2 * max ‖x‖ ‖y‖)) *
            (1 / Real.sqrt (1 - 2 * (z * q) * t + (z * q)^2)) ≤
            (1 / Real.sqrt z) * (((‖x‖^(s:ℝ) + ‖y‖^(s:ℝ)) / 2) / dist x y) := by
          have h1 := mul_le_mul_of_nonneg_left hdom hfactor_nonneg
          refine h1.trans_eq ?_
          rw [hdist_eq]
          have hs_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
          have hq_pos : 0 < Real.sqrt (1 - 2 * q * t + q^2) := Real.sqrt_pos.mpr hquad_pos
          field_simp
        rw [coulombWeight, ← ENNReal.ofReal_div_of_pos hdist_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hreal
    have hFz_nn : ∀ᵐ p ∂(μ.prod μ), 0 ≤ Fz p := hFz_ae_both.mono (fun _ h => h.1)
    have hFz_ae_le : ∀ᵐ p ∂(μ.prod μ),
        ENNReal.ofReal (Fz p) ≤ ENNReal.ofReal (1 / Real.sqrt z) * coulombWeight (s:ℝ) p :=
      hFz_ae_both.mono (fun _ h => h.2)
    have hFz_upper : ∫ p, Fz p ∂(μ.prod μ) ≤ (1 / Real.sqrt z) * E := by
      have hle_enn : ENNReal.ofReal (∫ p, Fz p ∂(μ.prod μ)) ≤
          ENNReal.ofReal ((1 / Real.sqrt z) * E) := by
        calc ENNReal.ofReal (∫ p, Fz p ∂(μ.prod μ))
            = ∫⁻ p, ENNReal.ofReal (Fz p) ∂(μ.prod μ) :=
              ofReal_integral_eq_lintegral_ofReal hFz_int hFz_nn
          _ ≤ ∫⁻ p, ENNReal.ofReal (1 / Real.sqrt z) * coulombWeight (s:ℝ) p ∂(μ.prod μ) :=
              lintegral_mono_ae hFz_ae_le
          _ = ENNReal.ofReal (1 / Real.sqrt z) * ∫⁻ p, coulombWeight (s:ℝ) p ∂(μ.prod μ) :=
              lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)
          _ = ENNReal.ofReal (1 / Real.sqrt z) * ENNReal.ofReal E := by rw [hE_eq]
          _ = ENNReal.ofReal ((1 / Real.sqrt z) * E) := (ENNReal.ofReal_mul (by positivity)).symm
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) ENNReal.toReal_nonneg)).mp hle_enn
    linarith
  -- Take z → 1⁻ to deduce (κ:ℝ) * M0 ≤ E
  have hreal_bound : (κ:ℝ) * M0 ≤ E := by
    have hseq : ∀ n : ℕ, (κ:ℝ) * M0 - 6 * (1 - (1 - 1 / ((n:ℝ) + 2))) * Mbound ≤
        (1 / Real.sqrt (1 - 1 / ((n:ℝ) + 2))) * E := by
      intro n
      have hn : (2:ℝ) ≤ (n:ℝ) + 2 := by linarith
      have hpos : 0 < 1 - 1 / ((n:ℝ) + 2) := by
        have : 1 / ((n:ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
        linarith
      have hlt : 1 - 1 / ((n:ℝ) + 2) < 1 := by
        have : 0 < 1 / ((n:ℝ) + 2) := by positivity
        linarith
      exact hAbel _ hpos hlt
    have hztend : Filter.Tendsto (fun n : ℕ => (1:ℝ) - 1 / ((n:ℝ) + 2)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine hc.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring_nf
      simpa using tendsto_const_nhds.sub h0
    have hlhs : Filter.Tendsto (fun n : ℕ => (κ:ℝ) * M0 - 6 * (1 - (1 - 1 / ((n:ℝ) + 2))) * Mbound)
        Filter.atTop (nhds ((κ:ℝ) * M0)) := by
      have := (tendsto_const_nhds (x := (κ:ℝ) * M0)).sub
        (((tendsto_const_nhds (x := (6:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hztend)).mul
          (tendsto_const_nhds (x := Mbound)))
      simpa using this
    have hrhs : Filter.Tendsto (fun n : ℕ => (1 / Real.sqrt (1 - 1 / ((n:ℝ) + 2))) * E)
        Filter.atTop (nhds E) := by
      have hsq : Filter.Tendsto (fun n : ℕ => Real.sqrt (1 - 1 / ((n:ℝ) + 2))) Filter.atTop (nhds 1) := by
        have hc := (Real.continuous_sqrt.tendsto 1).comp hztend
        simpa [Function.comp_def] using hc
      have := ((tendsto_const_nhds (x := (1:ℝ))).div hsq (by norm_num)).mul (tendsto_const_nhds (x := E))
      simpa using this
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hseq)
  rw [← hM0_lintegral, ← hE_eq, ← ENNReal.ofReal_mul hκ0R]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- Main physical 3D bridge: any certified four-channel residual for 3 ≤ s ≤ 5 implies
    the universal variational lower bound κ ≤ beta3D s. -/
theorem beta3D_ge_of_four_channel {s κ : ℚ} (hs3 : (3:ℚ) ≤ s) (hs5 : s ≤ 5)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (dict : List FourTerm)
    (hres : ∀ u t : ℝ, 0 ≤ u → |t| ≤ 1 → 0 ≤ scaledFourResidual s κ dict u t)
    (hds : ∀ d ∈ dict, 0 ≤ d.rate ∧ 0 ≤ d.coefficient) :
    ENNReal.ofReal (κ:ℝ) ≤ beta3D (s:ℝ) := by
  have hs3R : (3:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs3
  have hs1 : (1:ℝ) < (s:ℝ) := by linarith
  have hκ0R : (0:ℝ) ≤ (κ:ℝ) := by exact_mod_cast hκ0
  have hκ1R : (κ:ℝ) ≤ 1 := by exact_mod_cast hκ1
  apply le_iInf
  intro trial
  let μ := trial.measure
  let _ : IsProbabilityMeasure μ := trial.probability
  apply (ENNReal.le_div_iff_mul_le (Or.inl trial.moment_pos.ne') (Or.inl trial.moment_finite)).mpr
  -- Split ℝ³ into {0} and S = {x ≠ 0}
  let S : Set Position := {(0 : Position)}ᶜ
  have hSm : MeasurableSet S := (measurableSet_singleton 0).compl
  have h0m : MeasurableSet ({(0 : Position)} : Set Position) := measurableSet_singleton 0
  have hmom_S : ∫⁻ x, radialMomentWeight (s:ℝ) x ∂μ = ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ := by
    rw [← lintegral_add_compl _ hSm]
    have h0 : ∫⁻ x in Sᶜ, radialMomentWeight (s:ℝ) x ∂μ = 0 := by
      have : Sᶜ = {(0 : Position)} := compl_compl _
      rw [this, lintegral_singleton]
      simp [radialMomentWeight, Real.zero_rpow (sub_pos.mpr hs1).ne']
    rw [h0, add_zero]
  -- Cross terms on ({0} × S) and (S × {0})
  have hcross1 : ∫⁻ p in ({(0:Position)} ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) =
      μ {0} * (ENNReal.ofReal (1/2) * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by
    rw [← Measure.prod_restrict, lintegral_prod]
    · have hinner (x : Position) : x ∈ ({(0:Position)} : Set Position) →
          ∫⁻ y in S, coulombWeight (s:ℝ) (x, y) ∂μ =
            ENNReal.ofReal (1/2) * ∫⁻ y in S, radialMomentWeight (s:ℝ) y ∂μ := by
        intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_congr_fun hSm
        intro y hy
        have hy0 : y ≠ 0 := hy
        have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hd : dist (0 : Position) y = ‖y‖ := by simp [dist_eq_norm]
        simp only [coulombWeight, radialMomentWeight, norm_zero, Real.zero_rpow (by linarith : (s:ℝ) ≠ 0),
          zero_add, hd, ← ENNReal.ofReal_div_of_pos hny]
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
        congr 1
        have hpow : ‖y‖^(s:ℝ) = ‖y‖^((s:ℝ) - 1) * ‖y‖ := by
          nth_rw 1 [show (s:ℝ) = ((s:ℝ) - 1) + 1 by ring]
          rw [Real.rpow_add hny, Real.rpow_one]
        rw [hpow]
        field_simp
      rw [setLIntegral_congr_fun h0m hinner, setLIntegral_const, mul_comm]
    · apply Measurable.aemeasurable
      unfold coulombWeight
      exact (ENNReal.measurable_ofReal.comp
        (((measurable_norm.comp measurable_fst).pow_const _ |>.add
          ((measurable_norm.comp measurable_snd).pow_const _)).div_const 2)).div
        (ENNReal.measurable_ofReal.comp (continuous_dist.measurable))
  have hcross2 : ∫⁻ p in (S ×ˢ {(0:Position)}), coulombWeight (s:ℝ) p ∂(μ.prod μ) =
      μ {0} * (ENNReal.ofReal (1/2) * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by
    rw [← Measure.prod_restrict, lintegral_prod_symm]
    · have hinner (y : Position) : y ∈ ({(0:Position)} : Set Position) →
          ∫⁻ x in S, coulombWeight (s:ℝ) (x, y) ∂μ =
            ENNReal.ofReal (1/2) * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ := by
        intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_congr_fun hSm
        intro x hx
        have hx0 : x ≠ 0 := hx
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hd : dist x (0 : Position) = ‖x‖ := by simp [dist_eq_norm]
        simp only [coulombWeight, radialMomentWeight, norm_zero, Real.zero_rpow (by linarith : (s:ℝ) ≠ 0),
          add_zero, hd, ← ENNReal.ofReal_div_of_pos hnx]
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
        congr 1
        have hpow : ‖x‖^(s:ℝ) = ‖x‖^((s:ℝ) - 1) * ‖x‖ := by
          nth_rw 1 [show (s:ℝ) = ((s:ℝ) - 1) + 1 by ring]
          rw [Real.rpow_add hnx, Real.rpow_one]
        rw [hpow]
        field_simp
      rw [setLIntegral_congr_fun h0m hinner, setLIntegral_const, mul_comm]
    · apply Measurable.aemeasurable
      unfold coulombWeight
      exact (ENNReal.measurable_ofReal.comp
        (((measurable_norm.comp measurable_fst).pow_const _ |>.add
          ((measurable_norm.comp measurable_snd).pow_const _)).div_const 2)).div
        (ENNReal.measurable_ofReal.comp (continuous_dist.measurable))
  -- Bound on S ×ˢ S via exhausting annuli A n = {1/(n+1) ≤ ‖x‖ ≤ n+1}
  let A (n : ℕ) : Set Position := {x : Position | 1 / ((n:ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (n:ℝ) + 1}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hA_mono : Monotone A := by
    intro m n hmn x ⟨hlo, hhi⟩
    have hmnR : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hmn
    refine ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hlo,
      hhi.trans (by linarith)⟩
  have hA_union : ⋃ n, A n = S := by
    ext x
    simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq, S, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hlo, _⟩ hx
      subst hx; simp at hlo; linarith [show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity]
    · intro hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨n1, hn1⟩ := exists_nat_gt (1 / ‖x‖)
      obtain ⟨n2, hn2⟩ := exists_nat_gt ‖x‖
      refine ⟨max n1 n2, ?_, ?_⟩
      · have h1 : 1 / ‖x‖ ≤ ((max n1 n2 : ℕ) : ℝ) + 1 := by
          have : (n1 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_left n1 n2
          linarith
        exact (div_le_iff₀ (by positivity)).mpr (by
          have := (div_le_iff₀ hnx).mp h1; linarith)
      · have : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_right n1 n2
        linarith
  have hA_bound (n : ℕ) :
      ENNReal.ofReal (κ:ℝ) * (μ (A n) * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ) ≤
        ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
    by_cases hμ0 : μ (A n) = 0
    · simp [hμ0]
    · have hμ_top : μ (A n) ≠ ∞ := measure_ne_top μ (A n)
      let ν : Measure Position := (μ (A n))⁻¹ • μ.restrict (A n)
      have hν_prob : IsProbabilityMeasure ν := by
        constructor
        simp [ν, ENNReal.inv_mul_cancel hμ0 hμ_top]
      have hν_supp : ∀ᵐ x ∂ν, 1 / ((n:ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (n:ℝ) + 1 := by
        rw [ae_iff]
        have hcomp : {x : Position | ¬(1 / ((n:ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (n:ℝ) + 1)} = (A n)ᶜ := rfl
        rw [hcomp]
        simp [ν, Measure.restrict_apply (hAm n).compl]
      have hba := annulus_lower_bound hs3 hs5 hκ0 dict hres hds
        (r0 := 1 / ((n:ℝ) + 1)) (R0 := (n:ℝ) + 1) (by positivity)
        (by
          have : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith) ν hν_supp
      have hν_mom : ∫⁻ x, radialMomentWeight (s:ℝ) x ∂ν =
          (μ (A n))⁻¹ * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ := by
        simp [ν, lintegral_smul_measure]
      have hν_prod : ν.prod ν = ((μ (A n))⁻¹ * (μ (A n))⁻¹) • (μ.prod μ).restrict (A n ×ˢ A n) := by
        dsimp [ν]
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict]
      have hν_coul : ∫⁻ p, coulombWeight (s:ℝ) p ∂(ν.prod ν) =
          ((μ (A n))⁻¹ * (μ (A n))⁻¹) * ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
        rw [hν_prod, lintegral_smul_measure, smul_eq_mul]
      rw [hν_mom, hν_coul] at hba
      have hmul : (μ (A n) * μ (A n)) * (ENNReal.ofReal (κ:ℝ) *
            ((μ (A n))⁻¹ * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ)) ≤
          (μ (A n) * μ (A n)) * (((μ (A n))⁻¹ * (μ (A n))⁻¹) *
            ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ)) := by gcongr
      have hcancel1 : μ (A n) * μ (A n) * (ENNReal.ofReal (κ:ℝ) *
          ((μ (A n))⁻¹ * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ)) =
          ENNReal.ofReal (κ:ℝ) * (μ (A n) * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ) := by
        calc μ (A n) * μ (A n) * (ENNReal.ofReal (κ:ℝ) *
              ((μ (A n))⁻¹ * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ))
            = ENNReal.ofReal (κ:ℝ) * (μ (A n) * ((μ (A n) * (μ (A n))⁻¹) *
                ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ)) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hμ0 hμ_top, one_mul]
      have hcancel2 : μ (A n) * μ (A n) * (((μ (A n))⁻¹ * (μ (A n))⁻¹) *
          ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ)) =
          ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
        calc μ (A n) * μ (A n) * (((μ (A n))⁻¹ * (μ (A n))⁻¹) *
              ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ))
            = (μ (A n) * (μ (A n))⁻¹) * (μ (A n) * (μ (A n))⁻¹) *
                ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hμ0 hμ_top, one_mul, one_mul]
      rw [hcancel1, hcancel2] at hmul
      refine hmul.trans (lintegral_mono_set ?_)
      have hsub : A n ⊆ S := by rw [← hA_union]; exact Set.subset_iUnion A n
      exact Set.prod_mono hsub hsub
  have hS_bound : ENNReal.ofReal (κ:ℝ) * (μ S * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) ≤
      ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
    have ht1 : Filter.Tendsto (fun n => μ (A n)) Filter.atTop (nhds (μ S)) := by
      rw [← hA_union]
      exact tendsto_measure_iUnion_atTop hA_mono
    have ht2 : Filter.Tendsto (fun n => ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ)
        Filter.atTop (nhds (∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ)) := by
      have hmom_eq : ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ =
          ⨆ n, ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ := by
        rw [← hA_union]
        have hind : ∀ x, (⋃ n, A n).indicator (radialMomentWeight (s:ℝ)) x =
            ⨆ n, (A n).indicator (radialMomentWeight (s:ℝ)) x := by
          intro x
          by_cases hx : x ∈ ⋃ n, A n
          · rw [Set.indicator_of_mem hx]
            obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
            apply le_antisymm
            · exact le_iSup_of_le m (by rw [Set.indicator_of_mem hm])
            · exact iSup_le fun n => Set.indicator_le_self' (fun _ _ => bot_le) x
          · rw [Set.indicator_of_notMem hx]
            symm; exact iSup_eq_bot.mpr (fun n => by
              rw [Set.indicator_of_notMem (fun h => hx (Set.mem_iUnion.mpr ⟨n, h⟩))]; rfl)
        simp_rw [← lintegral_indicator (MeasurableSet.iUnion hAm), ← lintegral_indicator (hAm _)]
        simp_rw [hind]
        refine lintegral_iSup (fun n => ?_) (fun m n hmn x => ?_)
        · exact (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).indicator (hAm n)
        · exact Set.indicator_le_indicator_of_subset (hA_mono hmn) (fun _ => bot_le) x
      rw [hmom_eq]
      exact tendsto_atTop_iSup (fun m n hmn => lintegral_mono_set (hA_mono hmn))
    have ht_prod : Filter.Tendsto
        (fun n => ENNReal.ofReal (κ:ℝ) * (μ (A n) * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ))
        Filter.atTop (nhds (ENNReal.ofReal (κ:ℝ) * (μ S * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ))) := by
      have hm_fin : ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ ≠ ∞ := by
        rw [← hmom_S]; exact trial.moment_finite
      exact (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.mul ht1 (Or.inr hm_fin) ht2 (Or.inr (measure_ne_top μ S)))
        (Or.inr ENNReal.ofReal_ne_top))
    exact le_of_tendsto ht_prod (Filter.Eventually.of_forall hA_bound)
  -- Combine disjoint pieces S×S, {0}×S, S×{0} inside univ
  have hdisj12 : Disjoint (S ×ˢ S) ({(0:Position)} ×ˢ S) := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx, _⟩ ⟨hx0, _⟩; exact hx hx0
  have hdisj13 : Disjoint ((S ×ˢ S) ∪ ({(0:Position)} ×ˢ S)) (S ×ˢ {(0:Position)}) := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ (⟨_, hy⟩ | ⟨_, hy⟩) ⟨_, hy0⟩ <;> exact hy hy0
  have htotal : ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
      ∫⁻ p in ({(0:Position)} ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
      ∫⁻ p in (S ×ˢ {(0:Position)}), coulombWeight (s:ℝ) p ∂(μ.prod μ) ≤
      ∫⁻ p, coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
    rw [← lintegral_union (h0m.prod hSm) hdisj12, ← lintegral_union (hSm.prod h0m) hdisj13]
    exact setLIntegral_le_lintegral _ _
  have hhalf_add : ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2) = (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hκ_le_one : ENNReal.ofReal (κ:ℝ) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal hκ1R
  have hprob_sum : μ S + μ {0} = 1 := by
    have := measure_add_measure_compl h0m (μ := μ)
    rw [measure_univ] at this
    simpa [S, add_comm] using this
  calc ENNReal.ofReal (κ:ℝ) * ∫⁻ x, radialMomentWeight (s:ℝ) x ∂μ
      = ENNReal.ofReal (κ:ℝ) * ((μ S + μ {0}) * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by
        rw [hmom_S, hprob_sum, one_mul]
    _ = ENNReal.ofReal (κ:ℝ) * (μ S * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) +
        ENNReal.ofReal (κ:ℝ) * (μ {0} * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by
        rw [add_mul, mul_add]
    _ ≤ ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
        1 * (μ {0} * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) :=
        add_le_add hS_bound (by gcongr)
    _ = ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
        ∫⁻ p in ({(0:Position)} ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
        ∫⁻ p in (S ×ˢ {(0:Position)}), coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
        rw [hcross1, hcross2, one_mul, add_assoc]
        congr 1
        calc μ {0} * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ
            = μ {0} * ((ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2)) *
                ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by rw [hhalf_add, one_mul]
          _ = _ := by rw [add_mul, mul_add]
    _ ≤ ∫⁻ p, coulombWeight (s:ℝ) p ∂(μ.prod μ) := htotal

end W4Ionization.Universal
