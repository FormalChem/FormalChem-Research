module

public import FormalChemResearch.UniversalIonization.Shell.RadialCertificate
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Real MeasureTheory Filter
noncomputable section
namespace AtomicIonization.Unconditional.Screening.Adaptive

def radius (Z r : ℝ) := min (r / 2) (√(r / Z))
def mismatchRate : ℝ := 16 / (9 * π)
def rate : ℝ := 1/2 + mismatchRate
def kappa : ℝ := 2 * √2 * rate
def sommerfeld : ℝ := 81 / 8 * π^2
def field : ℝ := 2 * √(16/3) + √15
def K₀ (C : ℝ) := C + 4 + kappa
def constant (a C : ℝ) :=
  1 + 8 * sommerfeld / a^3 + field * √(a * K₀ C) + √(25 / (2*a))

theorem radius_pos {Z r : ℝ} (hz : 0 < Z) (hr : 0 < r) : 0 < radius Z r :=
  lt_min (by positivity) (by positivity)

theorem self_exact {Z r : ℝ} (hz : 0 < Z) (hr : 0 < r) :
    1 / radius Z r = max (2/r) (√(Z/r)) := by
  have h : 1 / √(r/Z) = √(Z/r) := by
    rw [one_div, ← sqrt_inv, inv_div]
  rw [← h, show 2/r = 1/(r/2) by ring, radius]
  rcases le_total (r/2) (√(r/Z)) with hl|hl
  · rw [min_eq_left hl, max_eq_left (one_div_le_one_div_of_le (by positivity) hl)]
  · rw [min_eq_right hl, max_eq_right (one_div_le_one_div_of_le (by positivity) hl)]

theorem self_bound {Z r : ℝ} (hz : 0 < Z) (hr : 0 < r) :
    1 / (2 * radius Z r) ≤ 1/r + √(Z/r)/2 := by
  have h := (self_exact hz hr).trans_le (max_le_add_of_nonneg (by positivity) (by positivity))
  rw [show 1/(2*radius Z r) = (1/radius Z r)/2 by ring]
  rw [show (2:ℝ)/r = 2*(1/r) by ring] at h
  linarith only [h]

-- Newton's kernel after multiplication by the spherical area element.
theorem shell_integral {d : ℝ} (hd : 0 < d) :
    (∫ s in (0:ℝ)..d, 4 * π * (s - s^2/d)) = 2 * π / 3 * d^2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun x => x^2/d)
      (continuous_id.intervalIntegrable 0 d) (((continuous_id.pow 2).div_const d).intervalIntegrable 0 d),
    intervalIntegral.integral_div, integral_id, integral_pow]
  norm_num
  field_simp
  ring

def mismatchCap (Z r : ℝ) :=
  2 * π / 3 * (radius Z r)^2 * Coherent.tfDensity * (2 * (Z/r)) * √(2 * (Z/r))

theorem mismatch_bound {Z r : ℝ} (hz : 0 < Z) (hr : 0 < r) :
    mismatchCap Z r ≤ mismatchRate * √(Z/r) := by
  have hsq : (radius Z r)^2 ≤ r/Z := by
    simpa only [sq_sqrt (div_pos hr hz).le] using
      pow_le_pow_left₀ (radius_pos hz hr).le (min_le_right (r/2) (√(r/Z))) 2
  unfold mismatchCap mismatchRate Coherent.tfDensity
  calc
    _ ≤ 2 * π / 3 * (r/Z) * (2 * √2 / (3 * π^2)) * (2 * (Z/r)) * √(2 * (Z/r)) := by
      gcongr
    _ = _ := by
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
      rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring

variable {N : ℕ}
def attraction (r : Fin N → ℝ) : ℝ := ∑ i, 1/r i
def shellCost (Z : ℝ) (r m : Fin N → ℝ) := ∑ i, (1/(2*radius Z (r i)) + m i)

theorem configuration_bound {Z : ℝ} (hz : 0 < Z) {r m : Fin N → ℝ}
    (hr : ∀ i, 0 < r i) (hm : ∀ i, m i ≤ mismatchCap Z (r i)) :
    shellCost Z r m ≤ attraction r + rate * √(Z * N * attraction r) := by
  have h (i : Fin N) : 1/(2*radius Z (r i)) + m i ≤ 1/r i + rate * √(Z/r i) := by
    unfold rate
    linarith only [self_bound hz (hr i), (hm i).trans (mismatch_bound hz (hr i))]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1 : ℝ))
    (fun i => √(Z/r i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_sqrt (div_pos hz (hr _)).le] at hc
  have hs : (∑ i, √(Z/r i)) ≤ √(Z * N * attraction r) := by
    apply le_sqrt_of_sq_le
    refine hc.trans_eq ?_
    unfold attraction
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hn : 0 ≤ rate := by unfold rate mismatchRate; positivity
  have ha := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib (f := fun i => 1/r i), ← Finset.mul_sum] at ha
  exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hn))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem cauchy {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h₀ : 0 ≤ᵐ[μ] f) (h₁ : 0 ≤ᵐ[μ] g) :
    (∫ x, f x * g x ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two h₀ h₁
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hs

theorem mean_le_rms {f : Ω → ℝ} (hf : MemLp f 2 μ) (h₀ : 0 ≤ᵐ[μ] f) :
    (∫ x, f x ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) := by
  have hi := cauchy hf (memLp_const (1:ℝ)) h₀ (ae_of_all _ fun _ => zero_le_one)
  simpa using hi

omit [IsProbabilityMeasure μ] in
theorem root_moment {f : Ω → ℝ} (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f) :
    MemLp (fun x => √(f x)) 2 μ ∧
    (∫ x, (√(f x))^2 ∂μ) = ∫ x, f x ∂μ := by
  have he : (fun x => (√(f x))^2) =ᵐ[μ] f := h₀.mono fun _ hx => sq_sqrt hx
  exact ⟨(memLp_two_iff_integrable_sq
    (continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
    (hf.congr he.symm), integral_congr_ae he⟩

-- D is D(m_X-n_TF). The offset is the unsmeared pair contribution
-- minus sum U_n(x_i) plus D(n_TF); its mean uses Pauli and monotonicity.
structure ConfigurationInput (μ : Measure Ω) (Z : ℝ) (N : ℕ) (B : ℝ) where
  r : Ω → Fin N → ℝ
  mismatch : Ω → Fin N → ℝ
  offset : Ω → ℝ
  D : Ω → ℝ
  positive : ∀ᵐ x ∂μ, ∀ i, 0 < r x i
  density : ∀ᵐ x ∂μ, ∀ i, mismatch x i ≤ mismatchCap Z (r x i)
  newton : ∀ᵐ x ∂μ, D x ≤ offset x + shellCost Z (r x) (mismatch x)
  coulomb : 0 ≤ᵐ[μ] D
  intD : Integrable D μ
  intOffset : Integrable offset μ
  intA : Integrable (fun x => attraction (r x)) μ
  nuclear : (∫ x, attraction (r x) ∂μ) ≤ 4 * Z^((4:ℝ)/3)
  pauli : (∫ x, offset x ∂μ) ≤ B

theorem discrepancy_estimate {Z B : ℝ} (hz : 0 < Z)
    (h : ConfigurationInput μ Z N B) :
    (∫ x, h.D x ∂μ) ≤ B + 4 * Z^((4:ℝ)/3) + rate * √(Z * N * (4 * Z^((4:ℝ)/3))) := by
  have hn : 0 ≤ rate := by unfold rate mismatchRate; positivity
  let F := fun x => Z * N * attraction (h.r x)
  have hf : Integrable F μ := h.intA.const_mul _
  have h₀ : 0 ≤ᵐ[μ] F := by
    filter_upwards [h.positive] with x hx
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => one_div_nonneg.mpr (hx i).le)
  obtain ⟨hroot, he⟩ := root_moment hf h₀
  have hmean := mean_le_rms hroot (ae_of_all _ fun _ => sqrt_nonneg _)
  rw [he, show (∫ x, F x ∂μ) = Z * N * (∫ x, attraction (h.r x) ∂μ) from
    integral_const_mul _ _] at hmean
  have hcost := (hroot.integrable (by norm_num)).const_mul rate
  have hi := integral_mono_ae h.intD ((h.intOffset.fun_add h.intA).fun_add hcost) (by
    filter_upwards [h.positive, h.density, h.newton] with x hr hm hd
    exact hd.trans ((add_le_add le_rfl (configuration_bound hz hr hm)).trans_eq
      (add_assoc _ _ _).symm))
  rw [integral_add (h.intOffset.fun_add h.intA) hcost, integral_add h.intOffset h.intA,
    integral_const_mul] at hi
  exact hi.trans (add_le_add (add_le_add h.pauli h.nuclear)
    (mul_le_mul_of_nonneg_left (hmean.trans (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left h.nuclear (by positivity)))) hn))

-- T = sum theta_i^2. P is the sum of r_i theta_i^2 / |x_i-x_j|
-- over ordered pairs. Inputs precede the expectation and quadratic solve.
structure ExteriorInput (μ : Measure Ω) (Z : ℝ) (N : ℕ) (D : Ω → ℝ) (R : ℝ) where
  T : Ω → ℝ
  P : Ω → ℝ
  positive : 0 ≤ᵐ[μ] T
  moment : MemLp T 2 μ
  pairs : Integrable P μ
  removal : (∫ x, P x ∂μ) ≤ Z * (∫ x, T x ∂μ) + 25 * N / (8 * R)
  screening : ∀ᵐ x ∂μ, T x * (Z - 4*sommerfeld/R^3 - √(16/3)*√R*√(D x)) +
    ((T x)^2 - T x)/2 ≤ P x
  mass : ∀ᵐ x ∂μ, (N:ℝ) ≤ Z + T x + √15*√R*√(D x)

theorem quadratic {s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s^2 ≤ a*s + b) : s ≤ a + √b := by
  by_contra! h
  have h₁ : √b < s-a := by linarith
  have h₂ : √b < s := by linarith
  have hm := (mul_le_mul_of_nonneg_right h₁.le (sqrt_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left h₂ ((sqrt_nonneg _).trans_lt h₁))
  nlinarith only [hm, sq_sqrt hb, hs]

theorem exterior {Z R : ℝ} {D : Ω → ℝ} (hr : 0 < R)
    (hd : Integrable D μ) (h₀ : 0 ≤ᵐ[μ] D) (hn : (N:ℝ) ≤ 2*Z)
    (h : ExteriorInput μ Z N D R) :
    (N:ℝ) ≤ Z + (1 + 8*sommerfeld/R^3 + field*√(R*(∫ x, D x ∂μ)) +
      √(25*Z/(2*R))) := by
  let S := √(∫ x, h.T x ^ 2 ∂μ)
  let K := ∫ x, D x ∂μ
  let c := 1 + 8*sommerfeld/R^3
  have hc : 0 ≤ c := by unfold c sommerfeld; positivity
  obtain ⟨hroot, he⟩ := root_moment hd h₀
  have ht := h.moment.integrable (by norm_num)
  have hv := hroot.integrable (by norm_num)
  have hm : (∫ x, h.T x ∂μ) ≤ S := mean_le_rms h.moment h.positive
  have hm' : (∫ x, √(D x) ∂μ) ≤ √K := by
    have hi := mean_le_rms hroot (ae_of_all _ fun _ => sqrt_nonneg _)
    rwa [he] at hi
  have hprod : Integrable (fun x => h.T x * √(D x)) μ := h.moment.integrable_mul hroot
  have hcs : (∫ x, h.T x * √(D x) ∂μ) ≤ S * √K := by
    have hi := cauchy h.moment hroot h.positive (ae_of_all _ fun _ => sqrt_nonneg _)
    rwa [he] at hi
  have hmass : (N:ℝ) ≤ Z + S + √15*√R*√K := by
    have hi := integral_mono_ae (integrable_const (N:ℝ))
      (((integrable_const Z).fun_add ht).fun_add (hv.const_mul (√15*√R))) h.mass
    rw [integral_add ((integrable_const Z).fun_add ht) (hv.const_mul _),
        integral_add (integrable_const Z) ht, integral_const_mul] at hi
    simp only [integral_const, probReal_univ, one_smul] at hi
    exact hi.trans (add_le_add (add_le_add le_rfl hm)
      (mul_le_mul_of_nonneg_left hm' (by positivity)))
  have hineq : S^2 ≤ (c + 2 * √(16/3) * √R * √K) * S + 25 * N / (4*R) := by
    have hlin := ht.const_mul (2*Z - c)
    have hi := integral_mono_ae ((h.moment.integrable_sq.fun_add hlin).sub'
        (hprod.const_mul (2*√(16/3)*√R))) (h.pairs.const_mul 2) (by
      filter_upwards [h.screening] with x hx
      dsimp [c]
      linear_combination 2 * hx)
    rw [integral_sub (h.moment.integrable_sq.fun_add hlin) (hprod.const_mul _),
      integral_add h.moment.integrable_sq hlin, integral_const_mul, integral_const_mul,
      integral_const_mul] at hi
    have hsq : S^2 = ∫ x, h.T x ^ 2 ∂μ := sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hims : 25 * (N:ℝ) / (4*R) = 2*(25*N/(8*R)) := by ring
    rw [hims]
    linarith only [hsq, hi, h.removal, mul_le_mul_of_nonneg_left hm hc,
      mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2*√(16/3)*√R by positivity)]
  have hs := quadratic (by positivity) (by positivity) hineq
  have hl : 25*(N:ℝ)/(4*R) ≤ 25*Z/(2*R) := by
    field_simp
    linarith only [hn]
  have hu := sqrt_le_sqrt hl
  rw [sqrt_mul hr.le]
  change (N:ℝ) ≤ Z + (c + field*(√R*√K) + _)
  unfold field
  linarith only [hmass,hs,hu]

end AtomicIonization.Unconditional.Screening.Adaptive
