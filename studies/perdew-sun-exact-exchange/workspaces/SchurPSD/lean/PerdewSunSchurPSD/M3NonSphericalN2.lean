import PerdewSunSchurPSD.SchurPSDDuality

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ComplexConjugate
noncomputable section

namespace PerdewSunSchurPSD

/-- The Coulomb pairing, including the factor one half used in the exchange energy. -/
def coulombPair (f g : Space → ℝ) : ℝ :=
  ∫ z : PairSpace, coulombHalf z.1 z.2 * (f z.1 * g z.2)

def HasCoulombEnergy (ρ : Space → ℝ) : Prop :=
  Integrable (fun z : PairSpace => coulombHalf z.1 z.2 * (ρ z.1 * ρ z.2))

private theorem coulombHalf_nonneg (x y : Space) : 0 ≤ coulombHalf x y := by
  unfold coulombHalf
  positivity

theorem exchangeMagnitude_eq_coulomb_integral {N : ℕ} (γ : FiniteRankRDM N)
    (hD : HasCoulombEnergy (density γ)) :
    exchangeMagnitude γ = ∫ z : PairSpace, coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2 := by
  refine (integral_prod (fun z : PairSpace => coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2)
    (hD.mono' ?_ (.of_forall fun z => ?_))).symm
  · exact (((measurable_const.div
      (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
        AEStronglyMeasurable (fun z : PairSpace => coulombHalf z.1 z.2) volume)).mul
          (exchangeHole_integrable γ).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coulombHalf_nonneg _ _)
      (exchangeHole_nonneg γ _ _))]
    exact mul_le_mul_of_nonneg_left (exchangeHole_le_density_mul γ _ _) (coulombHalf_nonneg _ _)

def orbitalDensity {N : ℕ} (γ : FiniteRankRDM N) (i : Fin N) (x : Space) : ℝ :=
  ‖γ.φ i x‖ ^ 2

private theorem orbitalDensity_overlap {N : ℕ} (γ : FiniteRankRDM N) (i : Fin N) (x : Space) :
    (conj (γ.φ i x) * γ.φ i x).re = orbitalDensity γ i x := by
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, orbitalDensity]

theorem orbitalDensity_integrable {N : ℕ} (γ : FiniteRankRDM N) (i : Fin N) :
    Integrable (orbitalDensity γ i) :=
  (γ.overlap_integrable i i).re.congr (.of_forall (orbitalDensity_overlap γ i))

theorem integral_orbitalDensity {N : ℕ} (γ : FiniteRankRDM N) (i : Fin N) :
    ∫ x, orbitalDensity γ i x = 1 := by
  simp_rw [← orbitalDensity_overlap]
  calc
    _ = (∫ x, conj (γ.φ i x) * γ.φ i x).re := integral_re (γ.overlap_integrable i i)
    _ = 1 := by rw [γ.orthonormal]; simp

def rank2Overlap (γ : FiniteRankRDM 2) (x : Space) : ℂ :=
  γ.φ 0 x * conj (γ.φ 1 x)

private theorem rank2Overlap_integrable (γ : FiniteRankRDM 2) :
    Integrable (rank2Overlap γ) := by
  exact (γ.overlap_integrable 1 0).congr (.of_forall fun x => mul_comm _ _)

private theorem integral_rank2Overlap (γ : FiniteRankRDM 2) :
    ∫ x, rank2Overlap γ x = 0 := by
  simpa [rank2Overlap, mul_comm] using γ.orthonormal 1 0

/-- The Pauli coordinates before division by the density. -/
def rank2BlochNumerator (γ : FiniteRankRDM 2) (x : Space) : Fin 3 → ℝ :=
  ![2 * (rank2Overlap γ x).re, 2 * (rank2Overlap γ x).im,
    orbitalDensity γ 0 x - orbitalDensity γ 1 x]

/-- The Pauli coordinates with the value zero on the zero-density set. -/
def rank2Bloch (γ : FiniteRankRDM 2) (x : Space) (i : Fin 3) : ℝ :=
  rank2BlochNumerator γ x i / density γ x

private theorem rank2_density (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1) (x : Space) :
    density γ x = orbitalDensity γ 0 x + orbitalDensity γ 1 x := by
  simp [density, hγ, Fin.sum_univ_two, orbitalDensity]

private theorem rank2_numerator_sq (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (x : Space) : ∑ i, rank2BlochNumerator γ x i ^ 2 = density γ x ^ 2 := by
  have hw : (rank2Overlap γ x).re ^ 2 + (rank2Overlap γ x).im ^ 2 =
      orbitalDensity γ 0 x * orbitalDensity γ 1 x := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    simp [rank2Overlap, orbitalDensity, mul_pow]
  simp [Fin.sum_univ_three, rank2BlochNumerator, rank2_density γ hγ x]
  linear_combination 4 * hw

theorem rank2_bloch_unit (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (x : Space) (hx : 0 < density γ x) :
    ∑ i, rank2Bloch γ x i ^ 2 = 1 := by
  simp_rw [rank2Bloch, div_pow, ← Finset.sum_div, rank2_numerator_sq γ hγ x]
  exact div_self (pow_ne_zero _ hx.ne')

private theorem rank2_weighted_bloch (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (x : Space) (i : Fin 3) : density γ x * rank2Bloch γ x i = rank2BlochNumerator γ x i := by
  by_cases hx : density γ x = 0
  · have hs := rank2_numerator_sq γ hγ x
    rw [hx, zero_pow (by decide : 2 ≠ 0)] at hs
    have hi := Finset.single_le_sum (f := fun j => rank2BlochNumerator γ x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simp [hx, show rank2BlochNumerator γ x i = 0 by nlinarith [hi]]
  · unfold rank2Bloch
    field_simp

private theorem rank2_numerator_integrable (γ : FiniteRankRDM 2) (i : Fin 3) :
    Integrable (fun x => rank2BlochNumerator γ x i) := by
  fin_cases i
  · exact (rank2Overlap_integrable γ).re.const_mul _
  · exact (rank2Overlap_integrable γ).im.const_mul _
  · exact (orbitalDensity_integrable γ 0).sub (orbitalDensity_integrable γ 1)

theorem rank2_bloch_zero_mean (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1) (i : Fin 3) :
    ∫ x, density γ x * rank2Bloch γ x i = 0 := by
  simp_rw [rank2_weighted_bloch γ hγ]
  fin_cases i
  · change (∫ x, 2 * (rank2Overlap γ x).re) = 0
    have hr : (∫ x, (rank2Overlap γ x).re) = (∫ x, rank2Overlap γ x).re :=
      integral_re (rank2Overlap_integrable γ)
    rw [integral_const_mul, hr, integral_rank2Overlap]
    simp
  · change (∫ x, 2 * (rank2Overlap γ x).im) = 0
    have hi : (∫ x, (rank2Overlap γ x).im) = (∫ x, rank2Overlap γ x).im :=
      integral_im (rank2Overlap_integrable γ)
    rw [integral_const_mul, hi, integral_rank2Overlap]
    simp
  · change (∫ x, orbitalDensity γ 0 x - orbitalDensity γ 1 x) = 0
    rw [integral_sub (orbitalDensity_integrable γ 0) (orbitalDensity_integrable γ 1)]
    simp [integral_orbitalDensity]

theorem rank2_orbital_kernel_identity (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (x y : Space) : exchangeHole γ x y =
      orbitalDensity γ 0 x * orbitalDensity γ 0 y +
      orbitalDensity γ 1 x * orbitalDensity γ 1 y +
      2 * ((rank2Overlap γ x).re * (rank2Overlap γ y).re) +
      2 * ((rank2Overlap γ x).im * (rank2Overlap γ y).im) := by
  simp only [exchangeHole, gamma, hγ, Fin.sum_univ_two, Complex.ofReal_one, one_mul,
    rank2Overlap, orbitalDensity, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem rank2_bloch_kernel_identity (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (x y : Space) : exchangeHole γ x y =
      (1/2) * density γ x * density γ y *
        (1 + ∑ i, rank2Bloch γ x i * rank2Bloch γ y i) := by
  rw [rank2_orbital_kernel_identity γ hγ, mul_one_add, Finset.mul_sum]
  conv_rhs =>
    enter [2, 2, i]
    rw [show ∀ a b c d : ℝ, 1 / 2 * a * b * (c * d) = 1 / 2 * ((a * c) * (b * d)) by
      intros; ring, rank2_weighted_bloch γ hγ, rank2_weighted_bloch γ hγ]
  simp [Fin.sum_univ_three, rank2BlochNumerator, rank2_density γ hγ]
  ring

private theorem coulomb_integrable_of_bound {ρ f g : Space → ℝ}
    (hD : HasCoulombEnergy ρ) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (hfρ : ∀ x, |f x| ≤ ρ x) (hgρ : ∀ x, |g x| ≤ ρ x) :
    Integrable (fun z : PairSpace => coulombHalf z.1 z.2 * (f z.1 * g z.2)) := by
  refine hD.mono' (((measurable_const.div (measurable_const.mul
    (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
      AEStronglyMeasurable (fun z : PairSpace => coulombHalf z.1 z.2) volume).mul
        (hf.comp_fst.mul hg.comp_snd)) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (coulombHalf_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hfρ _) (hgρ _) (abs_nonneg _) ((abs_nonneg _).trans (hfρ _))) (coulombHalf_nonneg _ _)

private theorem rank2_orbital_le_density (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (i : Fin 2) (x : Space) : |orbitalDensity γ i x| ≤ density γ x := by
  rw [abs_of_nonneg (sq_nonneg _), rank2_density γ hγ]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

private theorem rank2_numerator_le_density (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (i : Fin 3) (x : Space) : |rank2BlochNumerator γ x i| ≤ density γ x := by
  have hi := Finset.single_le_sum (f := fun j => rank2BlochNumerator γ x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [rank2_numerator_sq γ hγ x] at hi
  exact (sq_le_sq₀ (abs_nonneg _) (density_nonneg γ x)).mp (by simpa only [sq_abs] using hi)

private theorem rank2_re_le_density (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (x : Space) : |(rank2Overlap γ x).re| ≤ density γ x := by
  have h := rank2_numerator_le_density γ hγ 0 x
  change |2 * (rank2Overlap γ x).re| ≤ _ at h
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith [abs_nonneg (rank2Overlap γ x).re]

private theorem rank2_im_le_density (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (x : Space) : |(rank2Overlap γ x).im| ≤ density γ x := by
  have h := rank2_numerator_le_density γ hγ 1 x
  change |2 * (rank2Overlap γ x).im| ≤ _ at h
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith [abs_nonneg (rank2Overlap γ x).im]

set_option maxHeartbeats 600000 in
theorem rank2_orbital_exchange_identity (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (hD : HasCoulombEnergy (density γ)) : exchangeMagnitude γ =
      coulombPair (orbitalDensity γ 0) (orbitalDensity γ 0) +
      coulombPair (orbitalDensity γ 1) (orbitalDensity γ 1) +
      2 * coulombPair (fun x => (rank2Overlap γ x).re) (fun x => (rank2Overlap γ x).re) +
      2 * coulombPair (fun x => (rank2Overlap γ x).im) (fun x => (rank2Overlap γ x).im) := by
  have ho (i : Fin 2) := coulomb_integrable_of_bound hD
    (orbitalDensity_integrable γ i).aestronglyMeasurable
    (orbitalDensity_integrable γ i).aestronglyMeasurable
    (rank2_orbital_le_density γ hγ i) (rank2_orbital_le_density γ hγ i)
  have hr : Integrable (fun z : PairSpace => coulombHalf z.1 z.2 *
      ((rank2Overlap γ z.1).re * (rank2Overlap γ z.2).re)) := coulomb_integrable_of_bound hD
    (rank2Overlap_integrable γ).re.aestronglyMeasurable
    (rank2Overlap_integrable γ).re.aestronglyMeasurable
    (rank2_re_le_density γ hγ) (rank2_re_le_density γ hγ)
  have hi : Integrable (fun z : PairSpace => coulombHalf z.1 z.2 *
      ((rank2Overlap γ z.1).im * (rank2Overlap γ z.2).im)) := coulomb_integrable_of_bound hD
    (rank2Overlap_integrable γ).im.aestronglyMeasurable
    (rank2Overlap_integrable γ).im.aestronglyMeasurable
    (rank2_im_le_density γ hγ) (rank2_im_le_density γ hγ)
  rw [exchangeMagnitude_eq_coulomb_integral γ hD]
  simp_rw [rank2_orbital_kernel_identity γ hγ, mul_add]
  simp_rw [show ∀ a b : ℝ, a * (2 * b) = 2 * (a * b) by intros; ring]
  have ha := integral_add (((ho 0).add (ho 1)).add (hr.const_mul 2)) (hi.const_mul 2)
  have hb := integral_add ((ho 0).add (ho 1)) (hr.const_mul 2)
  simp only [Pi.add_apply] at ha hb
  rw [ha, hb, integral_add (ho 0) (ho 1)]
  simp only [integral_const_mul, coulombPair]

theorem rank2_bloch_exchange_identity (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (hD : HasCoulombEnergy (density γ)) : exchangeMagnitude γ =
      (1/2) * coulombPair (density γ) (density γ) +
      (1/2) * ∑ i : Fin 3, coulombPair (fun x => density γ x * rank2Bloch γ x i)
        (fun x => density γ x * rank2Bloch γ x i) := by
  have hn (i : Fin 3) := coulomb_integrable_of_bound hD
    (rank2_numerator_integrable γ i).aestronglyMeasurable
    (rank2_numerator_integrable γ i).aestronglyMeasurable
    (rank2_numerator_le_density γ hγ i) (rank2_numerator_le_density γ hγ i)
  have he (x y : Space) : coulombHalf x y * exchangeHole γ x y = (1/2) *
      (coulombHalf x y * (density γ x * density γ y)) + (1/2) *
        ∑ i, coulombHalf x y * (rank2BlochNumerator γ x i * rank2BlochNumerator γ y i) := by
    rw [rank2_bloch_kernel_identity γ hγ, mul_one_add]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [← rank2_weighted_bloch γ hγ x i, ← rank2_weighted_bloch γ hγ y i]
      ring
  rw [exchangeMagnitude_eq_coulomb_integral γ hD]
  simp_rw [he, rank2_weighted_bloch γ hγ]
  rw [integral_add (hD.const_mul (1/2)) ((integrable_finsetSum _ fun i _ => hn i).const_mul (1/2)),
    integral_const_mul, integral_const_mul, integral_finsetSum _ (fun i _ => hn i)]
  rfl


/-- Marginal rank-one projector in orbital coordinates, extended by zero. -/
def cpProjector {N : ℕ} (γ : FiniteRankRDM N) (x : Space) (i j : Fin N) : ℂ :=
  γ.φ i x * conj (γ.φ j x) / (density γ x : ℂ)

/-- The squared Hilbert–Schmidt distance, expressed in the orbital basis. -/
def cpDistanceSq {N : ℕ} (γ : FiniteRankRDM N) (x y : Space) : ℝ :=
  ∑ i, ∑ j, ‖cpProjector γ x i j - cpProjector γ y i j‖ ^ 2

private theorem cp_unnormalized_pair {N : ℕ} (γ : FiniteRankRDM N)
    (hγ : γ.occ = fun _ => 1) (x y : Space) :
    ∑ i, ∑ j, (γ.φ i x * conj (γ.φ j x) *
      conj (γ.φ i y * conj (γ.φ j y))).re = exchangeHole γ x y := by
  rw [exchangeHole, ← show (gamma γ x y * conj (gamma γ x y)).re = ‖gamma γ x y‖ ^ 2 by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re], gamma]
  simp only [hγ, Complex.ofReal_one, one_mul, map_sum, map_mul, Complex.conj_conj,
    Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

private theorem cp_projector_pair {N : ℕ} (γ : FiniteRankRDM N)
    (hγ : γ.occ = fun _ => 1) (x y : Space) :
    ∑ i, ∑ j, (cpProjector γ x i j * conj (cpProjector γ y i j)).re =
      exchangeHole γ x y / (density γ x * density γ y) := by
  rw [← cp_unnormalized_pair γ hγ]
  simp only [Finset.sum_div, cpProjector, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    ← Complex.ofReal_mul, Complex.div_ofReal_re]

theorem general_N_cp_kernel_identity {N : ℕ} (γ : FiniteRankRDM N)
    (hγ : γ.occ = fun _ => 1) (x y : Space) :
    exchangeHole γ x y = density γ x * density γ y -
      (1/2) * density γ x * density γ y * cpDistanceSq γ x y := by
  by_cases hxy : density γ x * density γ y = 0
  · have h := exchangeHole_le_density_mul γ x y
    have hh := exchangeHole_nonneg γ x y
    rw [hxy] at h
    rw [show (1/2:ℝ) * density γ x * density γ y = (1/2) * (density γ x * density γ y) by ring]
    simp [hxy, le_antisymm h hh]
  · have hx : density γ x ≠ 0 := fun h => hxy (by simp [h])
    have hy : density γ y ≠ 0 := fun h => hxy (by simp [h])
    have hself (z : Space) (hz : density γ z ≠ 0) :
        ∑ i, ∑ j, ‖cpProjector γ z i j‖ ^ 2 = 1 := by
      have hc (a : ℂ) : (a * conj a).re = ‖a‖ ^ 2 := by rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [← hc]
      rw [cp_projector_pair γ hγ, exchangeHole, gamma_diag, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (density_nonneg γ z), pow_two, div_self (mul_ne_zero hz hz)]
    have he (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * conj b).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [cpDistanceSq, he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hself x hx, hself y hy, cp_projector_pair γ hγ]
    field_simp
    ring

theorem m3_birman_schwinger_spectral_bound (γ : FiniteRankRDM 2)
    (hγ : γ.occ = fun _ => 1) (hD : HasCoulombEnergy (density γ))
    (hI : Integrable (fun x => density γ x ^ (4/3 : ℝ))) (ν : ℝ)
    (hν : ∀ h : Space → ℝ, Integrable (fun x => h x ^ 2) →
      Integrable (fun x => density γ x ^ (1/3 : ℝ) * h x) →
      (∫ x, density γ x ^ (1/3 : ℝ) * h x) = 0 →
      coulombPair (fun x => density γ x ^ (1/3 : ℝ) * h x)
        (fun x => density γ x ^ (1/3 : ℝ) * h x) ≤ ν * ∫ x, h x ^ 2) :
    exchangeMagnitude γ ≤ (1/2) * coulombPair (density γ) (density γ) +
      (1/2) * ν * ∫ x, density γ x ^ (4/3 : ℝ) := by
  let h : Fin 3 → Space → ℝ := fun i x => density γ x ^ (2/3 : ℝ) * rank2Bloch γ x i
  have hw (i : Fin 3) (x : Space) :
      density γ x ^ (1/3 : ℝ) * h i x = density γ x * rank2Bloch γ x i := by
    dsimp only [h]
    rw [← mul_assoc, ← Real.rpow_add' (density_nonneg γ x) (by norm_num : (1/3:ℝ) + 2/3 ≠ 0),
      show (1/3:ℝ) + 2/3 = 1 by norm_num, Real.rpow_one]
  have hs (x : Space) : ∑ i, h i x ^ 2 = density γ x ^ (4/3 : ℝ) := by
    rcases eq_or_lt_of_le (density_nonneg γ x) with hx | hx
    · simp [h, ← hx, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
    · dsimp only [h]
      simp_rw [mul_pow, ← Finset.mul_sum, rank2_bloch_unit γ hγ x hx, mul_one]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (density_nonneg γ x)]
      norm_num
  have hsq (i : Fin 3) : Integrable (fun x => h i x ^ 2) := by
    have hnum := (rank2_numerator_integrable γ i).aestronglyMeasurable
    have hρ := (density_integrable γ).aestronglyMeasurable
    have hr : AEStronglyMeasurable (fun x => density γ x ^ (2/3 : ℝ)) volume :=
      (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hρ
    refine hI.mono' ((hr.mul (hnum.aemeasurable.div hρ.aemeasurable).aestronglyMeasurable).pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (h j x)) (Finset.mem_univ i)
  have hRayleigh (i : Fin 3) := hν (h i) (hsq i)
    (by simpa only [hw, rank2_weighted_bloch γ hγ] using rank2_numerator_integrable γ i)
    (by simpa only [hw] using rank2_bloch_zero_mean γ hγ i)
  simp_rw [hw] at hRayleigh
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hRayleigh i)
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hsq i)] at hsum
  simp_rw [hs] at hsum
  rw [rank2_bloch_exchange_identity γ hγ hD]
  linarith only [hsum]


/-- The unit-mass scalar inequality at a candidate Lane–Emden constant. -/
def LaneEmdenBound (C : ℝ) : Prop :=
  ∀ f : Space → ℝ, (∀ x, 0 ≤ f x) → Integrable f → (∫ x, f x) = 1 →
    HasCoulombEnergy f → Integrable (fun x => f x ^ (4/3 : ℝ)) →
    coulombPair f f ≤ C * ∫ x, f x ^ (4/3 : ℝ)

private theorem disjoint_moment {f g : Space → ℝ} (hfg : ∀ x, f x = 0 ∨ g x = 0)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hI : Integrable (fun x => (f x + g x) ^ (4/3 : ℝ)))
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    Integrable (fun x => f x ^ (4/3 : ℝ)) ∧ Integrable (fun x => g x ^ (4/3 : ℝ)) ∧
      (∫ x, (f x + g x) ^ (4/3 : ℝ)) =
        (∫ x, f x ^ (4/3 : ℝ)) + (∫ x, g x ^ (4/3 : ℝ)) := by
  have hz := Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)
  have hsum (x : Space) : (f x + g x) ^ (4/3 : ℝ) = f x ^ (4/3 : ℝ) + g x ^ (4/3 : ℝ) := by
    rcases hfg x with h | h <;> simp [h, hz]
  have hcont : Continuous (fun x : ℝ => x ^ (4/3 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hfI := hI.mono' (hcont.comp_aestronglyMeasurable hf) (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hfn x) _), hsum]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (hgn x) _))
  have hgI := hI.mono' (hcont.comp_aestronglyMeasurable hg) (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hgn x) _), hsum]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (hfn x) _))
  refine ⟨hfI, hgI, ?_⟩
  simp_rw [hsum]
  exact integral_add hfI hgI

theorem m3_disjoint_orbitals_sharp_bound (γ : FiniteRankRDM 2)
    (hγ : γ.occ = fun _ => 1) (hD : HasCoulombEnergy (density γ))
    (hI : Integrable (fun x => density γ x ^ (4/3 : ℝ)))
    (hdisjoint : ∀ x, γ.φ 0 x = 0 ∨ γ.φ 1 x = 0) (C : ℝ) (hC : LaneEmdenBound C) :
    exchangeMagnitude γ =
        coulombPair (orbitalDensity γ 0) (orbitalDensity γ 0) +
        coulombPair (orbitalDensity γ 1) (orbitalDensity γ 1) ∧
      exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4/3 : ℝ) := by
  have he (x : Space) : rank2Overlap γ x = 0 := by
    rcases hdisjoint x with h | h <;> simp [rank2Overlap, h]
  have hEq := rank2_orbital_exchange_identity γ hγ hD
  simp [he, coulombPair] at hEq
  change exchangeMagnitude γ = _ at hEq
  have hdis (x : Space) : orbitalDensity γ 0 x = 0 ∨ orbitalDensity γ 1 x = 0 := by
    rcases hdisjoint x with h | h
    · exact Or.inl (by simp [orbitalDensity, h])
    · exact Or.inr (by simp [orbitalDensity, h])
  have hM := disjoint_moment hdis (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (by simpa only [rank2_density γ hγ] using hI)
    (orbitalDensity_integrable γ 0).aestronglyMeasurable
    (orbitalDensity_integrable γ 1).aestronglyMeasurable
  have hb (i : Fin 2) (hm : Integrable (fun x => orbitalDensity γ i x ^ (4/3 : ℝ))) :=
    hC (orbitalDensity γ i) (fun _ => sq_nonneg _) (orbitalDensity_integrable γ i)
      (integral_orbitalDensity γ i)
      (coulomb_integrable_of_bound hD (orbitalDensity_integrable γ i).aestronglyMeasurable
        (orbitalDensity_integrable γ i).aestronglyMeasurable
        (rank2_orbital_le_density γ hγ i) (rank2_orbital_le_density γ hγ i)) hm
  refine ⟨hEq, ?_⟩
  simp_rw [rank2_density γ hγ]
  rw [hEq, hM.2.2, mul_add]
  exact add_le_add (hb 0 hM.1) (hb 1 hM.2.1)

set_option maxHeartbeats 800000 in
/-- A symmetric kernel cannot gain more across the gap than it loses within the two blocks. -/
theorem m3_separated_droplets_kernel_bound (ρ : Space → ℝ) (E₁ E₂ : Set Space)
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hρ : ∀ x, 0 ≤ ρ x) (h₁ : ∫ x in E₁, ρ x = 1) (h₂ : ∫ x in E₂, ρ x = 1)
    (hsupport : ∀ x, x ∉ E₁ → x ∉ E₂ → ρ x = 0)
    (hρi : Integrable ρ) (hD : HasCoulombEnergy ρ)
    {d₁ d₂ g : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hg : 0 < g)
    (hdiam₁ : ∀ x ∈ E₁, ∀ y ∈ E₁, ‖x - y‖ ≤ d₁)
    (hdiam₂ : ∀ x ∈ E₂, ∀ y ∈ E₂, ‖x - y‖ ≤ d₂)
    (hgap : ∀ x ∈ E₁, ∀ y ∈ E₂, g ≤ ‖x - y‖)
    (hsep : 2 / g ≤ 1 / d₁ + 1 / d₂)
    (P : Space → Space → ℝ) (hPm : AEStronglyMeasurable (fun z : PairSpace => P z.1 z.2) volume)
    (hP : ∀ x y, 0 ≤ P x y ∧ P x y ≤ ρ x * ρ y)
    (hPs : ∀ x y, P x y = P y x) (hrow : ∀ x, (∫ y, P x y) ≤ ρ x) :
    (∫ z : PairSpace, coulombHalf z.1 z.2 * P z.1 z.2) ≤
      coulombPair (E₁.indicator ρ) (E₁.indicator ρ) +
      coulombPair (E₂.indicator ρ) (E₂.indicator ρ) := by
  classical
  let f₁ := E₁.indicator ρ
  let f₂ := E₂.indicator ρ
  have hdis (x : Space) (hx₁ : x ∈ E₁) (hx₂ : x ∈ E₂) : False := by
    simpa [sub_self, not_le.mpr hg] using hgap x hx₁ x hx₂
  have hfi₁ := hρi.indicator hE₁
  have hfi₂ := hρi.indicator hE₂
  have hbound (E : Set Space) (x : Space) : |E.indicator ρ x| ≤ ρ x := by
    by_cases hx : x ∈ E <;> simp [hx, abs_of_nonneg (hρ x), hρ x]
  have hsum (x : Space) : f₁ x + f₂ x = ρ x := by
    by_cases hx₁ : x ∈ E₁
    · have hx₂ : x ∉ E₂ := fun hm => hdis x hx₁ hm
      simp [f₁, f₂, hx₁, hx₂]
    · by_cases hx₂ : x ∈ E₂
      · simp [f₁, f₂, hx₁, hx₂]
      · simpa [f₁, f₂, hx₁, hx₂] using (hsupport x hx₁ hx₂).symm
  let Q (z : PairSpace) := f₁ z.1 * f₁ z.2 + f₂ z.1 * f₂ z.2
  let T (z : PairSpace) := P z.1 z.2 - Q z
  let K (z : PairSpace) := coulombHalf z.1 z.2
  let a : ℝ := 1 / (2 * d₁)
  let b : ℝ := 1 / (2 * d₂)
  let lam : Space → ℝ := fun x => E₁.indicator (fun _ => a) x + E₂.indicator (fun _ => b) x
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hlamm : Measurable lam := (measurable_const.indicator hE₁).add (measurable_const.indicator hE₂)
  have hlam (x : Space) : 0 ≤ lam x := by
    dsimp [lam]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => ha) _) (Set.indicator_nonneg (fun _ _ => hb) _)
  have hlambound (x : Space) : |lam x| ≤ a + b := by
    rw [abs_of_nonneg (hlam x)]
    exact add_le_add (Set.indicator_le_self' (fun _ _ => ha) x) (Set.indicator_le_self' (fun _ _ => hb) x)
  have hlam₁ (x : Space) (hx : x ∈ E₁) : lam x = a := by
    have hy : x ∉ E₂ := fun hm => hdis x hx hm
    simp [lam, hx, hy]
  have hlam₂ (x : Space) (hx : x ∈ E₂) : lam x = b := by
    have hy : x ∉ E₁ := fun hm => hdis x hm hx
    simp [lam, hx, hy]
  have haQ : Integrable Q := (hfi₁.mul_prod hfi₁).add (hfi₂.mul_prod hfi₂)
  have haP : Integrable (fun z : PairSpace => P z.1 z.2) :=
    (hρi.mul_prod hρi).mono' hPm (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hP _ _).1]
      exact (hP _ _).2)
  have haT : Integrable T := haP.sub haQ
  have hK₁ := coulomb_integrable_of_bound hD hfi₁.aestronglyMeasurable hfi₁.aestronglyMeasurable
    (hbound E₁) (hbound E₁)
  have hK₂ := coulomb_integrable_of_bound hD hfi₂.aestronglyMeasurable hfi₂.aestronglyMeasurable
    (hbound E₂) (hbound E₂)
  have hKQ : Integrable (fun z => K z * Q z) := by
    exact (hK₁.add hK₂).congr (.of_forall fun z => (mul_add (K z) _ _).symm)
  have hKP : Integrable (fun z => K z * P z.1 z.2) := by
    refine hD.mono' (((measurable_const.div (measurable_const.mul
      (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
        AEStronglyMeasurable K volume).mul hPm) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coulombHalf_nonneg _ _) (hP _ _).1)]
    exact mul_le_mul_of_nonneg_left (hP _ _).2 (coulombHalf_nonneg _ _)
  have hKT : Integrable (fun z => K z * T z) := by
    exact (hKP.sub hKQ).congr (.of_forall fun z => (mul_sub (K z) _ _).symm)
  let A (z : PairSpace) := lam z.1 * T z
  have hA : Integrable A := haT.bdd_mul (hlamm.comp measurable_fst).aestronglyMeasurable
    (.of_forall fun z => hlambound z.1)
  have hrowT : ∀ᵐ x : Space, (∫ y, T (x, y)) ≤ 0 := by
    filter_upwards [haP.prod_right_ae] with x hp
    have hQrow : (∫ y, Q (x, y)) = ρ x := by
      change (∫ y, f₁ x * f₁ y + f₂ x * f₂ y) = ρ x
      rw [integral_add (hfi₁.const_mul _) (hfi₂.const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator hE₁, integral_indicator hE₂,
        h₁, h₂, mul_one, mul_one, hsum]
    have hQi : Integrable (fun y => Q (x,y)) := by
      exact ((hfi₁.const_mul (f₁ x)).add (hfi₂.const_mul (f₂ x))).congr (.of_forall fun _ => rfl)
    rw [show (∫ y, T (x, y)) = (∫ y, P x y) - (∫ y, Q (x,y)) from
      integral_sub hp hQi, hQrow]
    exact sub_nonpos.mpr (hrow x)
  have hcost : (∫ z, A z) ≤ 0 := calc
    _ = ∫ x, ∫ y, A (x,y) := integral_prod A hA
    _ = ∫ x, lam x * ∫ y, T (x,y) := by simp [A, integral_const_mul]
    _ ≤ 0 := integral_nonpos_of_ae (hrowT.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos (hlam x) hx)
  have hKle (x y : Space) (hxy : x ≠ y) :
      K (x,y) * T (x,y) ≤ (lam x + lam y) / 2 * T (x,y) := by
    have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hwithin (d : ℝ) (hd : 0 < d) (hle : ‖x - y‖ ≤ d) :
        1 / (2*d) ≤ K (x,y) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcross (hle : g ≤ ‖x - y‖) : K (x,y) ≤ (a + b) / 2 := by
      have hk : K (x,y) ≤ 1 / (2*g) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have e (d : ℝ) : 1 / (2*d) = (1/d)/2 := by ring
      rw [e] at hk
      dsimp [a, b]
      rw [e, e]
      simp only [div_eq_mul_inv, one_mul] at hsep hk ⊢
      linarith only [hk, hsep]
    by_cases hx₁ : x ∈ E₁
    · have hx₂ : x ∉ E₂ := fun hm => hdis x hx₁ hm
      by_cases hy₁ : y ∈ E₁
      · have hy₂ : y ∉ E₂ := fun hm => hdis y hy₁ hm
        rw [hlam₁ x hx₁, hlam₁ y hy₁, show (a+a)/2 = a by ring]
        have ht : T (x,y) ≤ 0 := by
          simpa [T, Q, f₁, f₂, hx₁, hy₁, hx₂, hy₂] using sub_nonpos.mpr (hP x y).2
        exact mul_le_mul_of_nonpos_right (hwithin d₁ hd₁ (hdiam₁ x hx₁ y hy₁)) ht
      · by_cases hy₂ : y ∈ E₂
        · rw [hlam₁ x hx₁, hlam₂ y hy₂]
          have ht : 0 ≤ T (x,y) := by
            simpa [T, Q, f₁, f₂, hx₁, hy₁, hx₂] using (hP x y).1
          exact mul_le_mul_of_nonneg_right (hcross (hgap x hx₁ y hy₂)) ht
        · have he : T (x,y) = 0 := by
            have hp : P x y = 0 := le_antisymm (by simpa [hsupport y hy₁ hy₂] using (hP x y).2) (hP x y).1
            simp [T, Q, f₁, f₂, hy₁, hy₂, hp]
          simp [he]
    · by_cases hx₂ : x ∈ E₂
      · by_cases hy₂ : y ∈ E₂
        · have hy₁ : y ∉ E₁ := fun h => hdis y h hy₂
          rw [hlam₂ x hx₂, hlam₂ y hy₂, show (b+b)/2 = b by ring]
          have ht : T (x,y) ≤ 0 := by
            simpa [T, Q, f₁, f₂, hx₁, hx₂, hy₁, hy₂] using sub_nonpos.mpr (hP x y).2
          exact mul_le_mul_of_nonpos_right (hwithin d₂ hd₂ (hdiam₂ x hx₂ y hy₂)) ht
        · by_cases hy₁ : y ∈ E₁
          · rw [hlam₂ x hx₂, hlam₁ y hy₁, add_comm b a]
            have hg' : g ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact hgap y hy₁ x hx₂
            have ht : 0 ≤ T (x,y) := by
              simpa [T, Q, f₁, f₂, hx₁, hy₂] using (hP x y).1
            exact mul_le_mul_of_nonneg_right (hcross hg') ht
          · have he : T (x,y) = 0 := by
              have hp : P x y = 0 := le_antisymm (by simpa [hsupport y hy₁ hy₂] using (hP x y).2) (hP x y).1
              simp [T, Q, f₁, f₂, hy₁, hy₂, hp]
            simp [he]
      · have he : T (x,y) = 0 := by
          have hp : P x y = 0 := le_antisymm (by simpa [hsupport x hx₁ hx₂] using (hP x y).2) (hP x y).1
          simp [T, Q, f₁, f₂, hx₁, hx₂, hp]
        simp [he]
  have hne : ∀ᵐ z : PairSpace, z.1 ≠ z.2 := by
    refine (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr ?_
    exact .of_forall fun x => (ae_iff.mpr (by simp))
  have hTswap (z : PairSpace) : T z.swap = T z := by
    simp only [T, Q, Prod.fst_swap, Prod.snd_swap, hPs z.2 z.1, mul_comm (f₁ z.2), mul_comm (f₂ z.2)]
  have hAmerge : Integrable (fun z => (A z + A z.swap) / 2) := by
    simpa only [Pi.add_apply, Function.comp_apply, div_eq_mul_inv, mul_comm] using (hA.add hA.swap).const_mul (2:ℝ)⁻¹
  have hcompare := integral_mono_ae hKT hAmerge
    (hne.mono fun z hz => by
      have h := hKle z.1 z.2 hz
      change K z * T z ≤ (A z + A z.swap) / 2
      unfold A
      rw [hTswap, Prod.fst_swap]
      convert h using 1
      ring)
  simp_rw [T, mul_sub] at hcompare
  have hAdd := integral_add hA hA.swap
  simp only [Function.comp_apply] at hAdd
  have hSwap : (∫ z : PairSpace, A z.swap) = ∫ z, A z := integral_prod_swap A
  rw [integral_sub hKP hKQ, integral_div, hAdd, hSwap] at hcompare
  have hEq : (∫ z, K z * Q z) =
      coulombPair (E₁.indicator ρ) (E₁.indicator ρ) + coulombPair (E₂.indicator ρ) (E₂.indicator ρ) := by
    simpa only [K, Q, mul_add, f₁, f₂, coulombPair] using integral_add hK₁ hK₂
  rw [hEq] at hcompare
  change (∫ z : PairSpace, K z * P z.1 z.2) ≤ _
  linarith only [hcompare, hcost]

theorem m3_separated_droplets_sharp_bound (γ : FiniteRankRDM 2) (E₁ E₂ : Set Space)
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (h₁ : ∫ x in E₁, density γ x = 1) (h₂ : ∫ x in E₂, density γ x = 1)
    (hsupport : ∀ x, x ∉ E₁ → x ∉ E₂ → density γ x = 0)
    (hD : HasCoulombEnergy (density γ)) (hI : Integrable (fun x => density γ x ^ (4/3 : ℝ)))
    {d₁ d₂ g : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hg : 0 < g)
    (hdiam₁ : ∀ x ∈ E₁, ∀ y ∈ E₁, ‖x - y‖ ≤ d₁)
    (hdiam₂ : ∀ x ∈ E₂, ∀ y ∈ E₂, ‖x - y‖ ≤ d₂)
    (hgap : ∀ x ∈ E₁, ∀ y ∈ E₂, g ≤ ‖x - y‖)
    (hsep : 2 / g ≤ 1 / d₁ + 1 / d₂) (C : ℝ) (hC : LaneEmdenBound C) :
    exchangeMagnitude γ ≤ coulombPair (E₁.indicator (density γ)) (E₁.indicator (density γ)) +
      coulombPair (E₂.indicator (density γ)) (E₂.indicator (density γ)) ∧
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4/3 : ℝ) := by
  let ρ := density γ
  let f₁ := E₁.indicator ρ
  let f₂ := E₂.indicator ρ
  have hdis (x : Space) (hx₁ : x ∈ E₁) (hx₂ : x ∈ E₂) : False := by
    simpa [sub_self, not_le.mpr hg] using hgap x hx₁ x hx₂
  have hsplit (x : Space) : f₁ x + f₂ x = ρ x := by
    by_cases hx₁ : x ∈ E₁
    · have hx₂ : x ∉ E₂ := fun hm => hdis x hx₁ hm
      simp [f₁, f₂, hx₁, hx₂]
    · by_cases hx₂ : x ∈ E₂
      · simp [f₁, f₂, hx₁, hx₂]
      · simpa [f₁, f₂, hx₁, hx₂] using (hsupport x hx₁ hx₂).symm
  have hdisf (x : Space) : f₁ x = 0 ∨ f₂ x = 0 := by
    by_cases hx₁ : x ∈ E₁
    · exact Or.inr (Set.indicator_of_notMem (fun hx₂ => hdis x hx₁ hx₂) _)
    · exact Or.inl (Set.indicator_of_notMem hx₁ _)
  have hfi₁ := (density_integrable γ).indicator hE₁
  have hfi₂ := (density_integrable γ).indicator hE₂
  have hM := disjoint_moment hdisf (Set.indicator_nonneg fun x _ => density_nonneg γ x)
    (Set.indicator_nonneg fun x _ => density_nonneg γ x) (by simpa only [hsplit] using hI)
    hfi₁.aestronglyMeasurable hfi₂.aestronglyMeasurable
  have hscalar (E : Set Space) (hE : MeasurableSet E) (hm : ∫ x in E, ρ x = 1)
      (hMI : Integrable (fun x => E.indicator ρ x ^ (4/3 : ℝ))) :
      coulombPair (E.indicator ρ) (E.indicator ρ) ≤ C * ∫ x, E.indicator ρ x ^ (4/3 : ℝ) := by
    have hf := (density_integrable γ).indicator hE
    have hfρ (x : Space) : |E.indicator ρ x| ≤ ρ x := by
      have hne : 0 ≤ ρ x := density_nonneg γ x
      by_cases hx : x ∈ E <;> simp [hx, abs_of_nonneg hne, hne]
    exact hC _ (Set.indicator_nonneg fun x _ => density_nonneg γ x) hf
      (by rwa [integral_indicator hE])
      (coulomb_integrable_of_bound hD hf.aestronglyMeasurable hf.aestronglyMeasurable hfρ hfρ) hMI
  have hk := m3_separated_droplets_kernel_bound ρ E₁ E₂ hE₁ hE₂ (density_nonneg γ) h₁ h₂
    hsupport (density_integrable γ) hD hd₁ hd₂ hg hdiam₁ hdiam₂ hgap hsep (exchangeHole γ)
    (exchangeHole_integrable γ).aestronglyMeasurable
    (fun x y => ⟨exchangeHole_nonneg γ x y, exchangeHole_le_density_mul γ x y⟩)
    (exchangeHole_symm γ) (integral_exchangeHole_le_density γ)
  rw [← exchangeMagnitude_eq_coulomb_integral γ hD] at hk
  refine ⟨hk, hk.trans ?_⟩
  change _ ≤ C * ∫ x, ρ x ^ (4/3 : ℝ)
  have hMe : (∫ x, ρ x ^ (4/3 : ℝ)) =
      (∫ x, f₁ x ^ (4/3 : ℝ)) + (∫ x, f₂ x ^ (4/3 : ℝ)) := by
    simpa only [hsplit] using hM.2.2
  rw [hMe, mul_add]
  exact add_le_add (hscalar E₁ hE₁ h₁ hM.1) (hscalar E₂ hE₂ h₂ hM.2.1)


/-- Any two disjoint unit-mass scalar optimizers attain the sharp bound as a rank-two state. -/
theorem m3_separated_droplets_attain (f g : Space → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hdis : ∀ x, f x = 0 ∨ g x = 0)
    (hfi : Integrable f) (hgi : Integrable g) (hfm : ∫ x, f x = 1) (hgm : ∫ x, g x = 1)
    (hD : HasCoulombEnergy (fun x => f x + g x))
    (hI : Integrable (fun x => (f x + g x) ^ (4/3 : ℝ))) (C : ℝ) (hC : LaneEmdenBound C)
    (hfopt : coulombPair f f = C * ∫ x, f x ^ (4/3 : ℝ))
    (hgopt : coulombPair g g = C * ∫ x, g x ^ (4/3 : ℝ)) :
    ∃ γ : FiniteRankRDM 2, γ.occ = (fun _ => 1) ∧ density γ = (fun x => f x + g x) ∧
      exchangeMagnitude γ = C * ∫ x, density γ x ^ (4/3 : ℝ) := by
  let u (i : Fin 2) : Space → ℝ := if i = 0 then f else g
  let ψ (i : Fin 2) (x : Space) : ℂ := Real.sqrt (u i x)
  have hu (i : Fin 2) (x : Space) : 0 ≤ u i x := by
    by_cases hi : i = 0 <;> simp [u, hi, hf x, hg x]
  have hui (i : Fin 2) : Integrable (u i) := by
    by_cases hi : i = 0 <;> simp [u, hi, hfi, hgi]
  have hum (i : Fin 2) : ∫ x, u i x = 1 := by
    by_cases hi : i = 0 <;> simp [u, hi, hfm, hgm]
  have huv (i j : Fin 2) (hij : i ≠ j) (x : Space) : u i x = 0 ∨ u j x = 0 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change f x = 0 ∨ g x = 0
      exact hdis x
    · change g x = 0 ∨ f x = 0
      exact (hdis x).symm
    · exact (hij rfl).elim
  have hprod (i j : Fin 2) (x : Space) :
      conj (ψ i x) * ψ j x = if i = j then (u i x : ℂ) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      dsimp only [ψ]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hu i x)]
    · rcases huv i j hij x with h | h <;> simp [ψ, h, hij]
  let γ : FiniteRankRDM 2 := {
    occ := fun _ => 1
    occ_bounds := fun _ => ⟨zero_le_one, le_rfl⟩
    φ := ψ
    overlap_integrable := fun i j => by
      simp_rw [hprod]
      by_cases h : i = j
      · simp only [ite_eq_left h]
        exact (hui i).ofReal
      · simp [h]
    orthonormal := fun i j => by
      simp_rw [hprod]
      by_cases h : i = j
      · simp only [ite_eq_left h, integral_complex_ofReal, hum, Complex.ofReal_one]
      · simp [h] }
  have hd (i : Fin 2) (x : Space) : orbitalDensity γ i x = u i x := by
    change ‖(Real.sqrt (u i x) : ℂ)‖^2 = u i x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hu i x)]
  have hργ : density γ = fun x => f x + g x := by
    funext x
    rw [rank2_density γ rfl, hd, hd]
    rfl
  have hφ (x : Space) : γ.φ 0 x = 0 ∨ γ.φ 1 x = 0 := by
    rcases hdis x with h | h
    · left
      change (Real.sqrt (f x) : ℂ) = 0
      simp [h]
    · right
      change (Real.sqrt (g x) : ℂ) = 0
      simp [h]
  have he := (m3_disjoint_orbitals_sharp_bound γ rfl (by rwa [hργ])
    (by simpa only [hργ] using hI) hφ C hC).1
  have hd₀ : orbitalDensity γ 0 = f := funext (hd 0)
  have hd₁ : orbitalDensity γ 1 = g := funext (hd 1)
  rw [hd₀, hd₁] at he
  have hM := (disjoint_moment hdis hf hg hI hfi.aestronglyMeasurable hgi.aestronglyMeasurable).2.2
  refine ⟨γ, rfl, hργ, ?_⟩
  rw [hργ, he, hfopt, hgopt, hM, mul_add]

/-- A compactly supported scalar optimizer and its translate realize the rank-two value. -/
theorem m3_separated_translate_attains (f : Space → ℝ) {R : ℝ} (hR : 0 < R)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, f x ≠ 0 → ‖x‖ ≤ R)
    (hfi : Integrable f) (hm : ∫ x, f x = 1) (hD : HasCoulombEnergy f)
    (hI : Integrable (fun x => f x ^ (4/3 : ℝ))) (C : ℝ) (hC : LaneEmdenBound C)
    (hopt : coulombPair f f = C * ∫ x, f x ^ (4/3 : ℝ)) :
    ∃ t : Space, ‖t‖ = 4*R ∧ ∃ γ : FiniteRankRDM 2,
      γ.occ = (fun _ => 1) ∧ density γ = (fun x => f x + f (x-t)) ∧
      exchangeMagnitude γ = C * ∫ x, density γ x ^ (4/3 : ℝ) := by
  let t : Space := EuclideanSpace.single 0 (4*R)
  let g (x : Space) := f (x-t)
  have ht : ‖t‖ = 4*R := by
    dsimp [t]
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hgi : Integrable g := hfi.comp_sub_right t
  have hgm : ∫ x, g x = 1 := (integral_sub_right_eq_self (μ := (volume : Measure Space)) f t).trans hm
  have hgn (x : Space) : 0 ≤ g x := hf (x-t)
  have hgap (x y : Space) (hx : f x ≠ 0) (hy : g y ≠ 0) : 2*R ≤ ‖x-y‖ := by
    have h₁ := norm_add_le x (t-x)
    rw [show x + (t-x) = t by abel] at h₁
    have h₂ := norm_add_le (y-x) (t-y)
    rw [show y-x+(t-y) = t-x by abel, norm_sub_rev y x, norm_sub_rev t y] at h₂
    linarith only [ht, h₁, h₂, hsupport x hx, hsupport (y-t) hy]
  have hdis (x : Space) : f x = 0 ∨ g x = 0 := by
    by_cases hx : f x = 0
    · exact Or.inl hx
    · right
      by_contra hy
      have hh := hgap x x hx hy
      simp only [sub_self, norm_zero] at hh
      linarith
  have hKsub (z : PairSpace) : coulombHalf (z.1-t) (z.2-t) = coulombHalf z.1 z.2 := by
    rw [coulombHalf, coulombHalf, show z.1-t-(z.2-t) = z.1-z.2 by abel]
  let F (z : PairSpace) := coulombHalf z.1 z.2 * (f z.1 * f z.2)
  have hFtrans (z : PairSpace) : F (z - (t,t)) = coulombHalf z.1 z.2 * (g z.1 * g z.2) := by
    change coulombHalf (z.1-t) (z.2-t) * (g z.1 * g z.2) = _
    rw [hKsub]
  let _ : (volume : Measure PairSpace).IsAddRightInvariant := by
    change ((volume : Measure Space).prod volume).IsAddRightInvariant
    infer_instance
  have hFi : Integrable F volume := hD
  have hFg : HasCoulombEnergy g :=
    (hFi.comp_sub_right (t, t)).congr (.of_forall hFtrans)
  have hgg : coulombPair g g = coulombPair f f := by
    change (∫ z : PairSpace, coulombHalf z.1 z.2 * (g z.1 * g z.2)) = ∫ z, F z
    simpa only [hFtrans] using
      integral_sub_right_eq_self (μ := (volume : Measure PairSpace)) F (t, t)
  have hgmoment : (∫ x, g x ^ (4/3 : ℝ)) = ∫ x, f x ^ (4/3 : ℝ) :=
    integral_sub_right_eq_self (μ := (volume : Measure Space)) (fun x => f x ^ (4/3 : ℝ)) t
  have hI' : Integrable (fun x => (f x + g x) ^ (4/3 : ℝ)) := by
    refine (hI.add (hI.comp_sub_right t)).congr (.of_forall fun x => ?_)
    rcases hdis x with h | h
    · change f x ^ (4/3 : ℝ) + g x ^ (4/3 : ℝ) = _
      simp [h, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
    · change f x ^ (4/3 : ℝ) + g x ^ (4/3 : ℝ) = _
      simp [h, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
  have hfg : Integrable (fun z : PairSpace => coulombHalf z.1 z.2 * (f z.1 * g z.2)) := by
    refine ((hfi.mul_prod hgi).const_mul (1/(4*R))).mono' ?_ (.of_forall fun z => ?_)
    · exact (((measurable_const.div
        (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
          AEStronglyMeasurable (fun z : PairSpace => coulombHalf z.1 z.2) volume)).mul
          (hfi.mul_prod hgi).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coulombHalf_nonneg _ _)
        (mul_nonneg (hf _) (hgn _)))]
      by_cases hx : f z.1 = 0
      · simp [hx]
      · by_cases hy : g z.2 = 0
        · simp [hy]
        · exact mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (by positivity) (by
              have he := hgap z.1 z.2 hx hy
              linarith only [he])) (mul_nonneg (hf _) (hgn _))
  have hgf : Integrable (fun z : PairSpace => coulombHalf z.1 z.2 * (g z.1 * f z.2)) := by
    refine hfg.swap.congr (.of_forall fun z => ?_)
    change coulombHalf z.2 z.1 * (f z.2 * g z.1) = coulombHalf z.1 z.2 * (g z.1 * f z.2)
    rw [mul_comm (f z.2), coulombHalf, coulombHalf, norm_sub_rev z.2 z.1]
  have hD' : HasCoulombEnergy (fun x => f x + g x) := by
    exact ((hFi.add hfg).add (hgf.add hFg)).congr (.of_forall fun z => by
      change F z + coulombHalf z.1 z.2 * (f z.1 * g z.2) +
        (coulombHalf z.1 z.2 * (g z.1 * f z.2) + coulombHalf z.1 z.2 * (g z.1 * g z.2)) =
          coulombHalf z.1 z.2 * ((f z.1 + g z.1) * (f z.2 + g z.2))
      dsimp only [F]
      ring)
  exact ⟨t, ht, m3_separated_droplets_attain f g hf hgn hdis hfi hgi hm hgm hD' hI' C hC hopt
    (hgg.trans (hopt.trans (congrArg (C * ·) hgmoment.symm)))⟩

private theorem cube_rpow_thirds {x : ℝ} (hx : 0 ≤ x) (q : ℝ) :
    (x ^ (q / 3 : ℝ)) ^ 3 = x ^ q := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]
  norm_num

theorem m3_convexity_constant :
    (20629/100000 : ℝ) < 1 - (2:ℝ) ^ (-(1/3) : ℝ) := by
  have hp : 0 < (2:ℝ) ^ (1/3:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have he := cube_rpow_thirds (x := 2) (by norm_num) 1
  rw [Real.rpow_one] at he
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have h : ((2:ℝ) ^ (1/3:ℝ))⁻¹ < (1 - 20629/100000 : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [inv_pow, he]
    norm_num
  linarith

/-- Two-point estimate for the loss upon splitting a unit density. -/
theorem m3_convexity_deficit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (1 - (2:ℝ) ^ (-(1/3) : ℝ)) * (4 * a * b) ≤ 1 - a ^ (4/3 : ℝ) - b ^ (4/3 : ℝ) := by
  let A := a ^ (1/3 : ℝ)
  let B := b ^ (1/3 : ℝ)
  let T := (2:ℝ) ^ (-(1/3) : ℝ)
  let m := (A + B)/2
  let v := (A - B)/2
  let F (x : ℝ) := 1 + x + x^2
  have hA : 0 ≤ A := Real.rpow_nonneg ha _
  have hB : 0 ≤ B := Real.rpow_nonneg hb _
  have hT : 0 ≤ T := Real.rpow_nonneg (by norm_num) _
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hAc : A^3 = a := by simpa [A] using cube_rpow_thirds ha 1
  have hBc : B^3 = b := by simpa [B] using cube_rpow_thirds hb 1
  have hTc : T^3 = 1/2 := by
    dsimp [T]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow, cube_rpow_thirds (by norm_num), Real.rpow_one]
    norm_num
  have hmT : m ≤ T := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hT
    rw [hTc]
    have h := mul_nonneg (sq_nonneg (A-B)) (add_nonneg hA hB)
    dsimp [m]
    nlinarith only [h, hAc, hBc, hab]
  have hF (x : ℝ) (hx : 0 ≤ x) : 0 < F x := by dsimp [F]; positivity
  have hFA : 0 < F A := hF A hA
  have hFB : 0 < F B := hF B hB
  have hFm : 0 < F m := hF m hm
  have hFT : 0 < F T := hF T hT
  have hden : F m ≤ F T := by
    dsimp [F]
    linarith only [hmT, pow_le_pow_left₀ hm hmT 2]
  have hmid : 2 / F m ≤ 1 / F A + 1 / F B := by
    have hv : v^2 ≤ m^2 := by
      have hp := mul_nonneg hA hB
      dsimp [v, m]
      nlinarith only [hp]
    have hid : (F A + F B) * F m - 2 * (F A * F B) =
        2 * v^2 * (3*m + 3*m^2 - v^2) := by dsimp [F, m, v]; ring
    have hh : 0 ≤ 2 * v^2 * (3*m + 3*m^2 - v^2) :=
      mul_nonneg (by positivity) (by nlinarith only [hv, hm, sq_nonneg m])
    rw [div_add_div _ _ hFA.ne' hFB.ne', div_le_div_iff₀ hFm (mul_pos hFA hFB)]
    linarith only [hid, hh]
  have hFTe : 2 / F T = 4 * (1-T) := by
    apply (div_eq_iff hFT.ne').mpr
    dsimp [F]
    nlinarith only [hTc]
  have hsum : 4 * (1-T) ≤ 1/F A + 1/F B :=
    hFTe ▸ (div_le_div_of_nonneg_left (by norm_num) hFm hden).trans hmid
  have ha4 : a ^ (4/3 : ℝ) = a*A := by
    rw [show (4/3 : ℝ) = 1 + 1/3 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one]
  have hb4 : b ^ (4/3 : ℝ) = b*B := by
    rw [show (4/3 : ℝ) = 1 + 1/3 by norm_num, Real.rpow_add' hb (by norm_num), Real.rpow_one]
  have hAden : b / F A = 1-A := by
    apply (div_eq_iff hFA.ne').mpr
    dsimp [F]
    nlinarith only [hAc, hab]
  have hBden : a / F B = 1-B := by
    apply (div_eq_iff hFB.ne').mpr
    dsimp [F]
    nlinarith only [hBc, hab]
  have he : (a*b) * (1/F A + 1/F B) = 1 - a*A - b*B := calc
    _ = a*(b/F A) + b*(a/F B) := by ring
    _ = _ := by rw [hAden, hBden]; linarith only [hab]
  have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg ha hb)
  rw [he] at h
  rw [ha4, hb4]
  change (1-T) * (4*a*b) ≤ _
  linarith only [h]

theorem m3_convexity_radial_deficit {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1 - (2:ℝ) ^ (-(1/3) : ℝ)) * r^2 ≤
      1 - ((1 + Real.sqrt (1-r^2))/2) ^ (4/3 : ℝ) -
        ((1 - Real.sqrt (1-r^2))/2) ^ (4/3 : ℝ) := by
  have hr₂ : r ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hr hr' 2
  have hs := Real.sq_sqrt (sub_nonneg.mpr hr₂)
  have hs₁ : Real.sqrt (1-r^2) ≤ 1 := by nlinarith only [hs, sq_nonneg r]
  have hh := m3_convexity_deficit
    (a := (1 + Real.sqrt (1-r^2))/2) (b := (1 - Real.sqrt (1-r^2))/2)
    (by positivity) (by linarith only [hs₁]) (by ring)
  rw [show 4 * ((1 + Real.sqrt (1-r^2))/2) * ((1 - Real.sqrt (1-r^2))/2) = r^2 by
    nlinarith only [hs]] at hh
  exact hh

private def m3Quartic (y : ℝ) : ℝ :=
  16 * (163/2000 + (20629/100000) * y)^3 * (1/2 - y) - (799/2000 - y) * y^2

private theorem bernstein_nonneg {t a b c d e : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ a*(1-t)^4 + 4*b*t*(1-t)^3 + 6*c*t^2*(1-t)^2 + 4*d*t^3*(1-t) + e*t^4 := by
  have := sub_nonneg.mpr ht'
  positivity

theorem m3_universal_quartic_bernstein_pos (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 799/2000) :
    0 ≤ 16 * (163/2000 + (20629/100000) * y)^3 * (1/2 - y) - (799/2000 - y) * y^2 := by
  change 0 ≤ m3Quartic y
  rcases le_or_gt y (13/50) with h | h
  · let t := y / (13/50)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht' : t ≤ 1 := by dsimp [t]; linarith
    have hyEq : y = 0 + (13/50)*t := by dsimp [t]; ring
    rw [hyEq]
    convert bernstein_nonneg ht ht'
      (a := 4330747/1000000000) (b := 59053083039/10000000000000)
      (c := 119086444639681/37500000000000000) (d := 7051752608970933/62500000000000000000)
      (e := 4501564654541199/97656250000000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1
    simp only [m3Quartic]
    ring
  · rcases le_or_gt y (27/100) with h' | h'
    · let t := (y - 13/50)/(27/100-13/50)
      have ht : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
      have ht' : t ≤ 1 := (div_le_iff₀ (by norm_num)).mpr (by linarith)
      have hyEq : y = 13/50 + (27/100-13/50)*t := by dsimp [t]; ring
      rw [hyEq]
      convert bernstein_nonneg ht ht'
        (a := 4501564654541199/97656250000000000000) (b := 136029393502886511/3125000000000000000000)
        (c := 425576798536489591/9375000000000000000000) (d := 648522478863880101/12500000000000000000000)
        (e := 394863994926939001/6250000000000000000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1
      simp only [m3Quartic]
      ring
    · let t := (y - 27/100)/(799/2000-27/100)
      have ht : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
      have ht' : t ≤ 1 := (div_le_iff₀ (by norm_num)).mpr (by linarith)
      have hyEq : y = 27/100 + (799/2000-27/100)*t := by dsimp [t]; ring
      rw [hyEq]
      convert bernstein_nonneg ht ht'
        (a := 394863994926939001/6250000000000000000000) (b := 52366787143487016399/250000000000000000000000)
        (c := 4358705298513786451591/3750000000000000000000000)
        (d := 333005966467505620920081/100000000000000000000000000)
        (e := 7081497217359122897437611/1000000000000000000000000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1
      simp only [m3Quartic]
      ring

private def m3Slope : ℝ := (9423/14000)/(20859/14000) - 1/3
private def m3Threshold : ℝ :=
  (1/2) * (9423/14000 + (20859/14000) * (3/4 + (135/256) * m3Slope^2))
private def m3AngularThreshold : ℝ := 1201/2000 + 2*(1-1201/2000)/(314159/100000)

theorem m3_universal_cube_closure : m3AngularThreshold^2 < m3Threshold^3 := by
  norm_num [m3AngularThreshold, m3Threshold, m3Slope]

private theorem m3_angular_threshold_of_axis {x τ c y : ℝ}
    (hx : 2163/2000 < x) (hτ : τ ≤ 1) (hy : 0 ≤ y)
    (hc : c ≤ τ) (hcy : c ≤ τ*(1-y) + (1-τ)*y)
    (haxis : x ≤ 1 + (1/2) * (1-τ) ^ (1/3 : ℝ) * y ^ (2/3 : ℝ) -
      (1 - (2:ℝ) ^ (-(1/3) : ℝ))*y) : c ≤ 1201/2000 := by
  by_contra! hc'
  let u := 2*τ - 1
  have hu : 0 < u := by dsimp [u]; linarith only [hc, hc']
  have hu₁ : u ≤ 1 := by dsimp [u]; linarith only [hτ]
  have hcy' : 201/2000 < u * (1/2-y) := by dsimp [u]; nlinarith only [hc', hcy]
  have hyhalf : 0 < 1/2-y := by
    by_contra! hn
    linarith only [hcy', mul_nonpos_of_nonneg_of_nonpos hu.le hn]
  have hy' : y ≤ 799/2000 := by
    linarith only [hcy', mul_le_mul_of_nonneg_right hu₁ hyhalf.le]
  have hcoef : (1-u)*(1/2-y) ≤ 799/2000-y := by linarith only [hcy']
  have hBern := m3_universal_quartic_bernstein_pos y hy hy'
  have hle : (1-u)*y^2/16 ≤ (163/2000 + (20629/100000)*y)^3 := by
    have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg y)
    apply le_of_mul_le_mul_right _ hyhalf
    nlinarith only [hm, hBern]
  have hκ := mul_le_mul_of_nonneg_right m3_convexity_constant.le hy
  have hpre : 163/2000 + (20629/100000)*y < (1/2)*(1-τ)^(1/3:ℝ)*y^(2/3:ℝ) := by
    linarith only [hx, haxis, hκ]
  have hcube := pow_lt_pow_left₀ hpre (by positivity : 0 ≤ (163/2000 : ℝ) + (20629/100000)*y)
    (by decide : 3 ≠ 0)
  rw [mul_pow, mul_pow, cube_rpow_thirds (sub_nonneg.mpr hτ), cube_rpow_thirds hy,
    Real.rpow_one, show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast] at hcube
  dsimp [u] at hle
  linarith only [hle, hcube]

private theorem m3_cross_bound (d s : ℝ) (hd : 0 < d)
    (hR : 2163/1000 ≤ d+s) (hs : 9423/14000 ≤ s) :
    2*m3Threshold ≤ s + d*(3/4 + (135/256) * (max 0 (s/d - 1/3))^2) := by
  let a := m3Slope
  let k : ℝ := 135/256
  let z := s/d - 1/3
  have ha : 0 ≤ a := by norm_num [a, m3Slope]
  have hq : 2*a*z - a^2 ≤ (max 0 z)^2 := by
    have hlin := mul_le_mul_of_nonneg_left (le_max_right 0 z) (show 0 ≤ 2*a by positivity)
    nlinarith only [hlin, sq_nonneg (max 0 z - a)]
  have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ d*k by positivity)
  have hz : d*z = s - d/3 := by dsimp [z]; field_simp
  have he : d*k*(2*a*z - a^2) = k*(2*a*(s-d/3) - d*a^2) := by
    calc
      _ = k*(2*a*(d*z) - d*a^2) := by ring
      _ = _ := by rw [hz]
  rw [he] at hm
  let β : ℝ := 3/4 - k*(2*a/3 + a^2)
  let η : ℝ := 1 + 2*k*a - β
  have hβ : 0 ≤ β := by norm_num [β, k, a, m3Slope]
  have hη : 0 ≤ η := by norm_num [η, β, k, a, m3Slope]
  have hlin := add_le_add (mul_le_mul_of_nonneg_left hR hβ) (mul_le_mul_of_nonneg_left hs hη)
  have hconst : β*(2163/1000) + η*(9423/14000) = 2*m3Threshold := by
    norm_num [β, η, k, a, m3Threshold, m3Slope]
  rw [hconst] at hlin
  dsimp [β, η] at hlin
  change 2*m3Threshold ≤ s + d*(3/4 + k * (max 0 z)^2)
  linarith only [hlin, hm]

/-- Algebraic closure of the normalized orbital-average and cross-ball estimates. -/
theorem m3_universal_ratio_le_2163_2000 (x d s τ c y L : ℝ)
    (hd : 0 < d) (hτ : τ ≤ 1) (hc₀ : 0 ≤ c) (hy : 0 ≤ y)
    (hc : c ≤ τ) (hcy : c ≤ τ*(1-y) + (1-τ)*y)
    (hmean : x = (d+s)/2)
    (hhaar : x ≤ 6/7 + s/3)
    (haxis : x ≤ 1 + (1/2) * (1-τ) ^ (1/3 : ℝ) * y ^ (2/3 : ℝ) -
      (1 - (2:ℝ) ^ (-(1/3) : ℝ))*y)
    (hL : L ≤ (2/Real.pi + (1-2/Real.pi)*c) ^ (2/3 : ℝ))
    (hcross : s + d*(3/4 + (135/256)*(max 0 (s/d - 1/3))^2) ≤ 2*L) :
    x ≤ 2163/2000 := by
  by_contra! hx
  have hc' := m3_angular_threshold_of_axis hx hτ hy hc hcy haxis
  have hπ : (314159/100000 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d6]
  have hcoef : 0 ≤ 1 - 2/Real.pi := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith only [hπ])
  have hbase : 0 ≤ 2/Real.pi + (1-2/Real.pi)*c := by positivity
  have hbase' : 2/Real.pi + (1-2/Real.pi)*c ≤ m3AngularThreshold := calc
    _ ≤ 2/Real.pi + (1-2/Real.pi)*(1201/2000) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hc' hcoef)
    _ = 1201/2000 + (2*(1-1201/2000))/Real.pi := by ring
    _ ≤ m3AngularThreshold := by
      unfold m3AngularThreshold
      exact add_le_add (le_refl _) (div_le_div_of_nonneg_left
        (by norm_num : (0:ℝ) ≤ 2*(1-1201/2000)) (by norm_num : (0:ℝ) < 314159/100000) hπ.le)
  have hL' := hL.trans (Real.rpow_le_rpow hbase hbase' (by norm_num : (0:ℝ) ≤ 2/3))
  have hcross' := m3_cross_bound d s hd (by linarith only [hmean, hx]) (by linarith only [hhaar, hx])
  have hT : m3Threshold ≤ m3AngularThreshold ^ (2/3 : ℝ) := by linarith only [hL', hcross', hcross]
  have hcube := pow_le_pow_left₀ (show 0 ≤ m3Threshold by norm_num [m3Threshold, m3Slope]) hT 3
  rw [cube_rpow_thirds (show 0 ≤ m3AngularThreshold by norm_num [m3AngularThreshold]),
    show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast] at hcube
  exact (not_lt_of_ge hcube) m3_universal_cube_closure

/-- The normalized closure applied to the exchange energy and its Bloch decomposition.
The axis, angular, Haar and cross-ball estimates are explicit inputs. -/
theorem m3_rank2_exchange_le_2163_2000 (γ : FiniteRankRDM 2)
    (hγ : γ.occ = fun _ => 1) (hD : HasCoulombEnergy (density γ)) (C : ℝ)
    (hCI : 0 < C * ∫ x, density γ x ^ (4/3 : ℝ)) (τ c y L : ℝ)
    (hτ : τ ≤ 1) (hc₀ : 0 ≤ c) (hy : 0 ≤ y)
    (hc : c ≤ τ) (hcy : c ≤ τ*(1-y) + (1-τ)*y) :
    let CI := C * ∫ x, density γ x ^ (4/3 : ℝ)
    let d := coulombPair (density γ) (density γ) / CI
    let s := (∑ i : Fin 3, coulombPair (fun x => density γ x * rank2Bloch γ x i)
      (fun x => density γ x * rank2Bloch γ x i)) / CI
    0 < d →
    exchangeMagnitude γ / CI ≤ 6/7 + s/3 →
    exchangeMagnitude γ / CI ≤ 1 + (1/2) * (1-τ) ^ (1/3 : ℝ) * y ^ (2/3 : ℝ) -
      (1 - (2:ℝ) ^ (-(1/3) : ℝ))*y →
    L ≤ (2/Real.pi + (1-2/Real.pi)*c) ^ (2/3 : ℝ) →
    s + d*(3/4 + (135/256)*(max 0 (s/d - 1/3))^2) ≤ 2*L →
    exchangeMagnitude γ ≤ (2163/2000) * (C * ∫ x, density γ x ^ (4/3 : ℝ)) := by
  dsimp only
  intro hd hhaar haxis hL hcross
  have hex := rank2_bloch_exchange_identity γ hγ hD
  apply (div_le_iff₀ hCI).mp
  exact m3_universal_ratio_le_2163_2000 _ _ _ τ c y L hd hτ hc₀ hy hc hcy
    (by rw [hex]; ring) hhaar haxis hL hcross

/-- Terminal scalar arithmetic comparison for the box-constrained conformal `S³` Aubin–Talenti
spectral expression: the closed-form value `λ₀ * (1/5 + (2/5) * (a² + b²))` lies strictly below
`10737/10000`, hence strictly below the elementary Gaussian trial lower bound `√(32/27)` on `C₁`.
The `S³` spherical-harmonic spectrum derivation and `LaneEmdenBound C → √(32/27) ≤ C` are analytic
inputs outside this terminal arithmetic lemma. -/
theorem m3_aubin_talenti_s3_arithmetic_bound :
    let lam : ℝ := 8 / (3 * Real.pi ^ (1/3 : ℝ))
    let a : ℝ := 32 * Real.sqrt 2 / (15 * Real.pi)
    let b : ℝ := (56 - 32*Real.sqrt 2) / (15 * Real.pi)
    lam * (1/5 + (2/5)*(a^2+b^2)) < 10737/10000 ∧
      (10737/10000 : ℝ) < Real.sqrt (32/27) := by
  dsimp
  have hπ : (31415926535/10000000000 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d20]
  have hπc : (146459188/100000000 : ℝ) < Real.pi ^ (1/3 : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg Real.pi_pos.le _)
    rw [cube_rpow_thirds Real.pi_pos.le, Real.rpow_one]
    linarith only [hπ]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs' : (141421356237/100000000000 : ℝ) < Real.sqrt 2 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), hs]
    norm_num
  have hn : (32*Real.sqrt 2)^2 + (56-32*Real.sqrt 2)^2 ≤
      7232 - 3584*(141421356237/100000000000) := by
    nlinarith only [hs, hs']
  have hsum : (32 * Real.sqrt 2 / (15 * Real.pi))^2 +
      ((56 - 32*Real.sqrt 2) / (15 * Real.pi))^2 ≤
      (7232 - 3584*(141421356237/100000000000)) / (15*(31415926535/10000000000))^2 := by
    rw [div_pow, div_pow, ← add_div]
    exact (div_le_div_of_nonneg_right hn (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hπ]) 2))
  have hLam : 8 / (3 * Real.pi ^ (1/3 : ℝ)) ≤ 8 / (3*(146459188/100000000)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hπc])
  have hh := mul_le_mul hLam
    (add_le_add (le_refl (1/5 : ℝ)) (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2/5)))
    (show 0 ≤ (1/5:ℝ) + 2/5 * ((32 * Real.sqrt 2 / (15 * Real.pi))^2 +
      ((56 - 32*Real.sqrt 2) / (15 * Real.pi))^2) by positivity) (by norm_num)
  have hsqrt : (10737/10000 : ℝ) < Real.sqrt (32/27) := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hh.trans_lt (by norm_num), hsqrt⟩

/-- Parameterized consequence of `m3_aubin_talenti_s3_arithmetic_bound`: for any constant `C`
bounded below by the Gaussian trial value `√(32/27)`, the box-constrained `S³` Aubin–Talenti
expression is strictly smaller than `C`. -/
theorem m3_aubin_talenti_s3_bound_lt_of_ge {C : ℝ} (hC : Real.sqrt (32/27) ≤ C) :
    let lam : ℝ := 8 / (3 * Real.pi ^ (1/3 : ℝ))
    let a : ℝ := 32 * Real.sqrt 2 / (15 * Real.pi)
    let b : ℝ := (56 - 32*Real.sqrt 2) / (15 * Real.pi)
    lam * (1/5 + (2/5)*(a^2+b^2)) < C := by
  have h := m3_aubin_talenti_s3_arithmetic_bound
  exact (h.1.trans h.2).trans_le hC

/-- Terminal scalar ratio inequality comparing the uniform-ball balanced-Ising coefficient `11/12`
against the hedgehog coefficient `π²/10` (the spherical-Bessel eigenvalue derivation is outside
this scalar lemma). -/
theorem m3_hedgehog_beats_balanced_ising_ratio : (11/12 : ℝ) < Real.pi^2/10 := by
  have hπ : (31415926535/10000000000 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d20]
  have hs := pow_lt_pow_left₀ hπ (by norm_num : (0:ℝ) ≤ 31415926535/10000000000)
    (by decide : 2 ≠ 0)
  linarith only [hs]

/-- Terminal algebraic comparison restoring the common direct energy `D` and spectral scale
`I * lam₁` from explicit scalar hypotheses `hising` and `hhedgehog` (uniform-ball state
construction and eigenvalue bounds are external inputs). -/
theorem m3_uniform_ball_exchange_comparison {D I lam₁ ising hedgehog : ℝ}
    (hI : 0 < I) (hLam : 0 < lam₁)
    (hising : ising ≤ (1/2) * (D + I * lam₁ * (11/12)))
    (hhedgehog : hedgehog = (1/2) * (D + I * lam₁ * (Real.pi^2/10))) :
    ising < hedgehog := by
  rw [hhedgehog]
  exact hising.trans_lt (mul_lt_mul_of_pos_left
    (add_lt_add_of_le_of_lt le_rfl
      (mul_lt_mul_of_pos_left m3_hedgehog_beats_balanced_ising_ratio (mul_pos hI hLam)))
    (by norm_num))

end PerdewSunSchurPSD
