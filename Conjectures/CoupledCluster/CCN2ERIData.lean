import Conjectures.CoupledCluster.CCBeH2Integrals

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCN2Integrals
open CCH4PolyEnvelope CCBeH2Integrals.Packed
open CCBeH2Integrals (boysF boysF_smooth boysF_zero_arg K PolyEnv)
open CCBeH2Integrals.Bank (readRow unpack zeroEnv)
open Set MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

-- ============================================================================
-- 1. Two-Subinterval Domain Decomposition on R ∈ [1.899, 2.501] a_0
-- ============================================================================

abbrev SubInt := Fin 2
abbrev AO := Fin 10
abbrev Prim := Fin 3
abbrev Shell := Fin 3
abbrev Mat := Matrix AO AO ℝ

def subCenterQ : SubInt → ℚ := ![2052/1000, 2348/1000]
def subHalfQ : SubInt → ℚ := ![154/1000, 154/1000]
def subMinQ (s : SubInt) : ℚ := subCenterQ s - subHalfQ s

def subInterval : SubInt → Set ℝ :=
  ![Icc (1899/1000 : ℝ) (2205/1000), Icc (2195/1000 : ℝ) (2501/1000)]

def subNeighborhood (s : SubInt) : Set ℝ :=
  Ioo (((subCenterQ s - subHalfQ s : ℚ) : ℝ)) (((subCenterQ s + subHalfQ s : ℚ) : ℝ))

def n2Tube : Set ℝ := Icc (1899/1000 : ℝ) (2501/1000)
def n2Neighborhood : Set ℝ := Ioo (1898/1000 : ℝ) (2502/1000)

def coordSub (s : SubInt) (R : ℝ) : ℝ :=
  (R - (subCenterQ s : ℝ)) / (subHalfQ s : ℝ)

theorem subInterval_subset (s : SubInt) : subInterval s ⊆ subNeighborhood s := by
  fin_cases s
  · rintro R ⟨hl, hu⟩
    simp only [subNeighborhood, subCenterQ, subHalfQ]
    norm_num at hl hu ⊢
    constructor <;> linarith
  · rintro R ⟨hl, hu⟩
    simp only [subNeighborhood, subCenterQ, subHalfQ]
    norm_num at hl hu ⊢
    constructor <;> linarith

theorem subNeighborhood_subset (s : SubInt) : subNeighborhood s ⊆ n2Neighborhood := by
  fin_cases s
  · rintro R ⟨hl, hu⟩
    simp only [subCenterQ, subHalfQ] at hl hu
    norm_num at hl hu
    exact ⟨by linarith, by linarith⟩
  · rintro R ⟨hl, hu⟩
    simp only [subCenterQ, subHalfQ] at hl hu
    norm_num at hl hu
    exact ⟨by linarith, by linarith⟩

theorem tube_subset : n2Tube ⊆ n2Neighborhood := by
  rintro R ⟨hl, hu⟩
  exact ⟨by linarith, by linarith⟩

theorem tube_cover {R : ℝ} (hR : R ∈ n2Tube) : R ∈ subInterval 0 ∨ R ∈ subInterval 1 := by
  rcases le_or_gt R (2200/1000 : ℝ) with h | h
  · left; exact ⟨hR.1, by linarith⟩
  · right; exact ⟨by linarith, hR.2⟩

theorem neighborhood_cover {R : ℝ} (hR : R ∈ n2Neighborhood) :
    R ∈ subNeighborhood 0 ∨ R ∈ subNeighborhood 1 := by
  rcases le_or_gt R (2200/1000 : ℝ) with h | h
  · left
    simp only [subNeighborhood, subCenterQ, subHalfQ]
    norm_num
    exact ⟨by linarith [hR.1], by linarith⟩
  · right
    simp only [subNeighborhood, subCenterQ, subHalfQ]
    norm_num
    exact ⟨by linarith, by linarith [hR.2]⟩

theorem coordSub_bound {s : SubInt} {R : ℝ} (h : R ∈ subNeighborhood s) : |coordSub s R| ≤ 1 := by
  fin_cases s
  · obtain ⟨hl, hu⟩ := h
    simp only [subCenterQ, subHalfQ] at hl hu
    norm_num at hl hu
    unfold coordSub subCenterQ subHalfQ
    rw [abs_le]
    norm_num
    constructor <;> linarith
  · obtain ⟨hl, hu⟩ := h
    simp only [subCenterQ, subHalfQ] at hl hu
    norm_num at hl hu
    unfold coordSub subCenterQ subHalfQ
    rw [abs_le]
    norm_num
    constructor <;> linarith

theorem subMin_le {s : SubInt} {R : ℝ} (h : R ∈ subNeighborhood s) : (subMinQ s : ℝ) ≤ R :=
  le_of_lt h.1

theorem one_lt_subMin (s : SubInt) : (1 : ℝ) < (subMinQ s : ℝ) := by
  fin_cases s <;> norm_num [subMinQ, subCenterQ, subHalfQ]

theorem one_lt_R {s : SubInt} {R : ℝ} (h : R ∈ subNeighborhood s) : (1 : ℝ) < R :=
  lt_of_lt_of_le (one_lt_subMin s) (subMin_le h)

-- ============================================================================
-- 2. Asymptotic Exponential & Boys Function Bounds for T ≥ 60, m ≤ 4
-- ============================================================================

def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * oddDoubleFact n

theorem exp_neg_le_inv_D {T : ℝ} (hT : 52 ≤ T) : Real.exp (-T) ≤ 1 / (D : ℝ) := by
  have he1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have he52 : (65 / 24 : ℝ) ^ 52 ≤ Real.exp 52 := by
    calc (65 / 24 : ℝ) ^ 52 ≤ (Real.exp 1) ^ 52 := pow_le_pow_left₀ (by norm_num) he1 52
      _ = Real.exp (52 * 1) := (Real.exp_nat_mul 1 52).symm
      _ = Real.exp 52 := by ring_nf
  have hD : (D : ℝ) ≤ (65 / 24 : ℝ) ^ 52 := by norm_num [D]
  have hle : (D : ℝ) ≤ Real.exp T :=
    hD.trans (he52.trans (Real.exp_le_exp.mpr hT))
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num [D]) hle

private def boysInf (m : ℕ) (T : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (2 * m) * Real.exp (-T * t ^ 2)

private theorem integrableOn_pow_exp_Ioi (k : ℕ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-T * t ^ 2)) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-T * t ^ 2)) (Ioc (0 : ℝ) 1) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-T * t ^ 2)) (Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (k.factorial : ℝ) * (2 / T) ^ k *
        Real.exp (-(T / 2) * t ^ 2)) (Ioi (1 : ℝ)) volume :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < T / 2)).const_mul _).integrableOn
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have hpow : (T / 2 * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (T / 2 * t ^ 2) :=
      Real.pow_div_factorial_le_exp (T / 2 * t ^ 2) (by positivity) k
    have htk : t ^ k ≤ t ^ (2 * k) := by
      have : t ^ k ≤ (t ^ 2) ^ k := pow_le_pow_left₀ (by linarith) (by nlinarith) k
      simpa [pow_mul] using this
    have hbound : t ^ k ≤ (k.factorial : ℝ) * (2 / T) ^ k * Real.exp (T / 2 * t ^ 2) := by
      have hfac : (0 : ℝ) < k.factorial := by positivity
      have h1' : (T / 2) ^ k * t ^ (2 * k) ≤ (k.factorial : ℝ) * Real.exp (T / 2 * t ^ 2) := by
        rw [div_le_iff₀ hfac] at hpow
        have heq : (T / 2 * t ^ 2) ^ k = (T / 2) ^ k * t ^ (2 * k) := by
          rw [mul_pow, ← pow_mul]
        rw [heq] at hpow
        exact hpow.trans_eq (mul_comm _ _)
      have h2' : (T / 2) ^ k * t ^ k ≤ (k.factorial : ℝ) * Real.exp (T / 2 * t ^ 2) :=
        (mul_le_mul_of_nonneg_left htk (by positivity)).trans h1'
      have hinv : (2 / T) ^ k * (T / 2) ^ k = 1 := by
        rw [← mul_pow]
        have : (2 / T) * (T / 2) = 1 := by field_simp
        rw [this, one_pow]
      calc t ^ k = (2 / T) ^ k * ((T / 2) ^ k * t ^ k) := by rw [← mul_assoc, hinv, one_mul]
        _ ≤ (2 / T) ^ k * ((k.factorial : ℝ) * Real.exp (T / 2 * t ^ 2)) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = (k.factorial : ℝ) * (2 / T) ^ k * Real.exp (T / 2 * t ^ 2) := by ring
    rw [Real.norm_of_nonneg (by positivity)]
    calc t ^ k * Real.exp (-T * t ^ 2)
        ≤ ((k.factorial : ℝ) * (2 / T) ^ k * Real.exp (T / 2 * t ^ 2)) * Real.exp (-T * t ^ 2) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)
      _ = (k.factorial : ℝ) * (2 / T) ^ k * (Real.exp (T / 2 * t ^ 2) * Real.exp (-T * t ^ 2)) := by ring
      _ = (k.factorial : ℝ) * (2 / T) ^ k * Real.exp (-(T / 2) * t ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact h1.union h2

private theorem tendsto_pow_exp_sq_zero (k : ℕ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-T * t ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => t ^ (2 * k) * Real.exp (-T * t ^ 2)) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Tendsto.const_mul_atTop hT (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)))
    have hscaled : Tendsto (fun t : ℝ => (1 / T ^ k) * ((T * t ^ 2) ^ k * Real.exp (-(T * t ^ 2))))
        atTop (𝓝 ((1 / T ^ k) * 0)) := hcomp.const_mul _
    rw [mul_zero] at hscaled
    refine hscaled.congr fun t => ?_
    rw [mul_pow, ← pow_mul, neg_mul]
    field_simp
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  have htk : t ^ k ≤ t ^ (2 * k) := by
    have : t ^ k ≤ (t ^ 2) ^ k := pow_le_pow_left₀ (by linarith) (by nlinarith) k
    simpa [pow_mul] using this
  exact mul_le_mul_of_nonneg_right htk (Real.exp_nonneg _)

private theorem boysInf_zero {T : ℝ} : boysInf 0 T = Real.sqrt (Real.pi / T) / 2 := by
  simpa [boysInf] using integral_gaussian_Ioi T

private theorem boysInf_succ (m : ℕ) {T : ℝ} (hT : 0 < T) :
    boysInf (m + 1) T = ((2 * m + 1 : ℝ) / (2 * T)) * boysInf m T := by
  let g : ℝ → ℝ := fun t => -(1 / (2 * T)) * (t ^ (2 * m + 1) * Real.exp (-T * t ^ 2))
  let g' : ℝ → ℝ := fun t =>
    t ^ (2 * (m + 1)) * Real.exp (-T * t ^ 2) -
    ((2 * m + 1 : ℝ) / (2 * T)) * (t ^ (2 * m) * Real.exp (-T * t ^ 2))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * m + 1)) ((2 * m + 1 : ℕ) * t ^ (2 * m)) t :=
      hasDerivAt_pow (2 * m + 1) t
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-T * x ^ 2))
        (Real.exp (-T * t ^ 2) * (-T * (2 * t))) t := by
      have hsq : HasDerivAt (fun x : ℝ => -T * x ^ 2) (-T * (2 * t)) t := by
        simpa [mul_comm, mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (-T))
      exact hsq.exp
    have hprod := (h1.mul h2).const_mul (-(1 / (2 * T)))
    refine hprod.congr_deriv ?_
    dsimp only [g']
    push_cast
    have hpow : t ^ (2 * (m + 1)) = t ^ (2 * m + 1) * t := by ring
    rw [hpow]
    field_simp
    ring
  have hint : IntegrableOn g' (Ioi 0) volume :=
    (integrableOn_pow_exp_Ioi (2 * (m + 1)) hT).sub
      ((integrableOn_pow_exp_Ioi (2 * m) hT).const_mul _)
  have htend : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_pow_exp_sq_zero (2 * m + 1) hT).const_mul (-(1 / (2 * T)))
    simpa [g] using h
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have hsub : ∫ t in Ioi (0 : ℝ), g' t =
      boysInf (m + 1) T - ((2 * m + 1 : ℝ) / (2 * T)) * boysInf m T := by
    dsimp only [g', boysInf]
    rw [integral_sub (integrableOn_pow_exp_Ioi (2 * (m + 1)) hT)
        ((integrableOn_pow_exp_Ioi (2 * m) hT).const_mul _), integral_const_mul]
  linarith

private theorem boysInf_closed (m : ℕ) {T : ℝ} (hT : 0 < T) :
    boysInf m T = (oddDoubleFact m : ℝ) / (2 ^ (m + 1) : ℝ) * Real.sqrt (Real.pi / T ^ (2 * m + 1)) := by
  induction m with
  | zero =>
    rw [boysInf_zero, oddDoubleFact]
    simp only [Nat.cast_one, zero_add, pow_one, mul_zero]
    ring
  | succ m ih =>
    rw [boysInf_succ m hT, ih, oddDoubleFact]
    have hsq : Real.sqrt (Real.pi / T ^ (2 * (m + 1) + 1)) =
        Real.sqrt (Real.pi / T ^ (2 * m + 1)) / T := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, ← div_div,
        Real.sqrt_div' _ (sq_nonneg T), Real.sqrt_sq hT.le]
    rw [hsq]
    push_cast
    rw [pow_succ]
    ring

theorem boysF_asymptotic_bound (m : ℕ) (hm : m ≤ 4) {T : ℝ} (hT : 52 ≤ T) :
    |boysF m T - (oddDoubleFact m : ℝ) / (2 ^ (m + 1) : ℝ) * Real.sqrt (Real.pi / T ^ (2 * m + 1))| ≤
      1 / (D : ℝ) := by
  have hTpos : 0 < T := by linarith
  have hTm : (0 : ℝ) < T - m := by
    have : (m : ℝ) ≤ 4 := by exact_mod_cast hm
    linarith
  have hsplit : boysInf m T = boysF m T + ∫ t in Ioi (1 : ℝ), t ^ (2 * m) * Real.exp (-T * t ^ 2) := by
    have hu : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Ioc_disjoint_Ioi_same
    have hint1 : IntegrableOn (fun t : ℝ => t ^ (2 * m) * Real.exp (-T * t ^ 2)) (Ioc 0 1) volume :=
      (integrableOn_pow_exp_Ioi (2 * m) hTpos).mono_set (Ioc_subset_Ioi_self)
    have hint2 : IntegrableOn (fun t : ℝ => t ^ (2 * m) * Real.exp (-T * t ^ 2)) (Ioi 1) volume :=
      (integrableOn_pow_exp_Ioi (2 * m) hTpos).mono_set (Ioi_subset_Ioi zero_le_one)
    rw [boysInf, hu, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    congr 1
    rw [boysF, moment, intervalIntegral.integral_of_le zero_le_one]
  rw [← boysInf_closed m hTpos, hsplit, sub_add_cancel_left, abs_neg]
  have htail_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), t ^ (2 * m) * Real.exp (-T * t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ =>
      mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_nonneg _)
  rw [abs_of_nonneg htail_nn]
  -- Bound the tail by ∫_{1}^∞ t * exp(-m) * exp(-(T-m)*t^2) dt = exp(-T) / (2*(T-m)) ≤ exp(-T) ≤ 1/D
  let fdom : ℝ → ℝ := fun t => Real.exp (-(m : ℝ)) * (t * Real.exp (-(T - m) * t ^ 2))
  let Fdom : ℝ → ℝ := fun t => -(Real.exp (-(m : ℝ)) / (2 * (T - m))) * Real.exp (-(T - m) * t ^ 2)
  have hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt Fdom (fdom t) t := by
    intro t _
    have hsq : HasDerivAt (fun x : ℝ => -(T - m) * x ^ 2) (-(T - m) * (2 * t)) t := by
      simpa [mul_comm, mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (-(T - m)))
    refine (hsq.exp.const_mul (-(Real.exp (-(m : ℝ)) / (2 * (T - m))))).congr_deriv ?_
    dsimp only [fdom]
    field_simp [hTm.ne']
  have hdom_int : IntegrableOn fdom (Ioi (1 : ℝ)) volume := by
    unfold IntegrableOn
    simpa [fdom, pow_one] using
      ((integrableOn_pow_exp_Ioi 1 hTm).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul
        (Real.exp (-(m : ℝ)))
  have hdom_tend : Tendsto Fdom atTop (𝓝 0) := by
    have h := (tendsto_pow_exp_sq_zero 0 hTm).const_mul (-(Real.exp (-(m : ℝ)) / (2 * (T - m))))
    simpa [Fdom] using h
  have hdom_eq : ∫ t in Ioi (1 : ℝ), fdom t = Real.exp (-T) / (2 * (T - m)) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hdom_int hdom_tend]
    dsimp only [Fdom]
    have hexp : Real.exp (-(m : ℝ)) * Real.exp (-(T - m) * 1 ^ 2) = Real.exp (-T) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [zero_sub, neg_mul, neg_neg, div_mul_eq_mul_div, hexp]
  have hle_dom : ∫ t in Ioi (1 : ℝ), t ^ (2 * m) * Real.exp (-T * t ^ 2) ≤
      ∫ t in Ioi (1 : ℝ), fdom t := by
    refine setIntegral_mono_on
      ((integrableOn_pow_exp_Ioi (2 * m) hTpos).mono_set (Ioi_subset_Ioi zero_le_one))
      hdom_int measurableSet_Ioi fun t ht => ?_
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have hu : t ^ 2 ≤ Real.exp (t ^ 2 - 1) := by
      have := Real.add_one_le_exp (t ^ 2 - 1)
      linarith
    have hum : t ^ (2 * m) ≤ Real.exp ((m : ℝ) * (t ^ 2 - 1)) := by
      calc t ^ (2 * m) = (t ^ 2) ^ m := pow_mul t 2 m
        _ ≤ (Real.exp (t ^ 2 - 1)) ^ m := pow_le_pow_left₀ (sq_nonneg t) hu m
        _ = Real.exp ((m : ℝ) * (t ^ 2 - 1)) := (Real.exp_nat_mul (t ^ 2 - 1) m).symm
    have ht_mul : t ^ (2 * m) * Real.exp (-T * t ^ 2) ≤ t * (t ^ (2 * m) * Real.exp (-T * t ^ 2)) :=
      le_mul_of_one_le_left (by positivity) ht1
    refine ht_mul.trans ?_
    dsimp only [fdom]
    have hprod : Real.exp ((m : ℝ) * (t ^ 2 - 1)) * Real.exp (-T * t ^ 2) =
        Real.exp (-(m : ℝ)) * Real.exp (-(T - m) * t ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc t * (t ^ (2 * m) * Real.exp (-T * t ^ 2))
        ≤ t * (Real.exp ((m : ℝ) * (t ^ 2 - 1)) * Real.exp (-T * t ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hum (Real.exp_nonneg _)) (by linarith)
      _ = Real.exp (-(m : ℝ)) * (t * Real.exp (-(T - m) * t ^ 2)) := by rw [hprod]; ring
  have hden : (1 : ℝ) ≤ 2 * (T - m) := by
    have : (m : ℝ) ≤ 4 := by exact_mod_cast hm
    linarith
  exact hle_dom.trans (hdom_eq.trans_le ((div_le_self (Real.exp_nonneg _) hden).trans (exp_neg_le_inv_D hT)))

end

-- ============================================================================
-- 3. N2 Packed Taylor Model Helpers (invTM, sqrtTM, invRootTM, Grid, auxC)
-- ============================================================================

namespace N2TM
noncomputable section

def safeHalf (p : TM) : Bool :=
  let q := (p.sub (TM.rat 2)).tighten
  q.ok && decide (2 * (q.m + q.e) ≤ 3 * D)

theorem safeHalf_lower {p : TM} {x y : ℝ} (hx : |x| ≤ 1) (hp : p.Mem x y)
    (hs : safeHalf p = true) : (1 : ℝ) / 2 ≤ y := by
  obtain ⟨ho, hm⟩ := Bool.and_eq_true_iff.mp hs
  have hb := TM.bound hx (TM.mem_tighten (TM.mem_sub hp (TM.mem_rat 2 x))) ho
  push_cast at hb
  have h : (2 : ℝ) * (((p.sub (TM.rat 2)).tighten.m : ℝ) + (p.sub (TM.rat 2)).tighten.e) ≤ 3 * D := by
    exact_mod_cast of_decide_eq_true hm
  have hD : (0 : ℝ) < D := by norm_num [D]
  have habs : |(y - 2) * D| ≤ (3 / 2 : ℝ) * D := by linarith only [hb, h]
  rw [abs_mul, abs_of_pos hD] at habs
  have h2 : |y - 2| ≤ 3 / 2 := le_of_mul_le_mul_right habs hD
  linarith [(abs_le.mp h2).1]

/-- Reciprocal TM for `1 ≤ y` (used for `1/R` on `[1.898, 2.502]`). -/
def invTM1 (p : TM) (l : List ℤ) : TM :=
  let q := TM.row l
  let r := (TM.rat 1).sub (p.mul q)
  { q with e := r.rad, ok := r.tighten.ok }

theorem invTM1_sound {x y : ℝ} {p : TM} {l : List ℤ}
    (hx : |x| ≤ 1) (hp : p.Mem x y) (hy : 1 ≤ y) :
    (invTM1 p l).Mem x y⁻¹ := by
  intro h
  let q := TM.row l
  let u := TM.value x l / D
  have hr := TM.rad_bound hx (TM.mem_sub (TM.mem_rat 1 x) (TM.mem_mul hx hp (TM.mem_row x l))) h
  rw [Rat.cast_one] at hr
  have hy' : 0 < y := by linarith
  have hd : u * D = TM.value x l := div_mul_cancel₀ _ (by norm_num [D])
  have hmul : |y⁻¹ - u| * D ≤ |1 - y * u| * D := by
    have h1 : |y⁻¹ - u| ≤ |y * (y⁻¹ - u)| := by
      rw [abs_mul, abs_of_pos hy']
      exact le_mul_of_one_le_left (abs_nonneg _) hy
    rw [mul_sub, mul_inv_cancel₀ hy'.ne'] at h1
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine ⟨_, TM.rep_row x l, ?_⟩
  change |y⁻¹ * D - TM.value x l| ≤ ((TM.rat 1 |>.sub (p.mul q)).rad : ℝ)
  rw [← hd, ← sub_mul]
  have hDpos : (0 : ℝ) < D := by norm_num [D]
  rw [abs_mul, abs_of_pos hDpos] at hr ⊢
  exact hmul.trans hr

/-- Reciprocal TM for `1/2 ≤ y` (used for Cholesky pivots `d_0, d_1`). -/
def invTM (p : TM) (l : List ℤ) : TM :=
  let q := TM.row l
  let r := (TM.rat 1).sub (p.mul q)
  { q with e := 2 * r.rad, ok := r.tighten.ok }

theorem invTM_sound {x y : ℝ} {p : TM} {l : List ℤ}
    (hx : |x| ≤ 1) (hp : p.Mem x y) (hy : (1 : ℝ) / 2 ≤ y) :
    (invTM p l).Mem x y⁻¹ := by
  intro h
  let q := TM.row l
  let u := TM.value x l / D
  have hr := TM.rad_bound hx (TM.mem_sub (TM.mem_rat 1 x) (TM.mem_mul hx hp (TM.mem_row x l))) h
  rw [Rat.cast_one] at hr
  have hy' : 0 < y := by linarith
  have hd : u * D = TM.value x l := div_mul_cancel₀ _ (by norm_num [D])
  have hmul : |y⁻¹ - u| ≤ 2 * |1 - y * u| := by
    have h1 : (1 / 2 : ℝ) * |y⁻¹ - u| ≤ |y * (y⁻¹ - u)| := by
      rw [abs_mul, abs_of_pos hy']
      exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    rw [mul_sub, mul_inv_cancel₀ hy'.ne'] at h1
    linarith
  refine ⟨_, TM.rep_row x l, ?_⟩
  change |y⁻¹ * D - TM.value x l| ≤ ((2 * (TM.rat 1 |>.sub (p.mul q)).rad : ℤ) : ℝ)
  rw [← hd, ← sub_mul, Int.cast_mul, Int.cast_ofNat]
  have hDpos : (0 : ℝ) < D := by norm_num [D]
  rw [abs_mul, abs_of_pos hDpos] at hr ⊢
  nlinarith only [hmul, hr, hDpos]

/-- Square-root TM for `1/2 ≤ y` (used for positive Cholesky factor `L`). -/
def sqrtTM (p : TM) (l : List ℤ) : TM :=
  let q := TM.row l
  let r := p.sub (q.mul q)
  { q with e := r.rad, ok := safeHalf q && r.tighten.ok }

theorem sqrtTM_sound {x y : ℝ} {p : TM} {l : List ℤ}
    (hx : |x| ≤ 1) (hp : p.Mem x y) (hy : (1 : ℝ) / 2 ≤ y) :
    (sqrtTM p l).Mem x (Real.sqrt y) := by
  intro h
  let q := TM.row l
  let u := TM.value x l / D
  have h' := Bool.and_eq_true_iff.mp h
  have hu : (1 : ℝ) / 2 ≤ u := safeHalf_lower hx (TM.mem_row x l) h'.1
  have hr := TM.rad_bound hx (TM.mem_sub hp (TM.mem_mul hx (TM.mem_row x l) (TM.mem_row x l))) h'.2
  have hsq_lb : (1 : ℝ) / 2 ≤ Real.sqrt y := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsum : (1 : ℝ) ≤ Real.sqrt y + u := by linarith
  have hdiff : (Real.sqrt y + u) * (Real.sqrt y - u) = y - u * u := by
    have hsy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
    nlinarith
  have habs : |Real.sqrt y - u| ≤ |y - u * u| := by
    have h1 := le_mul_of_one_le_left (abs_nonneg (Real.sqrt y - u)) hsum
    rw [← abs_of_pos (by linarith : 0 < Real.sqrt y + u), ← abs_mul, hdiff] at h1
    exact h1
  have hd : u * D = TM.value x l := div_mul_cancel₀ _ (by norm_num [D])
  refine ⟨_, TM.rep_row x l, ?_⟩
  change |Real.sqrt y * D - TM.value x l| ≤ ((p.sub (q.mul q)).rad : ℝ)
  rw [← hd, ← sub_mul]
  have hDpos : (0 : ℝ) < D := by norm_num [D]
  rw [abs_mul, abs_of_pos hDpos] at hr ⊢
  exact (mul_le_mul_of_nonneg_right habs hDpos.le).trans hr

/-- Inverse square-root TM for `1/2 ≤ y` (used for Cholesky inverse transpose `L^{-T}`). -/
def invRootTM (p : TM) (l : List ℤ) : TM :=
  let q := TM.row l
  let r := (TM.rat 1).sub ((p.mul q).mul q)
  { q with e := 4 * r.rad, ok := safeHalf q && r.tighten.ok }

theorem invRootTM_sound {x y : ℝ} {p : TM} {l : List ℤ}
    (hx : |x| ≤ 1) (hp : p.Mem x y) (hy : (1 : ℝ) / 2 ≤ y) :
    (invRootTM p l).Mem x (Real.sqrt y)⁻¹ := by
  intro h
  let q := TM.row l
  let u := TM.value x l / D
  have h' := Bool.and_eq_true_iff.mp h
  have hu : (1 : ℝ) / 2 ≤ u := safeHalf_lower hx (TM.mem_row x l) h'.1
  have hr := TM.rad_bound hx (TM.mem_sub (TM.mem_rat 1 x)
    (TM.mem_mul hx (TM.mem_mul hx hp (TM.mem_row x l)) (TM.mem_row x l))) h'.2
  rw [Rat.cast_one] at hr
  have hy' : 0 < y := by linarith
  have hi : y * (Real.sqrt y)⁻¹ * (Real.sqrt y)⁻¹ = 1 := by
    rw [mul_assoc, ← sq, inv_pow, Real.sq_sqrt hy'.le, mul_inv_cancel₀ hy'.ne']
  have hv : (1 : ℝ) / 4 ≤ y * ((Real.sqrt y)⁻¹ + u) := by
    have hh : (1 : ℝ) / 2 ≤ (Real.sqrt y)⁻¹ + u := hu.trans (le_add_of_nonneg_left (by positivity))
    exact (show (1 : ℝ) / 4 = 1 / 2 * (1 / 2) by norm_num).trans_le
      (mul_le_mul hy hh (by norm_num) hy'.le)
  have hv' := mul_le_mul_of_nonneg_right hv (abs_nonneg (((Real.sqrt y)⁻¹ - u) * D))
  rw [← abs_of_pos (show 0 < y * ((Real.sqrt y)⁻¹ + u) by linarith), ← abs_mul,
    show y * ((Real.sqrt y)⁻¹ + u) * (((Real.sqrt y)⁻¹ - u) * D) =
        (1 - y * u * u) * D by linear_combination (D : ℝ) * hi] at hv'
  have hd : u * D = TM.value x l := div_mul_cancel₀ _ (by norm_num [D])
  refine ⟨_, TM.rep_row x l, ?_⟩
  change |(Real.sqrt y)⁻¹ * D - TM.value x l| ≤ ((4 * ((TM.rat 1).sub ((p.mul q).mul q)).rad : ℤ) : ℝ)
  rw [← hd, ← sub_mul, Int.cast_mul, Int.cast_ofNat]
  change |(1 - y * u * u) * D| ≤ (((TM.rat 1).sub ((p.mul q).mul q)).rad : ℝ) at hr
  linarith only [hr, hv']

-- BEGIN INVR DATA
def invRHints : SubInt → List ℤ := ![
  [2301348188532965376000, -172713265611148492800, 12961911746645647360, -972775053110833152, 73005535174984544, -5478972912742505, 411189974932917, -30859286617773, 2315950360203, -173809140093, 13044155738, -978947360, 73468759, -5513737, 413799, -31055, 2331, -175],
  [2011229336826935771136, -131911975243333943296, 8651807575584934912, -567452455979591168, 37217920877707424, -2441039103563434, 160102223998624, -10500742119160, 688719883454, -45171576683, 2962701367, -194316870, 12744803, -835903, 54825, -3596, 236, -15]]

def invRPowTable : SubInt → Fin 5 → TM := ![
  ![
    ⟨18, -6381810378203685006247270413900282002694954521043293151215331921850637087483908728874766434673260672090527299353508209796094220106594045864697241485325237751744037468462504506746111668890730804113482161249838497344956334685622925061560192386779448378900360097791475316035233912508082020565721620354340784079152179533298843614452400257223608156645590749417963783884192909240577861776133500108833892319712107443480234303767681831357381505903375065973745078748421752426950520122336976731435737008217556181089543910759004592392168264934544602790876621790270124244428449491155706309337842572805653738929548156634204199284922029546186732831996339799037919262133532395633697519083486470616403793210159694232569162055806295151711772372250504644191335832958929979744928185166756304499679082017091150205777099683705851541758493217719759143252108782914262820706042435712428936384659383580776049105548768906112789885112761171301887521478191768579214416144143679146266674808315121613507472388521984, 2488075070005081660301, 302102, true⟩,
    ⟨18, -259065033867194161625032051544843447697971182385666025978536131716831522828121804538775456358058760578808668395123733901482412804604000157598449678097407137838710762035209773160168496312409754346011742034500926246349245626323217297972694873575478291274137693117429651338144365732200540164935795354202899853150957234297259791091191981038209229837559306015891442321648862002663350381724150550310174485608108850621936059994757437580353042031662447945803964492070190718974165182064568357809832447754873354312228830245363875524120743888232355023813403538423692261483284840448839552729651095104988839241862864984324326093013635238627672335234458684581638022381619326168170168074347274221120782895682623736339138464648875536776591524994888882588434345281202317335105957643502145465851261826125170169418948371928292927860792896679754715773441444324733718154569333508580926367819845100777475732331323330482515397174571524578526464313420782509162565806529441016500522483572227756726850864815570003, 690670749312148616208, 252283, true⟩,
    ⟨18, -2153222821605923321107829037649955147709277655400007109220922080765124720341467497547616906183570817089641988659956725473303823878992527655224403318356890043318918401135721900023594355336996321453146574551834484343918994344353125710892783878379445319300934750194430547788845269195532765188479753672621369438856176214420961426249424267413609686650285602174747908773746449554244699632042514775797596654629778724642768139507619107669370585486974452503583197059679332514002147700530739890820948744073586132705808833468322052382721888946044049882942591603903933420475571826832668150576846818753374180318065030134271821413033187595480261937249791324323610601549962296613565155067822074022632592552157195948169998442215453863007660428353650638589718286554071226875444523722745504117259004935378964538061945313452489527047702083042856953492656293426776107851197237210147084106843490205316620689866450159705477890732980842281016753952831376728548553593004019010093548227043184493265319972707531481, 191724956254808880496, 122414, true⟩,
    ⟨18, -8624925557422591661871668146237461122613621107268281503970130607514648912236516643977312454167688883716593877851297648725965995848941961499836912703082145057972109075045103642653280786802427461175438585035707317025184565231043688509457376610875843143320478520705235629177787433531168517490739201264996983768162330340021763292791214843972838652492625885495018031585547673667738705751421902141272416120397982814740931294617267485594277715698257227515809777019443884785554343608334258301127572408683858721630554669288417726945977901004696464286498764293979754742538500600902729530727856874019316139679609040527873623513397989057014246141300501870645882699101426520448938992636953387181849555951837771431107321770883512114024386722909743021767885759252446190730688245873797111989575679031046808208349272546438581694611820089295513278581957156342840052306788980288977867784450386336671260930297857211295492053816904074281569009493922392453069088032910972154260681404120429370922436260960563739, 53221392229968869069, 71550, true⟩,
    ⟨18, -21946425943348590092798041789991433779873401088000126655709728413392204326050842251086665503552745177948204862537260281815054214908927785599303561348930639295112194587838476281320928709009921336275199457847742792775188250558666770524535922914699312674973358935152938999412466541879464106018207356771986597010001070758669482019999603167099078154549231293626662718097135910012581608063634443613850629037731625974807528562434665344319859500233788702688149863555240559136790075334209920261758935963721641484416405973813581670277538991074682800470997520393260662910358542904313404204595852607166397246472256700476811537206200655652322239090824657883766711794782592146526863171687114530532907274206266561958340295449765041115304615503135361824614090057706075708379887566335433414681259306680755469556954516423464598428476947812198309823992774364645208746458101907232366746257678768472076579103369386059377322383516099733512202048405035542035780381708700156174049799448752555489832360891725100352, 14773854412211575185, 89214, true⟩],
  ![
    ⟨18, -547012318131744429106908892620024171659567530375139412961103856993022215016745234197560068808346331963518003137020136755099336286122983192873110726362767593930743902631865400302868436423091077547903176004484725334846355173484597336841522657586688751163092013010996153071191915469452734086942980262622454479379021045341017617588716683530127313787629008645475655577156750627264883957121930754688794272286976730954794856021416689147834179957791660219816067428432096419540507430868723633582394511836294581167101826561297716411679945770294953540226091216132454491880403727988319578528749619795143318134502297251477328436952822637758373160838569631488258894184127496104252266249610894358322574158369945528401032258727066588425621986456365265341775669300104196332299644447061398254150543802455640080298952956180863429096559770179520530074280784380483151332868250509636913810077885523173639749530097636885717392134050339572249904937278946086532550086331153739963484814000698921491260628271104, 2152400402401843746906, 33188, true⟩,
    ⟨18, -17504394180215821731421084563840773493106160972004461214761179506620043798263209872875493212832735093810349898783174750923084353350313253881820625608595881041832984984499166626208911267143507610297521569854547099278721965580166349646226249822037311630138495459232273353898043834953217092992693182828386029877832503233533349807670683238661469385138207568840379983020385679851135912797965875445621965265200962686113583954597819803485379581568560655631357751637686856406883235741263916262056531116249205273110264032003082745605328479289358732717734616527497848646583902004484958259766010969256531799159514008901032369987283620223951336415220568772809777226037477506249964858336829164567337399013789715735270887268360080689975582409760800462189862034242713956670127451461358896481221664357840128156784608906671890756934245684621320113987010555038977242448350335969045961040457418803520494491828076547753376576558937439802777583345382213390960135262957487068094389217708223212499710159909420, 447146481869805634796, 20785, true⟩,
    ⟨18, -111079968068619568737309632461372908458336179834844976792028168240753617364200920789686225344710892747770170848046621041608553865747589513081571336133722016409155580377522725252048623716784775887505023470441734398756784678342455844374735655987349052729962607231552383204641842142077242211993189535334880192796350248363429727399527242210661413686924927795091933527292071481461236514379857429518983664570132942844364881311188665541363019835400073247508040548876364954878429186306779208940521019431324134394904997068481523847793056823683768067781388704367257474786558182425037600006381909794224395655719365324690018204945403833839760179413171117690368438190858173603705730212665311948569170138156958070316348283465380764603958261301729137745174454599984415868363237876411331871015900024995238786109054269450796016600263066416981136457810514421285652725878483485311543344005530627860438463838211704330715486383723400094667121235434468685323678958817979709638200778005956073108741537532292962, 92891627424634024531, 7487, true⟩,
    ⟨18, -339840519511315088989818931355067017046367321037728279292543497824661902196611321244735453344719438060949184581053339028087144089437806527294643518768022370374143584952290641007285117691290394517879243031055551594788117375657717335506488393204477152175657781779689081470178622541877171206739189197858095788510173425342122210828781735636283080304606002416499537217105853082558782969537426016863956205436791586738411490501849829008593190685219760057521682742875257789952017833406464171348561631314662579839872320900396999861829772528269946033561285987569424004712513504339000665111343945142384599444845714030594679665268944294816620796174547496392923600739636260241756894253589841957391474497661414052981084619039977354024721522295271711723067388193575974629412628972434796315517364208605297052321834358134098367880729167533503445284630486372300740511233677025272201297362439829988080417501749158018349426201884818551356346539983554367541610022933922333221775286894706127172446559790931061, 19297601111640767852, 3030, true⟩,
    ⟨18, -660462672912268223703681796949417184861761836174943327209801411625483445303498484527136778765816693857031711869264138884065715210578576545356625163423920916393099138529539693034613033334897956893938802248863189660893272015571530627226713521742914075719922934379778242863409854939853337259817698171862600916799510726688776102959485833269023540000584193565505386765591398363603804274218670508578268909457020660837183944428846897083568565051271935864619958687915915104648318948989029174048691754303047215085711003814210947969782277696804175997586240576740781808276884361300127552740040329086803392892350317987276830995208474313964911754380524770900031220178308726593009392132464239533376978580709350908497284142120335482285412761737368865239358043062617546843977608644560077633789336815167611477797012437877048081583866402486438035299121050788020591976937226495056867967760298331445893512897004089976099481624451219176253394942276113189352865496106717991751198848278592373817552801321284386, 4008944820846603143, 2502, true⟩]]
-- END INVR DATA

def rTM (s : SubInt) : TM :=
  (TM.rat (subCenterQ s)).add ((TM.rat (subHalfQ s)).mul TM.var)

def r2TM (s : SubInt) : TM := (rTM s).mul (rTM s)

def invRTM (s : SubInt) : TM := invTM1 (rTM s) (invRHints s)

def invR2TM (s : SubInt) : TM :=
  let p := (invRTM s).mul (invRTM s)
  p.fit ((List.range 18).map fun i => digit (p.c / (B : ℤ) ^ i))

/-- Extract the first `k` signed radix-`B` digits of a packed polynomial. -/
def takeDigits : ℕ → ℤ → List ℤ
  | 0, _ => []
  | k + 1, c => digit c :: takeDigits k (rest c)

def fitN (k : ℕ) (p : TM) : TM := p.fit (takeDigits k p.c)

theorem fitN_sound {k : ℕ} {p : TM} {x y : ℝ} (hx : |x| ≤ 1) (hp : p.Mem x y) :
    (fitN k p).Mem x y :=
  TM.mem_fit hx hp (takeDigits k p.c)

def invRPowTM (s : SubInt) : ℕ → TM
  | 0 => invRTM s
  | k + 1 =>
    let r2 := fitN 18 ((invRTM s).mul (invRTM s))
    fitN 18 ((invRPowTM s k).mul r2)

private def eqTM (a b : TM) : Bool :=
  decide (a.n = b.n ∧ a.c = b.c ∧ a.m = b.m ∧ a.e = b.e ∧ a.ok = b.ok)

private theorem eqTM_eq {a b : TM} (h : eqTM a b = true) : a = b := by
  cases a; cases b
  simp only [eqTM, decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem invRPowTable_ok :
    ∀ s : SubInt, ∀ k : Fin 5, eqTM (invRPowTM s k.val) (invRPowTable s k) = true := by
  decide +kernel

theorem invRPowTable_eq (s : SubInt) (k : Fin 5) : invRPowTM s k.val = invRPowTable s k :=
  eqTM_eq (invRPowTable_ok s k)

theorem rTM_sound (s : SubInt) {R : ℝ} (hR : R ∈ subNeighborhood s) :
    (rTM s).Mem (coordSub s R) R := by
  have hp := TM.mem_add (TM.mem_rat (subCenterQ s) (coordSub s R))
    (TM.mem_mul (coordSub_bound hR) (TM.mem_rat (subHalfQ s) (coordSub s R)) (TM.mem_var _))
  convert! hp using 1
  have hpos : (subHalfQ s : ℝ) ≠ 0 := by
    fin_cases s <;> norm_num [subHalfQ]
  unfold coordSub
  field_simp [hpos]
  ring

theorem r2TM_sound (s : SubInt) {R : ℝ} (hR : R ∈ subNeighborhood s) :
    (r2TM s).Mem (coordSub s R) (R ^ 2) := by
  unfold r2TM
  simpa [sq] using TM.mem_mul (coordSub_bound hR) (rTM_sound s hR) (rTM_sound s hR)

theorem invRTM_sound (s : SubInt) {R : ℝ} (hR : R ∈ subNeighborhood s) :
    (invRTM s).Mem (coordSub s R) R⁻¹ :=
  invTM1_sound (coordSub_bound hR) (rTM_sound s hR) (one_lt_R hR).le

theorem invRPowTM_sound (s : SubInt) (m : ℕ) {R : ℝ} (hR : R ∈ subNeighborhood s) :
    (invRPowTM s m).Mem (coordSub s R) (R ^ (2 * m + 1))⁻¹ := by
  induction m with
  | zero => simpa [invRPowTM] using invRTM_sound s hR
  | succ m ih =>
    have hr2 : (fitN 18 ((invRTM s).mul (invRTM s))).Mem (coordSub s R) (R⁻¹ * R⁻¹) :=
      fitN_sound (coordSub_bound hR)
        (TM.mem_mul (coordSub_bound hR) (invRTM_sound s hR) (invRTM_sound s hR))
    have hmul := fitN_sound (k := 18) (coordSub_bound hR)
      (TM.mem_mul (coordSub_bound hR) ih hr2)
    convert! hmul using 1
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, sq, mul_inv, mul_inv]

/-- 9-point integer anchor grid for `0 < T < 52` (`t = floor(p_mid) < 61`). -/
def anchorPair : Fin 9 → ℕ × ℕ :=
  ![(2, 2), (4, 3), (7, 4), (11, 5), (15, 6), (21, 8), (29, 10), (40, 13), (54, 17)]

def anchorIdx (n : ℕ) : Fin 9 :=
  if n < 3 then 0 else
  if n < 5 then 1 else
  if n < 8 then 2 else
  if n < 12 then 3 else
  if n < 17 then 4 else
  if n < 24 then 5 else
  if n < 33 then 6 else
  if n < 45 then 7 else 8

def modeOf : Fin 6 → Option ℕ := ![none, some 0, some 1, some 2, some 3, some 4]

def modeIdx : Option ℕ → Fin 6
  | none => 0
  | some 0 => 1
  | some 1 => 2
  | some 2 => 3
  | some 3 => 4
  | some _ => 5

theorem modeOf_modeIdx (m : Option ℕ) (hm : match m with | none => True | some k => k ≤ 4) :
    modeOf (modeIdx m) = m := by
  cases m with
  | none => rfl
  | some k =>
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

-- BEGIN ANCHOR DATA
def anchorCoeffs : Fin 6 → Fin 9 → List ℤ := ![
  ![
    [639102805506249932726, 1278205611012499865453, 1278205611012499865453, 852137074008333243635, 426068537004166621817, 170427414801666648727, 56809138267222216242, 16231182362063490354, 4057795590515872588, 901732353447971686, 180346470689594337, 32790267398108061, 5465044566351343, 840776087130975, 120110869590139, 16014782612018, 2001847826502, 235511509000, 26167945444, 2754520573, 275452057, 26233529],
    [86493159200502128122, 259479477601506384366, 389219216402259576549, 389219216402259576549, 291914412301694682412, 175148647381016809447, 87574323690508404723, 37531853010217887738, 14074444878831707902, 4691481626277235967, 1407444487883170790, 383848496695410215, 95962124173852553, 22145105578581358, 4745379766838862, 949075953367772, 177951741256457, 31403248457021, 5233874742836, 826401275184, 123960191277, 17708598753, 2414808920, 314975076, 39371884, 4724626, 545149, 60572, 6489, 671],
    [4306240830467939671, 17224963321871758684, 34449926643743517369, 45933235524991356492, 45933235524991356492, 36746588419993085194, 24497725613328723462, 13998700350473556264, 6999350175236778132, 3110822300105234725, 1244328920042093890, 452483243651670505, 150827747883890168, 46408537810427744, 13259582231550784, 3535888595080209, 883972148770052, 207993446769424, 46220765948760, 9730687568160, 1946137513632, 370692859739, 67398701770, 11721513351, 1953585558, 312573689, 48088259, 7124186, 1017740, 140378],
    [78871552018773568, 394357760093867841, 985894400234669602, 1643157333724449338, 2053946667155561672, 2053946667155561672, 1711622222629634727, 1222587301878310519, 764117063673944074, 424509479818857819, 212254739909428909, 96479427231558595, 40199761346482748, 15461446671724133, 5521945239901476, 1840648413300492, 575202629156403, 169177243869530, 46993678852647, 12366757592801, 3091689398200, 736116523381, 167299209859, 36369393447, 7576956968, 1515391393, 291421421, 53966929, 9636951, 1661543],
    [1444582865369870, 8667497192219220, 26002491576657660, 52004983153315320, 78007474729972980, 93608969675967576, 93608969675967576, 80236259722257922, 60177194791693442, 40118129861128961, 24070877916677376, 13129569772733114, 6564784886366557, 3029900716784564, 1298528878621956, 519411551448782, 194779331793293, 68745646515280, 22915215505093, 7236383843713, 2170915153114, 620261472318, 169162219723, 44129274710, 11032318677, 2647756482, 611020726, 135782383, 29096225, 6019908],
    [3580762921910, 28646103375283, 114584413501135, 305558436003028, 611116872006057, 977786995209691, 1303715993612921, 1489961135557624, 1489961135557624, 1324409898273444, 1059527918618755, 770565758995458, 513710505996972, 316129542151982, 180645452658275, 96344241417747, 48172120708873, 22669233274764, 10075214788784, 4242195700540, 1696878280216, 646429821034, 235065389467, 81761874597, 27253958199, 8721266623, 2683466653, 795101230, 227171780, 62668077],
    [1201212139, 12012121396, 60060606983, 200202023279, 500505058199, 1001010116399, 1668350193999, 2383357419999, 2979196774999, 3310218638888, 3310218638888, 3009289671717, 2507741393097, 1929031840844, 1377879886317, 918586590878, 574116619298, 337715658411, 187619810228, 98747268541, 49373634270, 23511254414, 10686933824, 4646492967, 1936038736, 774415494, 297852113, 110315597, 39398427, 13585664],
    [20062, 260809, 1695263, 7346140, 23874955, 62074885, 134495585, 249777515, 405888462, 586283334, 762168335, 900744396, 975806429, 975806429, 906105970, 785291840, 638049620, 487920298, 352386882, 241106814, 156719429, 97016789, 57328102, 32402840, 17551538, 9126800, 4563400, 2197192, 1020125, 457297],
    [0, 0, 2, 13, 58, 197, 559, 1358, 2886, 5451, 9267, 14323, 20291, 26534, 32220, 36516, 38799, 38799, 36643, 32786, 27868, 22560, 17432, 12885, 9126, 6206, 4057, 2555, 1551, 909]],
  ![
    [2824655208986700287664, 1092776201740225177468, 500030748552043916738, 203658021957953286372, 71683634962167470121, 21908417765534060927, 5880431718267335123, 1402605290732367168, 300493562432626073, 58366387268820592, 10361450232980978, 1692908372863918, 256109382406752, 36064999762210, 4749246658882, 587242783914, 68429490291, 7538980974, 787578475, 78222582, 7404003, 669335],
    [2082755797449751213097, 748598489343468406865, 372434248205418531793, 184119003078104135302, 84338794232294003490, 35035105184171351175, 13139844352804253342, 4459481405140011896, 1376267253135107376, 388420767686046562, 100819235990911827, 24196345497476508, 5395857804579671, 1123105411749208, 219073407285194, 40193726110794, 6959286470317, 1140545123470, 177413143009, 26258122667, 3706228291, 499913726, 64562922, 7997651, 951789, 108987, 12024, 1279, 131, 13],
    [1581525532210560698171, 450634083251455073857, 190668183776070494698, 87513427832057995821, 40475768521386758161, 18191353209570826683, 7778966518346952777, 3127707719395169903, 1175604122873356867, 412251425828898051, 134912994018395092, 41268674138810469, 11826101465261197, 3182962390058016, 806764218798749, 193077716449770, 43741439551119, 9403283301124, 1922562996347, 374647592723, 69722407829, 12414710304, 2118697186, 347113933, 54676684, 8292251, 1212429, 171116, 23339, 3079],
    [1261848168801585813895, 286765749374901600074, 97716237541433060497, 36939037371737169158, 14598301378888394020, 5878671170129090205, 2371645310767592067, 945446974589255264, 368156741959105637, 138751200748253832, 50267348509044659, 17424784685547705, 5763079934394670, 1816035612122098, 544992124278774, 155800399457318, 42459715481198, 11042352696833, 2743751269187, 652214331426, 148518196964, 32441089581, 6806305047, 1373364795, 266844241, 49985553, 9037341, 1578768, 266763, 43641],
    [1080585113348791903867, 216116733753185306799, 64834153376236370117, 21609650959307012861, 7560777586599788735, 2718759632186725025, 993758232812600256, 366435658768223878, 135407465545027506, 49816660432750537, 18127968367222624, 6483935596272686, 2266682482358977, 770804264193967, 254025920235036, 80909637442588, 24859840115893, 7359945788602, 2098360623175, 576043447919, 152293106251, 38791449554, 9525189622, 2256272289, 515962690, 113998825, 24355258, 5035614, 1008403, 195743],
    [913261145516781782665, 173954503225908354429, 49701283907773494095, 15778178092346283767, 5259378147047046826, 1803192084059101538, 629655083735076419, 222699656396255252, 79500116304958837, 28571682879338467, 10315001234460141, 3732562736018081, 1350450431260641, 487143593780499, 174649625713217, 62021507213016, 21741934311735, 7499290886032, 2537629076575, 840271288666, 271698900547, 85648767729, 26289759232, 7850714500, 2279537356, 643378074, 176490953, 47058581, 12198100, 3074679],
    [777151392549773162083, 133991619404926198266, 34653005017479868396, 9957760059042456034, 3004496560909274524, 932429949919945259, 294733576095094294, 94372778839557434, 30508390069740118, 9935625517026954, 3254716803532297, 1071249884883061, 353961753773544, 117328065025802, 38989269998224, 12980585632898, 4326288448588, 1442123754402, 480235783004, 159538150280, 52786556831, 17363507354, 5667081205, 1831572117, 585038768, 184350764, 57211362, 17460728, 5234140, 1539522],
    [661720566427408525952, 107529592044453882207, 26210338060835612597, 7098633224809553251, 2018673823304918268, 590462093315912657, 175908498632017784, 53086671905468862, 16174845341123938, 4964778909877556, 1532875478897591, 475539767989606, 148110811374182, 46284616356851, 14505256835510, 4557058373008, 1434753371506, 452574192449, 142996468472, 45247842306, 14335951038, 4547038423, 1443484806, 458528992, 145697905, 46290697, 14698117, 4660962, 1475010, 465397],
    [569518385248064879701, 89646412492750953286, 21166514060788419525, 5552943503601900184, 1529630270668116022, 433395243355966204, 125069306338835921, 36561265477358107, 10790651269359136, 3208331498811462, 959528772329638, 288343242189834, 86992444209862, 26333182898038, 7994001950892, 2432742568667, 741930169599, 226700884796, 69386330140, 21269006352, 6528403080, 2006303559, 617259056, 190097778, 58598729, 18078735, 5581965, 1724719, 533257, 164974]],
  ![
    [546388100870112588734, 500030748552043916738, 305487032936929929559, 143367269924334940243, 54771044413835152319, 17641295154802005369, 4909118517563285089, 1201974249730504293, 262648742709692664, 51807251164904890, 9310996050751551, 1536656294440515, 234422498454367, 33244726612176, 4404320879361, 547435922335, 64081338283, 7088206276, 743114534, 74040037, 7028023, 636975],
    [249532829781156135621, 248289498803612354528, 184119003078104135302, 112451725643058671320, 58391841973618918625, 26279688705608506684, 10405456611993361091, 3670046008360286337, 1165262303058139687, 336064119969706090, 88719933490747197, 21583431218318684, 4866790117579903, 1022342567330908, 200968630553972, 37116194508357, 6463089033000, 1064478858056, 166301443563, 24708188608, 3499396082, 473461433, 61315325, 7614315, 908225, 104213, 11519, 1228, 126, 12],
    [112658520812863768464, 95334091888035247349, 65635070874043496865, 40475768521386758161, 22739191511963533354, 11668449777520429165, 5473488508941547331, 2351208245746713735, 927565708115020615, 337282485045987732, 113488853881728789, 35478304395783591, 10344627767688554, 2823674765795622, 724041436686638, 174965758204476, 39963954029777, 8651533483565, 1779576065436, 348612039146, 65177229097, 11652834524, 1995905115, 328060107, 51826570, 7880794, 1155037, 163373, 22327, 2951],
    [57353149874980320014, 39086495016573224199, 22163422423042301494, 11678641103110715216, 5878671170129090205, 2845974372921110481, 1323625764424957370, 589050787134569020, 249752161346856898, 100534697018089318, 38334526308204951, 13831391842547210, 4721692591517455, 1525977947980569, 467401198371954, 135871089539834, 37543999169233, 9877504569074, 2478414459422, 594072787856, 136252576242, 29947742210, 6317478058, 1280852360, 249927767, 46994174, 8525348, 1493878, 253117, 41512],
    [36019455625530884466, 21611384458745456705, 10804825479653506430, 5040518391066525823, 2265633026822270854, 993758232812600256, 427508268562927858, 180543287393370008, 74724990649125805, 30213280612037708, 11887215259833258, 4533364964717955, 1670075905753596, 592727147215085, 202274093606470, 66292906975714, 20853179734372, 6295081869526, 1824137585079, 507643687505, 135770073440, 34925695283, 8649043776, 2063850763, 474995105, 105539453, 22660265, 4705880, 946091, 184297],
    [21744312903238544303, 12425320976943373523, 5916816784629856412, 2629689073523523413, 1126995052536938461, 472241312801307314, 194862199346723346, 79500116304958837, 32143143239255776, 12893751543075177, 5132273762024862, 2025675646890962, 791608339893311, 305636844998130, 116290326024405, 43483868623470, 15935993132818, 5709665422294, 1995644310583, 679247251368, 224828015290, 72296837889, 22570804190, 6838612070, 2010556482, 573595599, 158822711, 42693350, 11145712, 2827095],
    [13399161940492619826, 6930601003495973679, 2987328017712736810, 1201798624363709809, 466214974959972629, 176840145657056576, 66060945187690203, 24406712055792095, 8942062965324258, 3254716803532297, 1178374873371368, 424754104528253, 152526484533543, 54584977997514, 19470878449348, 6922061517741, 2451610382484, 864424409408, 303122485533, 105573113662, 36463365444, 12467578652, 4212615869, 1404093043, 460876912, 148749543, 47143967, 14655594, 4464613, 1331829],
    [8271507080342606323, 4032359701667017322, 1638146128802204596, 621130407170744082, 227100805121504868, 81188537830162054, 28585131026021695, 9953750979153192, 3437154629915231, 1179134983767377, 402379803683513, 136717672037707, 46284616356851, 15621045822857, 5258144276547, 1765850303392, 591827790126, 197995110192, 66131461832, 22055309289, 7345215914, 2442820442, 811243602, 268980747, 89020572, 29396234, 9680460, 3176946, 1038193, 337514],
    [5273318381926526663, 2490178124798637591, 979931206517982385, 359913004863086122, 127469189222343001, 44142108119589148, 15054638725970985, 5077953538521946, 1698528440547244, 564428689605669, 186575039064010, 61406431206961, 20137139863206, 6583295724264, 2146537560589, 698287218446, 226700884796, 73467878972, 23771242394, 7680474212, 2478374985, 798805838, 257191112, 82727617, 26586375, 8537123, 2739260, 878305, 281426, 90116]],
  ![
    [250015374276021958369, 305487032936929929559, 215050904886502410365, 109542088827670304639, 44103237887005013424, 14727355552689855269, 4206909874056765026, 1050594970838770657, 233132630242072008, 46554980253757755, 8451609619422834, 1406534990726205, 216090722979145, 30830246155533, 4105769417519, 512650706267, 60249753354, 6688030811, 703380351, 70280236, 6688239, 607588],
    [82763166267870784842, 122746002052069423534, 112451725643058671320, 77855789298158558166, 43799481176014177808, 20810913223986722182, 8563440686174001455, 3107366141488372500, 1008192359909118270, 295733111635823990, 79139247800501843, 19467160470319612, 4430151125100603, 937853609251873, 185580972541787, 34469808176002, 6032046862320, 997808661383, 156485194519, 23329307219, 3314230036, 449645720, 58376422, 7265800, 868449, 99838, 11055, 1180, 121, 12],
    [23833522972008811837, 32817535437021748432, 30356826391040068620, 22739191511963533354, 14585562221900536457, 8210232763412320997, 4114614430056749036, 1855131416230041230, 758885591353472397, 283722134704321974, 97565337088404877, 31033883303065663, 9176942988835771, 2534145028403235, 656121593266786, 159855816119108, 36769017305153, 8008092294464, 1655907185947, 325886145489, 61177381255, 10977478134, 1886345617, 310959422, 49254966, 7507744, 1102772, 156293, 21399, 2833],
    [7817299003314644839, 8865368969216920597, 7007184661866429130, 4702936936103272164, 2845974372921110481, 1588350917309948844, 824671101988396628, 399603458154971037, 180962454632560772, 76669052616409902, 30429062053603862, 11332062219641893, 3967542664749479, 1308723355441471, 407613268619504, 120140797341548, 33583515534853, 8922292053919, 2257476593855, 545010304969, 125780517282, 27796903457, 5891920858, 1199653282, 234970871, 44331810, 8066942, 1417460, 240772, 39578],
    [3601897409790909450, 3601608493217835476, 2520259195533262911, 1510422017881513903, 828131860677166880, 427508268562927858, 210633835292265010, 99633320865501074, 45319920918056562, 19812025433055430, 8311169101982918, 3340151811507192, 1284242152299351, 471972885081763, 165732267439287, 55608479291660, 17836065296991, 5472412755239, 1607538343767, 452566911467, 122239933493, 31713160515, 7911427926, 1899980423, 439747723, 98194485, 21176463, 4415093, 890772, 174075],
    [1553165122117921690, 1479204196157464103, 986133402571321279, 563497526268469230, 295150820500817071, 146146649510042509, 69562601766838982, 32143143239255776, 14505470485959574, 6415342202531078, 2785304014475073, 1187412509839966, 496659873121962, 203508070542709, 81532253669007, 31871986265637, 12133039022375, 4490199698812, 1613212221999, 562070038227, 189779199459, 62069711523, 19661009701, 6031669448, 1792486248, 516173813, 144090059, 39009994, 10248220, 2613922],
    [693060100349597367, 597465603542547362, 360539587309112942, 186485989983989051, 88420072828528288, 39636567112614122, 17084698439054466, 7153650372259407, 2929245123179067, 1178374873371368, 467229514981078, 183031781440252, 70960471396768, 27259229829087, 10383092276611, 3922576611975, 1469521495994, 545620473960, 200588915958, 72926730889, 26181915170, 9267754912, 3229414000, 1106104589, 371873858, 122574315, 39570105, 12500918, 3862306, 1166482],
    [310181515512847486, 252022481354185322, 143337786270171711, 69877170806616882, 31226360703908482, 13193137396625397, 5359712065697873, 2115172079947834, 816324219531261, 309522925910395, 115684184031905, 42724261252478, 15621045822857, 5662616913205, 2037519580837, 728403434001, 258916682559, 91566639460, 32234682807, 11300332175, 3946094560, 1372873789, 475889015, 164345672, 56531220, 19360920, 6598273, 2236109, 752916, 251638],
    [146481066164625740, 115286024296233221, 63514059681721080, 29992750405257176, 12982972976349749, 5313401903283877, 2090922045273742, 799307501433997, 298815188614766, 109750022978829, 39733573133916, 14214451668145, 5034284965613, 1767736814602, 616135780981, 213365538631, 73467878972, 25169550770, 8584059414, 2915735277, 986760152, 332835556, 111925600, 37533707, 12554593, 4189456, 1394956, 463526, 153728, 50890]],
  ![
    [152743516468464964779, 215050904886502410365, 164313133241505456958, 88206475774010026848, 36818388881724638174, 12620729622170295079, 3677082397935697301, 932530520968288034, 209497411141909898, 42258048097114171, 7735942448994129, 1296544337874871, 200396600010966, 28740385922639, 3844880297004, 481998026833, 56848261901, 6330423165, 667662244, 66882396, 6379681, 580785],
    [40915334017356474511, 74967817095372447547, 77855789298158558166, 58399308234685570410, 34684855373311203636, 17126881372348002910, 7250520996806202501, 2688512959757648721, 887199334907471972, 263797492668339478, 71379588391171911, 17720604500402414, 4064032306758119, 866044538528340, 172349040880014, 32170916599041, 5654249081173, 938911167117, 147752279058, 22094866907, 3147520043, 428093763, 55704471, 6947594, 831991, 95814, 10626, 1136, 117, 11],
    [8204383859255437108, 15178413195520034310, 17054393633972650015, 14585562221900536457, 10262790954265401246, 6171921645085123554, 3246479978402572153, 1517771182706944794, 638374803084724443, 243913342721012192, 85343179083430574, 27530828966507314, 8235971342310514, 2296425576433753, 599459310446655, 147076069220612, 34034392251472, 7451582336762, 1547959191076, 305886906278, 57631760205, 10374900898, 1788016678, 295529799, 46923404, 7168019, 1054982, 149795, 20544, 2724],
    [1773073793843384119, 2802873864746571652, 2821762161661963298, 2276779498336888384, 1588350917309948844, 989605322386075954, 559444841416959452, 289539927412097236, 138004294709537825, 60858124107207724, 24930536883212165, 9522102395398751, 3402680724147825, 1141317152134612, 360422392024644, 107467249711531, 30335792983326, 8126915737878, 2071039158882, 503122069130, 116746994523, 25924451779, 5518405101, 1127860180, 221659054, 41948100, 7654285, 1348328, 229554, 37813],
    [600268082202972579, 840086398511087637, 755211008940756951, 552087907118111253, 356256890469106548, 210633835292265010, 116238874343084586, 60426561224075416, 29718038149583145, 13851948503304864, 6123611654429853, 2568484304598702, 1022607917677154, 386708624025003, 139021198229150, 47562840791977, 15505169473179, 4822615031302, 1433128552979, 407466444979, 110996061803, 29008569063, 7283258288, 1758990895, 409143689, 91764674, 19867922, 4156938, 841363, 164894],
    [184900524519683012, 246533350642830319, 211311572350675961, 147575410250408535, 91341655943776568, 52171951325129236, 28125250334348804, 14505470485959574, 7217259977847462, 3481630018093841, 1632692201029954, 744989809682943, 330700614631903, 142681443920762, 59759974248070, 24266078044751, 9541674359976, 3629727499498, 1334916340790, 474447998648, 162932992748, 54067776680, 17341049664, 5377458744, 1613043165, 468292692, 131658731, 35868772, 9475468, 2428786],
    [59746560354254736, 72107917461822588, 55945796995196715, 35368029131411315, 19818283556307061, 10250819063432679, 5007555260581585, 2343396098543254, 1060537386034231, 467229514981078, 201334959584277, 85152565676122, 35436998777813, 14536329187256, 5883864917963, 2351234393590, 927554805732, 361060048724, 138560788690, 52363830340, 19462285316, 7104710801, 2544040555, 892497260, 306435788, 102882273, 33752480, 10814458, 3382797, 1032805],
    [19386344719552717, 22051967118487955, 16125500955373126, 9608110985817994, 5074283614086691, 2473713261091326, 1138938812279603, 502353365865391, 214285102553350, 88987833870696, 36151297982866, 14419426913406, 5662616913205, 2194251856286, 840465500770, 318666686227, 119740990063, 44632637733, 16515870102, 6070914709, 2217719197, 805350641, 290765420, 104365330, 37232539, 13196547, 4644227, 1621665, 561347, 192448],
    [6781530840954895, 7472242315496597, 5292838306810090, 3054817170905823, 1562765265671728, 737972486567203, 329126618237528, 140618912289301, 58102953341733, 23372690078774, 9197586373505, 3553612916903, 1351798740578, 507405937279, 188263710557, 69146239033, 25169550770, 9089004085, 3258762956, 1160894297, 411149805, 144844894, 50780898, 17724131, 6160965, 2133462, 736189, 253199, 86813, 29677]],
  ![
    [107525452443251205182, 164313133241505456958, 132309713661015040272, 73636777763449276348, 31551824055425737698, 11031247193807091905, 3263856823389008122, 837989644567639594, 190161216437013770, 38679712244970648, 7130993858311791, 1202379600065800, 186812508497156, 26914162079031, 3614985201254, 454786095209, 53808596910, 6008960201, 635382768, 63796818, 6098247, 556240],
    [24989272365124149182, 51903859532105705444, 58399308234685570410, 46246473831081604848, 28544802287246671517, 14501041993612405003, 6273196906101180351, 2365864893086591927, 791392478005018434, 237931961303906373, 64975549834808854, 16256129227032476, 3752859666956142, 804295524106735, 160854582995206, 30155995099594, 5320496613665, 886513674349, 139934157083, 20983466958, 2996656347, 408499460, 53264892, 6655930, 798454, 92100, 10230, 1095, 113, 11],
    [3794603298880008577, 8527196816986325007, 10939171666425402342, 10262790954265401246, 7714902056356404443, 4869719967603858230, 2656099569737153390, 1276749606169448887, 548805021122277433, 213357947708576435, 75709779657895114, 24707914026931543, 7463383123409698, 2098107586563294, 551535259577297, 136137569005889, 31669224931240, 6965816359845, 1452962804824, 288158801027, 54468229716, 9834091734, 1699296346, 281540429, 44800122, 6857387, 1011122, 143812, 19754, 2623],
    [560574772949314330, 1128704864664785319, 1366067699002133030, 1270680733847959075, 989605322386075954, 671333809700351343, 405355898376936130, 220806871535260520, 109544623392973904, 49861073766424331, 20948625269877253, 8166433737954781, 2967424595549993, 1009182697669003, 322401749134594, 97074537546644, 27631513508787, 7455740971976, 1911863862695, 466987978093, 108882697472, 24280982445, 5188156832, 1063963460, 209740500, 39802287, 7280975, 1285505, 219317, 36196],
    [140014399751847939, 251737002980252317, 276043953559055626, 237504593646071032, 175528196076887508, 116238874343084586, 70497654761421318, 39624050866110860, 20777922754957296, 10206019424049755, 4708887891764288, 2045215835354308, 837868685387507, 324382795868018, 118907101979943, 41347118595146, 13664075922024, 4299385658937, 1290310409100, 369986872678, 101529991721, 26705280392, 6742798433, 1636574758, 382352808, 86094331, 18706223, 3926362, 796988, 156607],
    [30816668830353789, 52827893087668990, 55340778843903200, 45670827971888284, 32607469578205773, 21093937750761603, 12692286675214627, 7217259977847462, 3916833770355571, 2040865251287442, 1024360988314047, 496050921947855, 231857346371238, 104579954934123, 45498896333909, 19083348719953, 7713170936433, 3003561766777, 1126813996790, 407332481872, 141927913785, 47687886578, 15460193891, 4839129497, 1463414664, 427890877, 121057107, 33164140, 8804351, 2266739],
    [7210791746182258, 11189159399039343, 10610408739423394, 7927313422522824, 5125409531716339, 3004533156348951, 1640377268980277, 848429908827385, 420506563482971, 201334959584277, 93667822243734, 42524398533376, 18897227943433, 8237410885148, 3526851590386, 1484087689172, 613802082832, 249409419643, 99491277646, 38924570633, 14919892683, 5596889221, 2052743698, 735445893, 257205683, 87756449, 29199038, 9471834, 2995135, 923218],
    [1696305162960611, 2480846300826634, 2217256381342614, 1561318035103597, 951428177342817, 525664067205970, 270497966235210, 131867755417446, 61606961910482, 27808690756051, 12201053542113, 5227030996804, 2194251856286, 905116693137, 367692330262, 147373526232, 58365757035, 22868127834, 8872875344, 3411875688, 1300951035, 492064557, 184646354, 68736996, 25377976, 9288455, 3368075, 1209055, 429309, 150648],
    [439543665617446, 622686859624716, 539085383101027, 367709474275700, 217050731343295, 116162335848539, 57901905060300, 27342566278462, 12373777100527, 5410344925591, 2299396593290, 954210875702, 388016304978, 155040702811, 61011387382, 23688988960, 9089004085, 3450454895, 1297470097, 483705653, 178926046, 65716456, 23979707, 8697834, 3137444, 1125936, 402139, 142986, 50626, 17853]]]

def anchorTail : Fin 6 → Fin 9 → ℤ := ![
  ![2611037, 91, 21490, 329823, 1490352, 22443210, 6640963, 336352, 1111],
  ![63136, 15, 461, 8184, 45059, 987682, 616850, 212503, 73995],
  ![60235, 19, 446, 7804, 42590, 914554, 542449, 160229, 42405],
  ![57587, 19, 429, 7462, 40364, 850907, 482015, 123847, 25102],
  ![55165, 21, 417, 7145, 38356, 795090, 432256, 97915, 15331],
  ![52934, 16, 404, 6854, 36535, 745790, 390779, 79013, 9653]]
-- END ANCHOR DATA

/-- Kernel call-by-value forcing helpers (preventing call-by-name re-evaluation of `let`s). -/
def forceFine {α : Type} (x : Fine) (f : Fine → α) : α :=
  match x with
  | ⟨lo, hi⟩ => Series.bindInt lo fun lo => Series.bindInt hi fun hi => f ⟨lo, hi⟩

theorem forceFine_eq {α : Type} (x : Fine) (f : Fine → α) : forceFine x f = f x := by
  cases x; simp [forceFine, Series.bindInt_eq]

def forceFineList {α : Type} : List Fine → (List Fine → α) → α
  | [], f => f []
  | x :: xs, f => forceFine x fun x' => forceFineList xs fun xs' => f (x' :: xs')

theorem forceFineList_eq {α : Type} (l : List Fine) (f : List Fine → α) :
    forceFineList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [forceFineList, forceFine_eq, ih]

def forceTM {α : Type} (p : TM) (f : TM → α) : α :=
  match p with
  | ⟨n, c, m, e, ok⟩ =>
    Series.bindNat n fun n => Series.bindInt c fun c =>
      Series.bindInt m fun m => Series.bindInt e fun e =>
        if ok then f ⟨n, c, m, e, true⟩ else f ⟨n, c, m, e, false⟩

theorem forceTM_eq {α : Type} (p : TM) (f : TM → α) : forceTM p f = f p := by
  cases p with
  | mk _ _ _ _ b => cases b <;> simp [forceTM, Series.bindNat_eq, Series.bindInt_eq]

/-- Compute `[propagate a bs es k, ..., propagate a bs es (k + n)]` strictly in O(n) steps. -/
def propagateListFrom (a : ℕ) (es : Fine) : ℕ → Fine → ℕ → List Fine
  | _, cur, 0 => [cur]
  | k, cur, n + 1 =>
    forceFine (((cur.scaleBy (2 * k + 1)).sub es).divideRat (2 * a)) fun nxt =>
      cur :: propagateListFrom a es (k + 1) nxt n

def propagateList (a : ℕ) (bs es : Fine) (n : ℕ) : List Fine :=
  propagateListFrom a es 0 bs n

private theorem propagateListFrom_len (a : ℕ) (es : Fine) (k : ℕ) (cur : Fine) (n : ℕ) :
    (propagateListFrom a es k cur n).length = n + 1 := by
  induction n generalizing k cur with
  | zero => rfl
  | succ n ih => simp [propagateListFrom, forceFine_eq, ih]

private theorem propagateList_len (a : ℕ) (bs es : Fine) (n : ℕ) :
    (propagateList a bs es n).length = n + 1 :=
  propagateListFrom_len a es 0 bs n

private theorem propagateListFrom_getD (a : ℕ) (bs es : Fine) (k n i : ℕ) (hi : i ≤ n) :
    (propagateListFrom a es k (propagate a bs es k) n).getD i bs =
      propagate a bs es (k + i) := by
  induction n generalizing k i with
  | zero =>
    have : i = 0 := by omega
    subst this; simp [propagateListFrom]
  | succ n ih =>
    cases i with
    | zero => simp [propagateListFrom, forceFine_eq]
    | succ i =>
      simp only [propagateListFrom, forceFine_eq, List.getD_cons_succ]
      have hstep : (((propagate a bs es k).scaleBy (2 * k + 1)).sub es).divideRat (2 * a) =
          propagate a bs es (k + 1) := rfl
      rw [hstep, ih (k + 1) i (by omega), show k + 1 + i = k + (i + 1) by omega]

private theorem propagateList_getD (a : ℕ) (bs es : Fine) (n i : ℕ) (hi : i ≤ n) :
    (propagateList a bs es n).getD i bs = propagate a bs es i := by
  simpa [propagateList, propagate] using propagateListFrom_getD a bs es 0 n i hi

def checkCoeffLoop (ms : List Fine) (es : Fine) (b : ℕ) (isExp : Bool) (offset : ℕ) :
    ℕ → List ℤ → Bool
  | _, [] => true
  | i, c :: cs =>
    let boxF := if isExp then es else ms.getD (offset + i) es
    let v := (powerWeight boxF b i).rescale D
    decide (c = v.lo ∧ 0 ≤ v.lo ∧ v.hi - v.lo ≤ 3) &&
      checkCoeffLoop ms es b isExp offset (i + 1) cs

def checkAnchor (k : Fin 9) : Bool :=
  let (a, b) := anchorPair k
  let L := Series.length a
  let aLo := a - b
  forceFine (expStart a) fun es =>
  forceFine (boysStart a) fun bs =>
  forceFineList (propagateList a bs es (L + 4)) fun ms =>
  forceFine (expStart aLo) fun esLo =>
  forceFine (if aLo = 0 then .rat 1 else boysStart aLo) fun bsLo =>
  forceFineList (if aLo = 0 then [] else propagateList aLo bsLo esLo 4) fun msLo =>
  decide (0 < a ∧ b ≤ a ∧ 0 < b ∧ L ≤ 30) &&
  (List.finRange 6).all fun j =>
    let cs := anchorCoeffs j k
    let isExp := j == 0
    let off := j.val - 1
    let boxLo :=
      if isExp then esLo
      else if aLo = 0 then IntInterval.rat (1 / (2 * (off : ℚ) + 1))
      else msLo.getD off bsLo
    decide (cs.length = L ∧ cs.sum ≤ D ∧ anchorTail j k = (boxLo.rescale D).hi - cs.sum) &&
      checkCoeffLoop ms es b isExp off 0 cs

set_option maxHeartbeats 10000000 in
theorem anchorTable_ok : ∀ k : Fin 9, checkAnchor k = true := by decide +kernel

/-- Evaluate Horner polynomial directly from a pre-verified integer coefficient list. -/
def codeList (u : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + shrink (3 * (cs.length + 1) + 1) (u * codeList u cs)

private theorem checkCoeffLoop_sound {ms : List Fine} {es : Fine} {a b L : ℕ}
    {m : Option ℕ} {isExp : Bool} {off : ℕ}
    (hmatch : ∀ i, i < L →
      (if isExp then es else ms.getD (off + i) es) = Series.box (m.map (· + i)) a)
    {k : ℕ} {cs : List ℤ} (hlen : k + cs.length ≤ L)
    (hc : checkCoeffLoop ms es b isExp off k cs = true) :
    let f := fun i => Series.coeff m a b (k + i)
    Series.validRows f cs.length = true ∧
    Series.minSum f cs.length = cs.sum ∧
    ∀ u : ℤ, codeList u cs = Series.code u f cs.length := by
  induction cs generalizing k with
  | nil =>
    simp [Series.validRows, Series.minSum, codeList, Series.code]
  | cons c cs ih =>
    simp only [checkCoeffLoop, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    obtain ⟨⟨hceq, hlo, hhi⟩, hrest⟩ := hc
    have hbox : (if isExp then es else ms.getD (off + k) es) = Series.box (m.map (· + k)) a :=
      hmatch k (by simp at hlen; omega)
    have hcoeff0 : ((powerWeight (if isExp then es else ms.getD (off + k) es) b k).rescale D) =
        Series.coeff m a b (k + 0) := by
      simp only [Nat.add_zero, hbox, Series.coeff]
    have hih := ih (k := k + 1) (by simp at hlen ⊢; omega) hrest
    have hshift : (fun i => Series.coeff m a b (k + 1 + i)) =
        (fun i => Series.coeff m a b (k + (i + 1))) := by
      funext i; congr 1; omega
    rw [hshift] at hih
    obtain ⟨hv, hms, hcode⟩ := hih
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_cons, Series.validRows, Bool.and_eq_true_iff, decide_eq_true_eq]
      rw [← hcoeff0]
      exact ⟨⟨hlo, hhi⟩, hv⟩
    · simp only [List.length_cons, Series.minSum, List.sum_cons]
      rw [← hcoeff0, ← hceq, hms]
    · intro u
      simp only [List.length_cons, codeList, Series.code]
      rw [← hcoeff0, ← hceq, hcode u]

/-- O(1)-lookup anchor evaluation using the kernel-verified `anchorCoeffs`/`anchorTail` tables. -/
def atAnchor (j : Fin 6) (k : Fin 9) (p : TM) : TM :=
  let (a, b) := anchorPair k
  let L := Series.length a
  let u := (((TM.rat a).sub p).mul (TM.rat (1 / b))).quad
  let c := codeList u.c (anchorCoeffs j k)
  let okFast := u.ok && decide (u.n = 3 ∧ u.m + u.e ≤ D ∧ 0 ≤ u.e ∧ 0 ≤ u.m)
  ⟨3 * L + 1, c, 2 * (D : ℤ), L * (100 + 2 * u.e) + anchorTail j k, okFast⟩

theorem atAnchor_eq_atCenter (j : Fin 6) (k : Fin 9) (p : TM) :
    atAnchor j k p = Series.atCenter (modeOf j) (anchorPair k).1 (anchorPair k).2 p := by
  have hk := anchorTable_ok k
  simp only [checkAnchor, forceFine_eq, forceFineList_eq, Bool.and_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies] at hk
  obtain ⟨⟨hapos, hba, hbpos, hL30⟩, hall⟩ := hk
  obtain ⟨⟨hclen, hcsum, htail⟩, hloop⟩ := hall j
  set a := (anchorPair k).1
  set b := (anchorPair k).2
  set L := Series.length a
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast hapos.ne'
  have hmatch : ∀ i, i < L →
      (if (j == 0) then expStart a else
        (propagateList a (boysStart a) (expStart a) (L + 4)).getD (j.val - 1 + i) (expStart a)) =
        Series.box ((modeOf j).map (· + i)) a := by
    intro i hi
    have hdef : ∀ (l : List Fine) (idx : ℕ) (d1 d2 : Fine), idx < l.length →
        l.getD idx d1 = l.getD idx d2 := by
      intro l idx d1 d2 hlt
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    fin_cases j
    · rfl
    all_goals
      dsimp only
      simp only [beq_iff_eq, ite_false, modeOf, Series.box, boysMoment, ha_ne]
      rw [hdef _ _ (expStart a) (boysStart a) (by rw [propagateList_len]; omega),
        propagateList_getD a (boysStart a) (expStart a) (L + 4) _ (by omega)]
      rfl
  have hcl := checkCoeffLoop_sound hmatch (k := 0) (by omega) hloop
  simp only [Nat.zero_add, hclen] at hcl
  obtain ⟨hv, hms, hcode⟩ := hcl
  have hboxLo : (if (j == 0) then expStart ((a - b : ℕ) : ℚ)
      else if a - b = 0 then IntInterval.rat (1 / (2 * ((j.val - 1 : ℕ) : ℚ) + 1))
      else (if a - b = 0 then [] else propagateList (a - b)
        (if a - b = 0 then .rat 1 else boysStart ((a - b : ℕ) : ℚ))
        (expStart ((a - b : ℕ) : ℚ)) 4).getD
        (j.val - 1) (if a - b = 0 then .rat 1 else boysStart ((a - b : ℕ) : ℚ))) =
      Series.box (modeOf j) (a - b) := by
    by_cases h0 : a - b = 0
    · rw [h0]
      fin_cases j <;> simp [modeOf, Series.box, boysMoment]
    · have h0q : ((a - b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h0
      have hj4 : j.val - 1 ≤ 4 := by omega
      fin_cases j
      · simp [modeOf, Series.box]
      all_goals
        dsimp only at hj4 ⊢
        simp only [beq_iff_eq, h0, ite_false, modeOf, Series.box, boysMoment, h0q]
        exact propagateList_getD (a - b) (boysStart ((a - b : ℕ) : ℚ))
          (expStart ((a - b : ℕ) : ℚ)) 4 _ hj4
  rw [hboxLo, ← hms] at htail
  rw [← hms] at hcsum
  unfold atAnchor Series.atCenter Series.fast
  dsimp only [a, b, L]
  rw [hcode, hv, htail]
  congr 1
  generalize hu : (((TM.rat (anchorPair k).1).sub p).mul (TM.rat (1 / (anchorPair k).2))).quad = u
  have hL' : Series.length (anchorPair k).1 ≤ 30 := hL30
  have hs' : Series.minSum (Series.coeff (modeOf j) (anchorPair k).1 (anchorPair k).2)
      (Series.length (anchorPair k).1) ≤ D := hcsum
  cases hu_ok : u.ok <;> simp [hL', hs', and_assoc, and_comm]
  tauto

theorem atAnchor_sound (j : Fin 6) (k : Fin 9) {p : TM} {x y : ℝ}
    (hx : |x| ≤ 1) (hp : p.Mem x y) :
    (atAnchor j k p).Mem x (Series.seed (modeOf j) y) := by
  rw [atAnchor_eq_atCenter]
  have hk := anchorTable_ok k
  simp only [checkAnchor, forceFine_eq, forceFineList_eq, Bool.and_eq_true_iff,
    decide_eq_true_eq] at hk
  exact Series.center_sound (modeOf j) hk.1.2.1 hk.1.2.2.1 hx hp

def n2SeriesModel (m : Option ℕ) (p : TM) : TM :=
  Series.bindNat (anchorIdx (Series.choose p)).val fun ki =>
    atAnchor (modeIdx m) (Fin.ofNat 9 ki) p

theorem n2SeriesModel_sound (m : Option ℕ)
    (hm : match m with | none => True | some k => k ≤ 4)
    {p : TM} {x y : ℝ} (hx : |x| ≤ 1) (hp : p.Mem x y) :
    (n2SeriesModel m p).Mem x (Series.seed m y) := by
  simp only [n2SeriesModel, Series.bindNat_eq]
  have hfin : Fin.ofNat 9 (anchorIdx (Series.choose p)).val = anchorIdx (Series.choose p) :=
    Fin.ext (Nat.mod_eq_of_lt (anchorIdx (Series.choose p)).isLt)
  rw [hfin]
  have hsnd := atAnchor_sound (modeIdx m) (anchorIdx (Series.choose p)) hx hp
  rwa [modeOf_modeIdx m hm] at hsnd

def asympConst (m : ℕ) (c : ℚ) : K :=
  K.rat ((oddDoubleFact m : ℚ) / (2 ^ (m + 1) : ℚ)) *
    (K.pi * (K.rat (c ^ (2 * m + 1))).inv).sqrt

/-- Exact TM for `exp(-c R^2)` (`m = none`) or `boysF k (c R^2)` (`m = some k`, `k ≤ 4`).
Uses O(1) rational constants at `c = 0`, O(1) asymptotic formula for `c * (subMinQ s)^2 ≥ 52`,
and O(1)-lookup verified anchor tables for `0 < T < 52`. -/
def auxCTM (s : SubInt) (m : Option ℕ) (c : ℚ) : TM :=
  if c = 0 then
    match m with
    | none => TM.rat 1
    | some k => TM.rat (1 / (2 * (k : ℚ) + 1))
  else if decide (52 ≤ c * (subMinQ s) ^ 2) then
    match m with
    | none => ⟨1, 0, 0, 1, true⟩
    | some k =>
      let kc := asympConst k c
      let prod := ({ TM.fixed kc.i with ok := kc.ok }).mul (invRPowTM s k)
      { prod with e := prod.e + 1, ok := prod.ok && decide (k ≤ 4) }
  else
    let p := (TM.rat c).mul (r2TM s)
    let res := Series.memo p (n2SeriesModel m)
    match m with
    | none => res
    | some k => { res with ok := res.ok && decide (k ≤ 4) }

theorem auxCTM_sound (s : SubInt) (m : Option ℕ) (c : ℚ) {R : ℝ} (hR : R ∈ subNeighborhood s) :
    (auxCTM s m c).Mem (coordSub s R) (Series.seed m ((c : ℝ) * R ^ 2)) := by
  unfold auxCTM
  split_ifs with hc hbig
  · subst hc
    cases m with
    | none =>
      simpa [Series.seed] using TM.mem_rat 1 (coordSub s R)
    | some k =>
      have hq : ((1 / (2 * (k : ℚ) + 1) : ℚ) : ℝ) = 1 / (2 * (k : ℝ) + 1) := by push_cast; rfl
      simpa [Series.seed, moment_zero, hq] using TM.mem_rat (1 / (2 * (k : ℚ) + 1)) (coordSub s R)
  · have h52q : (52 : ℚ) ≤ c * (subMinQ s) ^ 2 := of_decide_eq_true hbig
    have hmin_pos : (0 : ℝ) < (subMinQ s : ℝ) := lt_trans zero_lt_one (one_lt_subMin s)
    have h52 : (52 : ℝ) ≤ (c : ℝ) * (subMinQ s : ℝ) ^ 2 := by exact_mod_cast h52q
    have hcpos : (0 : ℝ) < (c : ℝ) := by
      have : (0 : ℝ) < (c : ℝ) * (subMinQ s : ℝ) ^ 2 := by linarith
      exact pos_of_mul_pos_left this (sq_nonneg _)
    have hT52 : (52 : ℝ) ≤ (c : ℝ) * R ^ 2 := by
      have hsq : (subMinQ s : ℝ) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ hmin_pos.le (subMin_le hR) 2
      exact h52.trans (mul_le_mul_of_nonneg_left hsq hcpos.le)
    cases m with
    | none =>
      intro _
      refine ⟨0, Rep.zero _ 1 le_rfl, ?_⟩
      simp only [Series.seed, sub_zero, Int.cast_one]
      have hnn : 0 ≤ Real.exp (-((c : ℝ) * R ^ 2)) := Real.exp_nonneg _
      rw [abs_of_nonneg (mul_nonneg hnn (by positivity))]
      have hle := exp_neg_le_inv_D hT52
      have hD : (0 : ℝ) < D := by norm_num [D]
      calc Real.exp (-((c : ℝ) * R ^ 2)) * (D : ℝ)
          ≤ (1 / (D : ℝ)) * (D : ℝ) := mul_le_mul_of_nonneg_right hle hD.le
        _ = 1 := div_mul_cancel₀ 1 hD.ne'
    | some k =>
      intro hok
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hok
      obtain ⟨hpok, hk4⟩ := hok
      have hkc : ({ TM.fixed (asympConst k c).i with ok := (asympConst k c).ok }).Mem
          (coordSub s R) (asympConst k c).val :=
        fun h => TM.mem_fixed ((asympConst k c).valid h) _ rfl
      have hprod := TM.mem_mul (coordSub_bound hR) hkc (invRPowTM_sound s k hR) hpok
      obtain ⟨t, ht, hte⟩ := hprod
      refine ⟨t, ht, ?_⟩
      have hRpos : (0 : ℝ) < R := lt_trans zero_lt_one (one_lt_R hR)
      have hasymp_eq : (asympConst k c).val * (R ^ (2 * k + 1))⁻¹ =
          (oddDoubleFact k : ℝ) / (2 ^ (k + 1) : ℝ) *
            Real.sqrt (Real.pi / ((c : ℝ) * R ^ 2) ^ (2 * k + 1)) := by
        have hval : (asympConst k c).val =
            ((oddDoubleFact k : ℝ) / (2 ^ (k + 1) : ℝ)) *
              Real.sqrt (Real.pi / (c : ℝ) ^ (2 * k + 1)) := by
          change (((oddDoubleFact k : ℚ) / (2 ^ (k + 1) : ℚ) : ℚ) : ℝ) *
              Real.sqrt (Real.pi * (((c ^ (2 * k + 1) : ℚ) : ℝ))⁻¹) = _
          rw [div_eq_mul_inv]
          push_cast
          rfl
        rw [hval, mul_assoc, ← div_eq_mul_inv]
        congr 1
        rw [mul_pow, ← pow_mul, show 2 * (2 * k + 1) = (2 * k + 1) * 2 by ring, pow_mul,
          ← div_div, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (pow_nonneg hRpos.le _)]
      have hboys := boysF_asymptotic_bound k hk4 hT52
      rw [← hasymp_eq] at hboys
      have hD : (0 : ℝ) < D := by norm_num [D]
      have hboysD : |Series.seed (some k) ((c : ℝ) * R ^ 2) * D -
          (asympConst k c).val * (R ^ (2 * k + 1))⁻¹ * D| ≤ 1 := by
        rw [← sub_mul, abs_mul, abs_of_pos hD]
        exact (mul_le_mul_of_nonneg_right hboys hD.le).trans_eq (div_mul_cancel₀ 1 hD.ne')
      have htri := abs_add_le (Series.seed (some k) ((c : ℝ) * R ^ 2) * D -
          (asympConst k c).val * (R ^ (2 * k + 1))⁻¹ * D)
        ((asympConst k c).val * (R ^ (2 * k + 1))⁻¹ * D - t)
      rw [sub_add_sub_cancel] at htri
      push_cast
      linarith only [htri, hboysD, hte]
  · have hp : ((TM.rat c).mul (r2TM s)).Mem (coordSub s R) ((c : ℝ) * R ^ 2) :=
      TM.mem_mul (coordSub_bound hR) (TM.mem_rat c _) (r2TM_sound s hR)
    cases m with
    | none =>
      dsimp only
      rw [Series.memo_eq]
      exact n2SeriesModel_sound none trivial (coordSub_bound hR) hp
    | some k =>
      dsimp only
      intro hok
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hok
      rw [Series.memo_eq] at hok ⊢
      exact n2SeriesModel_sound (some k) hok.2 (coordSub_bound hR) hp hok.1

end
end N2TM

-- ============================================================================
-- 4. Two-Subinterval Differentiable Formula Wrapper `F` & `PolyEnv` Bounds
-- ============================================================================

noncomputable section

structure F where
  val : ℝ → ℝ
  tm : SubInt → TM
  smooth : ContDiff ℝ 1 val
  valid : ∀ (s : SubInt) {R}, R ∈ subNeighborhood s → (tm s).Mem (coordSub s R) (val R)

namespace F

def const (a : K) : F :=
  ⟨fun _ => a.val, fun _ => { TM.fixed a.i with ok := a.ok }, contDiff_const,
    fun _ {_} _ h => TM.mem_fixed (a.valid h) _ rfl⟩

def rat (q : ℚ) : F := const (K.rat q)

def add (a b : F) : F :=
  ⟨fun R => a.val R + b.val R, fun s => (a.tm s).add (b.tm s), a.smooth.add b.smooth,
    fun s {_} h => TM.mem_add (a.valid s h) (b.valid s h)⟩

def sub (a b : F) : F :=
  ⟨fun R => a.val R - b.val R, fun s => (a.tm s).sub (b.tm s), a.smooth.sub b.smooth,
    fun s {_} h => TM.mem_sub (a.valid s h) (b.valid s h)⟩

def mul (a b : F) : F :=
  ⟨fun R => a.val R * b.val R, fun s => (a.tm s).mul (b.tm s), a.smooth.mul b.smooth,
    fun s {_} h => TM.mem_mul (coordSub_bound h) (a.valid s h) (b.valid s h)⟩

def neg (a : F) : F :=
  ⟨fun R => -a.val R, fun s => (a.tm s).neg, a.smooth.neg,
    fun s {_} h => TM.mem_neg (a.valid s h)⟩

instance : Add F := ⟨add⟩
instance : Sub F := ⟨sub⟩
instance : Mul F := ⟨mul⟩
instance : Neg F := ⟨neg⟩

@[simp] theorem add_val (a b : F) (R : ℝ) : (a + b).val R = a.val R + b.val R := rfl
@[simp] theorem sub_val (a b : F) (R : ℝ) : (a - b).val R = a.val R - b.val R := rfl
@[simp] theorem mul_val (a b : F) (R : ℝ) : (a * b).val R = a.val R * b.val R := rfl
@[simp] theorem neg_val (a : F) (R : ℝ) : (-a).val R = -(a.val R) := rfl
@[simp] theorem const_val (a : K) (R : ℝ) : (const a).val R = a.val := rfl
@[simp] theorem rat_val (q : ℚ) (R : ℝ) : (rat q).val R = (q : ℝ) := rfl

def Rvar : F where
  val := id
  tm := N2TM.rTM
  smooth := contDiff_id
  valid s {_} h := N2TM.rTM_sound s h

def R2 : F := Rvar * Rvar

@[simp] theorem Rvar_val (R : ℝ) : Rvar.val R = R := rfl
@[simp] theorem R2_val (R : ℝ) : R2.val R = R * R := rfl

def auxC (m : Option ℕ) (c : ℚ) : F where
  val R := Series.seed m ((c : ℝ) * R ^ 2)
  tm s := N2TM.auxCTM s m c
  smooth := by
    have harg : ContDiff ℝ 1 (fun R : ℝ => (c : ℝ) * R ^ 2) :=
      contDiff_const.mul (contDiff_id.pow 2)
    cases m with
    | none => exact harg.neg.exp
    | some n => exact (boysF_smooth n).comp harg
  valid s {_} h := N2TM.auxCTM_sound s m c h

@[simp] theorem auxC_val (m : Option ℕ) (c : ℚ) (R : ℝ) :
    (auxC m c).val R = Series.seed m ((c : ℝ) * R ^ 2) := rfl

def total (f : Prim → F) : F := f 0 + f 1 + f 2

@[simp] theorem total_val (f : Prim → F) (R : ℝ) :
    (total f).val R = (f 0).val R + (f 1).val R + (f 2).val R := rfl

end F

def evalSub (s : SubInt) (p : PolyEnv) (R : ℝ) : ℝ :=
  TM.value (coordSub s R) p.coeff / (D : ℝ)

def checkTol (eps : ℤ) (p : PolyEnv) (u : TM) : Bool :=
  N2TM.forceTM (p.residual u) fun r =>
    N2TM.forceTM r.tighten fun rt =>
      rt.ok && decide (p.coeff.length ≤ 8 ∧ rt.m + r.e + TM.mass p.quotient ≤ eps)

theorem polyEnv_soundTol {eps : ℤ} {p : PolyEnv} {u : TM} {s : SubInt} {R y : ℝ}
    (hR : R ∈ subNeighborhood s) (hu : u.Mem (coordSub s R) y) (hc : checkTol eps p u = true) :
    p.coeff.length ≤ 8 ∧ |y - evalSub s p R| ≤ (eps : ℝ) / (D : ℝ) := by
  simp only [checkTol, N2TM.forceTM_eq, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  refine ⟨hc.2.1, ?_⟩
  have hx := coordSub_bound hR
  have h := TM.rad_bound hx (TM.mem_sub (TM.mem_sub hu (TM.mem_row _ p.coeff))
    (TM.mem_mul hx (TM.mem_row _ p.quotient) (TM.mem_row _ PolyEnv.t8))) hc.1
  have hg := (TM.rep_row (coordSub s R) p.quotient).bound hx
  have hh := (mul_le_of_le_one_right (abs_nonneg _) (PolyEnv.t8_le hx)).trans hg
  rw [← abs_mul] at hh
  have hd : (0 : ℝ) < D := by norm_num [D]
  rw [sub_mul, mul_right_comm (_ / (D : ℝ)), div_mul_cancel₀ _ hd.ne'] at h
  let q := TM.value (coordSub s R) p.quotient * (TM.value (coordSub s R) PolyEnv.t8 / (D : ℝ))
  have he := (abs_add_le ((y - evalSub s p R) * D - q) q).trans (add_le_add h hh)
  rw [sub_add_cancel, abs_mul, abs_of_pos hd] at he
  rw [le_div_iff₀ hd]
  have hh' : ((p.residual u).rad : ℝ) + TM.mass p.quotient ≤ (eps : ℝ) := by
    exact_mod_cast hc.2.2
  exact he.trans hh'

def epsSAO : ℤ := 2 * D / 1000000000
def epsAO : ℤ := D / 10000000000

theorem epsSAO_div_D : (epsSAO : ℝ) / (D : ℝ) ≤ 2 / 1000000000 := by
  norm_num [epsSAO, D]

theorem epsAO_div_D : (epsAO : ℝ) / (D : ℝ) ≤ 1 / 10000000000 := by
  norm_num [epsAO, D]

-- ============================================================================
-- 5. First-Principles N2 STO-3G Basis, 1D z-Axis Wick ERIs & AO Integrals
-- ============================================================================

namespace Atom
open F

/-- 10 AOs: N1(1s, 2s, 2px, 2py, 2pz) at z = -R/2, N2(1s, 2s, 2px, 2py, 2pz) at z = +R/2. -/
def shell : AO → Shell := ![0, 1, 2, 2, 2, 0, 1, 2, 2, 2]
def axis : AO → ℕ := ![0, 0, 1, 2, 3, 0, 0, 1, 2, 3]
def site : AO → ℚ := ![-1/2, -1/2, -1/2, -1/2, -1/2, 1/2, 1/2, 1/2, 1/2, 1/2]

/-- Exact STO-3G Nitrogen (Z = 7) basis table matching `w46_real_molecules_benchmark.py`. -/
def exponent : Shell → Prim → ℚ :=
  ![![991061690/10^7, 180523120/10^7, 48856602/10^7],
    ![37804559/10^7, 8784966/10^7, 2857144/10^7],
    ![37804559/10^7, 8784966/10^7, 2857144/10^7]]

def coefficient : Shell → Prim → ℚ :=
  ![![1543289673/10^10, 5353281423/10^10, 4446345422/10^10],
    ![-9996722919/10^11, 3995128261/10^10, 7001154689/10^10],
    ![1559162750/10^10, 6076837186/10^10, 3919573931/10^10]]

def prim (s t : Shell) (i j : Prim) : K :=
  let a := exponent s i
  let b := exponent t j
  let u := 4 * a * b / (a + b) ^ 2
  let k := K.rat (coefficient s i * coefficient t j) * (K.rat (u ^ 3)).sqrt.sqrt
  let l := if s = 2 then k * (K.rat (4 * a)).sqrt else k
  if t = 2 then l * (K.rat (4 * b)).sqrt else l

def sumK (f : Prim → K) : K := f 0 + f 1 + f 2

def shellNorm (s : Shell) : K :=
  let a := sumK fun i => sumK fun j =>
    let k := prim s s i j
    if s = 2 then k * K.rat (1 / (2 * (exponent s i + exponent s j))) else k
  a.sqrt.inv

def pairK (s t : Shell) (i j : Prim) : K :=
  prim s t i j * shellNorm s * shellNorm t

def factorK (r : ℚ) : K :=
  K.rat 2 * (K.rat r * K.pi.inv).sqrt

/-- Exact 1e overlap for primitive pair `(a, b, i, j)`. -/
def primOverlap (a b : AO) (i j : Prim) : F :=
  let sa := shell a; let sb := shell b
  let xa := axis a; let xb := axis b
  let za := site a; let zb := site b
  let al := exponent sa i; let be := exponent sb j
  let p := al + be
  let mu := al * be / p
  let zp := (al * za + be * zb) / p
  let cExp := mu * (za - zb) ^ 2
  let rad := const (pairK sa sb i j) * auxC none cExp
  let arg := rat cExp * R2
  let inv2p := (1 : ℚ) / (2 * p)
  if xa = 0 ∧ xb = 0 then rad
  else if (xa = 1 ∧ xb = 1) ∨ (xa = 2 ∧ xb = 2) then rad * rat inv2p
  else if xa = 0 ∧ xb = 3 then rad * (rat (zp - zb) * Rvar)
  else if xa = 3 ∧ xb = 0 then rad * (rat (zp - za) * Rvar)
  else if xa = 3 ∧ xb = 3 then rad * rat inv2p * (rat 1 - rat 2 * arg)
  else rat 0

/-- Exact 1e kinetic energy for primitive pair `(a, b, i, j)`. -/
def primKinetic (a b : AO) (i j : Prim) : F :=
  let sa := shell a; let sb := shell b
  let xa := axis a; let xb := axis b
  let za := site a; let zb := site b
  let al := exponent sa i; let be := exponent sb j
  let p := al + be
  let mu := al * be / p
  let zp := (al * za + be * zb) / p
  let cExp := mu * (za - zb) ^ 2
  let rad := const (pairK sa sb i j) * auxC none cExp
  let arg := rat cExp * R2
  let inv2p := (1 : ℚ) / (2 * p)
  if xa = 0 ∧ xb = 0 then rad * rat mu * (rat 3 - rat 2 * arg)
  else if (xa = 1 ∧ xb = 1) ∨ (xa = 2 ∧ xb = 2) then rad * rat inv2p * rat mu * (rat 5 - rat 2 * arg)
  else if xa = 0 ∧ xb = 3 then rad * (rat (zp - zb) * Rvar) * rat mu * (rat 5 - rat 2 * arg)
  else if xa = 3 ∧ xb = 0 then rad * (rat (zp - za) * Rvar) * rat mu * (rat 5 - rat 2 * arg)
  else if xa = 3 ∧ xb = 3 then
    rad * rat (inv2p * mu) * (rat 5 - rat 16 * arg + rat 4 * (arg * arg))
  else rat 0

/-- Exact 1e nuclear attraction to nucleus at `zc ∈ {-1/2, +1/2}` (without `-7 * rad * factorK p`). -/
def primNucSite (xa xb : ℕ) (p pa pb pc : ℚ) : F :=
  let cNuc := p * pc ^ 2
  let inv2p := (1 : ℚ) / (2 * p)
  if xa = 0 ∧ xb = 0 then auxC (some 0) cNuc
  else if (xa = 1 ∧ xb = 1) ∨ (xa = 2 ∧ xb = 2) then
    rat inv2p * (auxC (some 0) cNuc - auxC (some 1) cNuc)
  else if xa = 0 ∧ xb = 3 then
    (rat pb * Rvar) * auxC (some 0) cNuc - (rat pc * Rvar) * auxC (some 1) cNuc
  else if xa = 3 ∧ xb = 0 then
    (rat pa * Rvar) * auxC (some 0) cNuc - (rat pc * Rvar) * auxC (some 1) cNuc
  else if xa = 3 ∧ xb = 3 then
    let c0 := rat inv2p + rat (pa * pb) * R2
    let c1 := -(rat inv2p + rat ((pa + pb) * pc) * R2)
    let c2 := rat (pc * pc) * R2
    c0 * auxC (some 0) cNuc + c1 * auxC (some 1) cNuc + c2 * auxC (some 2) cNuc
  else rat 0

def primNuclear (a b : AO) (i j : Prim) : F :=
  let sa := shell a; let sb := shell b
  let xa := axis a; let xb := axis b
  if (xa = 1 ∨ xa = 2 ∨ xb = 1 ∨ xb = 2) ∧ xa ≠ xb then rat 0
  else
    let za := site a; let zb := site b
    let al := exponent sa i; let be := exponent sb j
    let p := al + be
    let mu := al * be / p
    let zp := (al * za + be * zb) / p
    let cExp := mu * (za - zb) ^ 2
    let rad := const (pairK sa sb i j) * auxC none cExp
    let pa := zp - za; let pb := zp - zb
    let nuc := primNucSite xa xb p pa pb (zp - (-1/2)) + primNucSite xa xb p pa pb (zp - (1/2))
    F.neg (rad * const (factorK p) * rat 7 * nuc)

def one (f : AO → AO → Prim → Prim → F) (a b : AO) : F :=
  total fun i => total fun j => f a b i j

-- Exact degree-≤4 rational polynomials in R and in u for Wick's theorem ERIs
structure PolyR where
  r0 : ℚ
  r1 : ℚ
  r2 : ℚ
  r3 : ℚ
  r4 : ℚ
  deriving DecidableEq, Repr

namespace PolyR
def zero : PolyR := ⟨0, 0, 0, 0, 0⟩
def ofRat (q : ℚ) : PolyR := ⟨q, 0, 0, 0, 0⟩
def linR (q : ℚ) : PolyR := ⟨0, q, 0, 0, 0⟩
def isZero (p : PolyR) : Bool := p == zero

def add (a b : PolyR) : PolyR :=
  ⟨a.r0 + b.r0, a.r1 + b.r1, a.r2 + b.r2, a.r3 + b.r3, a.r4 + b.r4⟩

def mul (a b : PolyR) : PolyR :=
  ⟨a.r0 * b.r0,
   a.r0 * b.r1 + a.r1 * b.r0,
   a.r0 * b.r2 + a.r1 * b.r1 + a.r2 * b.r0,
   a.r0 * b.r3 + a.r1 * b.r2 + a.r2 * b.r1 + a.r3 * b.r0,
   a.r0 * b.r4 + a.r1 * b.r3 + a.r2 * b.r2 + a.r3 * b.r1 + a.r4 * b.r0⟩

def evalF (p : PolyR) : F :=
  let t0 := if p.r0 = 0 then rat 0 else rat p.r0
  let t1 := if p.r1 = 0 then t0 else t0 + rat p.r1 * Rvar
  let t2 := if p.r2 = 0 then t1 else t1 + rat p.r2 * R2
  let t3 := if p.r3 = 0 then t2 else t2 + rat p.r3 * (R2 * Rvar)
  if p.r4 = 0 then t3 else t3 + rat p.r4 * (R2 * R2)

theorem evalF_val (p : PolyR) (R : ℝ) :
    p.evalF.val R = (p.r0 : ℝ) + (p.r1 : ℝ) * R + (p.r2 : ℝ) * R ^ 2 +
      (p.r3 : ℝ) * R ^ 3 + (p.r4 : ℝ) * R ^ 4 := by
  unfold evalF
  split_ifs <;> simp_all <;> ring
end PolyR

structure PolyU where
  c0 : PolyR
  c1 : PolyR
  c2 : PolyR
  c3 : PolyR
  c4 : PolyR
  deriving DecidableEq, Repr

namespace PolyU
def zero : PolyU := ⟨PolyR.zero, PolyR.zero, PolyR.zero, PolyR.zero, PolyR.zero⟩
def one : PolyU := ⟨PolyR.ofRat 1, PolyR.zero, PolyR.zero, PolyR.zero, PolyR.zero⟩
def ofLinU (q0 q1 : ℚ) : PolyU := ⟨PolyR.ofRat q0, PolyR.ofRat q1, PolyR.zero, PolyR.zero, PolyR.zero⟩
def ofLinUR (q0 q1 : ℚ) : PolyU := ⟨PolyR.linR q0, PolyR.linR q1, PolyR.zero, PolyR.zero, PolyR.zero⟩

def add (a b : PolyU) : PolyU :=
  ⟨a.c0.add b.c0, a.c1.add b.c1, a.c2.add b.c2, a.c3.add b.c3, a.c4.add b.c4⟩

def mul (a b : PolyU) : PolyU :=
  ⟨a.c0.mul b.c0,
   (a.c0.mul b.c1).add (a.c1.mul b.c0),
   ((a.c0.mul b.c2).add (a.c1.mul b.c1)).add (a.c2.mul b.c0),
   (((a.c0.mul b.c3).add (a.c1.mul b.c2)).add (a.c2.mul b.c1)).add (a.c3.mul b.c0),
   ((((a.c0.mul b.c4).add (a.c1.mul b.c3)).add (a.c2.mul b.c2)).add (a.c3.mul b.c1)).add
     (a.c4.mul b.c0)⟩

def evalBoys (P : PolyU) (cT : ℚ) : F :=
  let t0 := if P.c0.isZero then rat 0 else P.c0.evalF * auxC (some 0) cT
  let t1 := if P.c1.isZero then t0 else t0 + P.c1.evalF * auxC (some 1) cT
  let t2 := if P.c2.isZero then t1 else t1 + P.c2.evalF * auxC (some 2) cT
  let t3 := if P.c3.isZero then t2 else t2 + P.c3.evalF * auxC (some 3) cT
  if P.c4.isZero then t3 else t3 + P.c4.evalF * auxC (some 4) cT

end PolyU

/-- Exact Wick factor for a mean-zero transverse axis (`x` or `y`) with `n1, n2 ∈ {0,1,2}` legs. -/
def wickZero (n1 n2 : ℕ) (s11 s22 s12 : PolyU) : PolyU :=
  match n1, n2 with
  | 0, 0 => PolyU.one
  | 2, 0 => s11
  | 0, 2 => s22
  | 1, 1 => s12
  | 2, 2 => (s11.mul s22).add ((PolyU.ofLinU 2 0).mul (s12.mul s12))
  | _, _ => PolyU.zero

/-- Exact Wick factor for up to 4 legs along the `z`-axis. -/
def wickLegs (legs : List (Bool × PolyU)) (s11 s22 s12 : PolyU) : PolyU :=
  let cov (b1 b2 : Bool) : PolyU :=
    if b1 = false ∧ b2 = false then s11
    else if b1 = true ∧ b2 = true then s22
    else s12
  match legs with
  | [] => PolyU.one
  | [(_, m0)] => m0
  | [(b0, m0), (b1, m1)] => (m0.mul m1).add (cov b0 b1)
  | [(b0, m0), (b1, m1), (b2, m2)] =>
    let p0 := (m0.mul m1).mul m2
    let p1 := m0.mul (cov b1 b2)
    let p2 := m1.mul (cov b0 b2)
    let p3 := m2.mul (cov b0 b1)
    ((p0.add p1).add p2).add p3
  | [(b0, m0), (b1, m1), (b2, m2), (b3, m3)] =>
    let p0 := (m0.mul m1).mul (m2.mul m3)
    let q1 := ((m0.mul m1).mul (cov b2 b3)).add (((m2.mul m3).mul (cov b0 b1)).add ((cov b0 b1).mul (cov b2 b3)))
    let q2 := ((m0.mul m2).mul (cov b1 b3)).add (((m1.mul m3).mul (cov b0 b2)).add ((cov b0 b2).mul (cov b1 b3)))
    let q3 := ((m0.mul m3).mul (cov b1 b2)).add (((m1.mul m2).mul (cov b0 b3)).add ((cov b0 b3).mul (cov b1 b2)))
    ((p0.add q1).add q2).add q3
  | _ => PolyU.zero

/-- Pure rational angular polynomial in `(u, R)` for a primitive ERI quartet. -/
def eriPoly (xa xb xc xd : ℕ) (p q pa pb qc qd pq : ℚ) : PolyU :=
  let rho := p * q / (p + q)
  let rp := rho / p; let rq := rho / q
  let wp := rp * pq; let wq := -(rq * pq)
  let s11 := PolyU.ofLinU (1 / (2 * p)) (-(rp / (2 * p)))
  let s22 := PolyU.ofLinU (1 / (2 * q)) (-(rq / (2 * q)))
  let s12 := PolyU.ofLinU 0 (rho / (2 * p * q))
  let nx1 := (if xa = 1 then 1 else 0) + (if xb = 1 then 1 else 0)
  let nx2 := (if xc = 1 then 1 else 0) + (if xd = 1 then 1 else 0)
  let ny1 := (if xa = 2 then 1 else 0) + (if xb = 2 then 1 else 0)
  let ny2 := (if xc = 2 then 1 else 0) + (if xd = 2 then 1 else 0)
  let px := wickZero nx1 nx2 s11 s22 s12
  let py := wickZero ny1 ny2 s11 s22 s12
  let lz0 : List (Bool × PolyU) := if xa = 3 then [(false, PolyU.ofLinUR pa wp)] else []
  let lz1 : List (Bool × PolyU) := if xb = 3 then lz0 ++ [(false, PolyU.ofLinUR pb wp)] else lz0
  let lz2 : List (Bool × PolyU) := if xc = 3 then lz1 ++ [(true, PolyU.ofLinUR qc wq)] else lz1
  let lz : List (Bool × PolyU) := if xd = 3 then lz2 ++ [(true, PolyU.ofLinUR qd wq)] else lz2
  let pz := wickLegs lz s11 s22 s12
  (px.mul py).mul pz

def primERI (a b c d : AO) (i j k l : Prim) : F :=
  let sa := shell a; let sb := shell b; let sc := shell c; let sd := shell d
  let xa := axis a; let xb := axis b; let xc := axis c; let xd := axis d
  let za := site a; let zb := site b; let zc := site c; let zd := site d
  let al := exponent sa i; let be := exponent sb j
  let ga := exponent sc k; let de := exponent sd l
  let p := al + be; let q := ga + de
  let mu1 := al * be / p; let mu2 := ga * de / q
  let zp := (al * za + be * zb) / p; let zq := (ga * zc + de * zd) / q
  let cExp := mu1 * (za - zb) ^ 2 + mu2 * (zc - zd) ^ 2
  let rho := p * q / (p + q)
  let cT := rho * (zq - zp) ^ 2
  let kAll := pairK sa sb i j * pairK sc sd k l * factorK rho
  let poly := eriPoly xa xb xc xd p q (zp - za) (zp - zb) (zq - zc) (zq - zd) (zq - zp)
  (const kAll * auxC none cExp) * poly.evalBoys cT

def two (a b c d : AO) : F :=
  total fun i => total fun j => total fun k => total fun l => primERI a b c d i j k l

end Atom

def n2AOOverlap (R : ℝ) : Mat := fun i j => (Atom.one Atom.primOverlap i j).val R
def n2AOKinetic (R : ℝ) : Mat := fun i j => (Atom.one Atom.primKinetic i j).val R
def n2AONuclear (R : ℝ) : Mat := fun i j => (Atom.one Atom.primNuclear i j).val R
def n2AOCoreH (R : ℝ) : Mat := fun i j => n2AOKinetic R i j + n2AONuclear R i j
def n2AOERI (R : ℝ) (a b c d : AO) : ℝ := (Atom.two a b c d).val R

theorem n2AOOverlap_smooth : ContDiff ℝ 1 n2AOOverlap :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (Atom.one Atom.primOverlap i j).smooth

theorem n2AOCoreH_smooth : ContDiff ℝ 1 n2AOCoreH :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    ((Atom.one Atom.primKinetic i j).smooth).add ((Atom.one Atom.primNuclear i j).smooth)

theorem n2AOERI_smooth : ContDiff ℝ 1 n2AOERI :=
  contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => contDiff_pi.mpr fun c =>
    contDiff_pi.mpr fun d => (Atom.two a b c d).smooth

-- ============================================================================
-- 6. Exact D2h SAO Basis (Matching `stage7_n2_active_mo.py:26-56` Verbatim!)
-- ============================================================================

namespace Sym
open Atom F

/-- SAO basis definitions `(a1, a2, sgn)` representing `e[a1] + sgn * e[a2]`:
  0: Ag  1s+  (e[0] + e[5])
  1: Ag  2s+  (e[1] + e[6])
  2: Ag  2pz- (e[4] - e[9])
  3: B1u 1s-  (e[0] - e[5])
  4: B1u 2s-  (e[1] - e[6])
  5: B1u 2pz+ (e[4] + e[9])
  6: B2u 2px+ (e[2] + e[7])
  7: B3u 2py+ (e[3] + e[8])
  8: B2g 2py- (e[3] - e[8])  -- py- BEFORE px-!
  9: B3g 2px- (e[2] - e[7]) -/
def saoDef : AO → AO × AO × Bool :=
  ![(0, 5, true), (1, 6, true), (4, 9, false),
    (0, 5, false), (1, 6, false), (4, 9, true),
    (2, 7, true), (3, 8, true),
    (3, 8, false), (2, 7, false)]

/-- Exact D2h character indices matching `stage7_n2_active_mo.py`:
  Ag=0, B1u=5, B2u=6, B3u=7, B2g=2, B3g=3. -/
def irrep : AO → ℕ := ![0, 0, 0, 5, 5, 5, 6, 7, 2, 3]

def swapXYSAO : AO → AO := ![0, 1, 2, 3, 4, 5, 7, 6, 9, 8]
def swapXYAO : AO → AO := ![0, 1, 3, 2, 4, 5, 6, 8, 7, 9]

def saoAllowed (i j k l : AO) : Bool :=
  (irrep i ^^^ irrep j) == (irrep k ^^^ irrep l)

def saoMat : Mat := fun a i =>
  let d := saoDef i
  (if a = d.1 then (1 : ℝ) else 0) + (if a = d.2.1 then (if d.2.2 then 1 else -1) else 0)

def select (i : AO) (f : AO → F) : F :=
  let d := saoDef i
  if d.2.2 then f d.1 + f d.2.1 else f d.1 - f d.2.1

theorem select_val (i : AO) (f : AO → F) (R : ℝ) :
    (select i f).val R = ∑ a : AO, saoMat a i * (f a).val R := by
  fin_cases i <;>
    simp [select, saoDef, saoMat, Fin.sum_univ_succ] <;> ring

def overlapF (i j : AO) : F :=
  if irrep i = irrep j then
    select (min i j) fun a => select (max i j) fun b => one primOverlap a b
  else rat 0

def coreF (i j : AO) : F :=
  if irrep i = irrep j then
    select (min i j) fun a => select (max i j) fun b => one primKinetic a b + one primNuclear a b
  else rat 0

def saoERIF (i j k l : AO) : F :=
  select i fun a => select j fun b => select k fun c => select l fun d => two a b c d

abbrev Quartet := (AO × AO) × (AO × AO)

def sort2 (a b : AO) : AO × AO := (min a b, max a b)

def sort4 (a b c d : AO) : Quartet :=
  let x := sort2 a b
  let y := sort2 c d
  if 10 * x.1.val + x.2.val ≤ 10 * y.1.val + y.2.val then (x, y) else (y, x)

end Sym

def n2SAOOverlap (R : ℝ) : Mat := fun i j => (Sym.overlapF i j).val R
def n2SAOCoreH (R : ℝ) : Mat := fun i j => (Sym.coreF i j).val R
def n2SAOERI (R : ℝ) (i j k l : AO) : ℝ := (Sym.saoERIF i j k l).val R

theorem n2SAOOverlap_smooth : ContDiff ℝ 1 n2SAOOverlap :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (Sym.overlapF i j).smooth

theorem n2SAOCoreH_smooth : ContDiff ℝ 1 n2SAOCoreH :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (Sym.coreF i j).smooth

theorem n2SAOERI_smooth : ContDiff ℝ 1 n2SAOERI :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k =>
    contDiff_pi.mpr fun l => (Sym.saoERIF i j k l).smooth

theorem n2SAOERI_eq_contraction (R : ℝ) (i j k l : AO) :
    n2SAOERI R i j k l =
      ∑ a : AO, ∑ b : AO, ∑ c : AO, ∑ d : AO,
        Sym.saoMat a i * Sym.saoMat b j * Sym.saoMat c k * Sym.saoMat d l * n2AOERI R a b c d := by
  unfold n2SAOERI Sym.saoERIF n2AOERI
  simp_rw [Sym.select_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

-- Exact 1e AO symmetry (swap, inversion, xy-swap) and SAO matrix equality
private theorem prim_symm (s t : Shell) (i j : Prim) :
    (Atom.prim s t i j).val = (Atom.prim t s j i).val := by
  unfold Atom.prim
  have hmul (a b : K) : (a * b).val = a.val * b.val := rfl
  have hrat (q : ℚ) : (K.rat q).val = (q : ℝ) := rfl
  have hsqrt (a : K) : a.sqrt.val = Real.sqrt a.val := rfl
  have hu : (4 * Atom.exponent s i * Atom.exponent t j / (Atom.exponent s i + Atom.exponent t j) ^ 2 : ℚ) =
      4 * Atom.exponent t j * Atom.exponent s i / (Atom.exponent t j + Atom.exponent s i) ^ 2 := by ring
  have hc : Atom.coefficient s i * Atom.coefficient t j = Atom.coefficient t j * Atom.coefficient s i :=
    mul_comm _ _
  split_ifs <;> simp only [hmul, hrat, hsqrt, hu, hc]
  ring

theorem pairK_symm (s t : Shell) (i j : Prim) :
    (Atom.pairK s t i j).val = (Atom.pairK t s j i).val := by
  change (Atom.prim s t i j).val * (Atom.shellNorm s).val * (Atom.shellNorm t).val =
    (Atom.prim t s j i).val * (Atom.shellNorm t).val * (Atom.shellNorm s).val
  rw [prim_symm]
  ring

def invAO : AO → AO := ![5, 6, 7, 8, 9, 0, 1, 2, 3, 4]
def invSign (a : AO) : ℝ := if Atom.axis a = 3 then -1 else 1

private theorem shell_invAO (a : AO) : Atom.shell (invAO a) = Atom.shell a := by
  fin_cases a <;> rfl

private theorem axis_invAO (a : AO) : Atom.axis (invAO a) = Atom.axis a := by
  fin_cases a <;> rfl

private theorem site_invAO (a : AO) : Atom.site (invAO a) = -Atom.site a := by
  fin_cases a <;> norm_num [Atom.site, invAO]

private theorem primOverlap_symm (a b : AO) (i j : Prim) (R : ℝ) :
    (Atom.primOverlap a b i j).val R = (Atom.primOverlap b a j i).val R := by
  unfold Atom.primOverlap
  have hK := pairK_symm (Atom.shell a) (Atom.shell b) i j
  have hp : Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j =
      Atom.exponent (Atom.shell b) j + Atom.exponent (Atom.shell a) i := add_comm _ _
  have hprod : Atom.exponent (Atom.shell a) i * Atom.exponent (Atom.shell b) j =
      Atom.exponent (Atom.shell b) j * Atom.exponent (Atom.shell a) i := mul_comm _ _
  have hsq : (Atom.site a - Atom.site b) ^ 2 = (Atom.site b - Atom.site a) ^ 2 := by ring
  have hnum : Atom.exponent (Atom.shell a) i * Atom.site a +
      Atom.exponent (Atom.shell b) j * Atom.site b =
      Atom.exponent (Atom.shell b) j * Atom.site b +
      Atom.exponent (Atom.shell a) i * Atom.site a := add_comm _ _
  have ha : Atom.axis a = 0 ∨ Atom.axis a = 1 ∨ Atom.axis a = 2 ∨ Atom.axis a = 3 := by
    fin_cases a <;> decide
  have hb : Atom.axis b = 0 ∨ Atom.axis b = 1 ∨ Atom.axis b = 2 ∨ Atom.axis b = 3 := by
    fin_cases b <;> decide
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    simp only [h1, h2, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
      and_self, and_false, false_and, or_self, or_false, false_or, ite_true, ite_false]
  all_goals simp only [F.mul_val, F.sub_val, F.rat_val, F.const_val, F.auxC_val, F.Rvar_val,
    F.R2_val, hK, hp, hprod, hsq, hnum]

theorem n2AOOverlap_symm (R : ℝ) (a b : AO) : n2AOOverlap R a b = n2AOOverlap R b a := by
  unfold n2AOOverlap Atom.one
  simp only [F.total_val]
  have h := fun i j => primOverlap_symm a b i j R
  linarith [h 0 0, h 0 1, h 0 2, h 1 0, h 1 1, h 1 2, h 2 0, h 2 1, h 2 2]

private theorem primOverlap_inv (a b : AO) (i j : Prim) (R : ℝ) :
    (Atom.primOverlap (invAO a) (invAO b) i j).val R =
      invSign a * invSign b * (Atom.primOverlap a b i j).val R := by
  unfold Atom.primOverlap invSign
  rw [shell_invAO, shell_invAO, axis_invAO, axis_invAO, site_invAO, site_invAO]
  have hsq : (-Atom.site a - -Atom.site b) ^ 2 = (Atom.site a - Atom.site b) ^ 2 := by ring
  have hzp_a : (Atom.exponent (Atom.shell a) i * -Atom.site a +
      Atom.exponent (Atom.shell b) j * -Atom.site b) /
      (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j) - -Atom.site a =
      -((Atom.exponent (Atom.shell a) i * Atom.site a +
        Atom.exponent (Atom.shell b) j * Atom.site b) /
      (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j) - Atom.site a) := by ring
  have hzp_b : (Atom.exponent (Atom.shell a) i * -Atom.site a +
      Atom.exponent (Atom.shell b) j * -Atom.site b) /
      (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j) - -Atom.site b =
      -((Atom.exponent (Atom.shell a) i * Atom.site a +
        Atom.exponent (Atom.shell b) j * Atom.site b) /
      (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j) - Atom.site b) := by ring
  have ha : Atom.axis a = 0 ∨ Atom.axis a = 1 ∨ Atom.axis a = 2 ∨ Atom.axis a = 3 := by
    fin_cases a <;> decide
  have hb : Atom.axis b = 0 ∨ Atom.axis b = 1 ∨ Atom.axis b = 2 ∨ Atom.axis b = 3 := by
    fin_cases b <;> decide
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    (simp only [h1, h2, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
      and_self, and_false, false_and, or_self, or_false, false_or, ite_true, ite_false,
      F.mul_val, F.sub_val, F.rat_val, F.const_val, F.auxC_val, F.Rvar_val, F.R2_val,
      hsq, hzp_a, hzp_b, Rat.cast_neg];
     ring)

theorem n2AOOverlap_inv (R : ℝ) (a b : AO) :
    n2AOOverlap R (invAO a) (invAO b) = invSign a * invSign b * n2AOOverlap R a b := by
  unfold n2AOOverlap Atom.one
  simp only [F.total_val]
  simp_rw [primOverlap_inv]
  ring

private theorem n2AOOverlap_axis_zero (R : ℝ) {a b : AO}
    (h : (Atom.axis a = 1 ∨ Atom.axis a = 2 ∨ Atom.axis b = 1 ∨ Atom.axis b = 2) ∧
      Atom.axis a ≠ Atom.axis b) :
    n2AOOverlap R a b = 0 := by
  have hp (i j : Prim) : (Atom.primOverlap a b i j).val R = 0 := by
    unfold Atom.primOverlap
    rcases h with ⟨h1, hne⟩
    have h00 : ¬ (Atom.axis a = 0 ∧ Atom.axis b = 0) := by omega
    have h11 : ¬ ((Atom.axis a = 1 ∧ Atom.axis b = 1) ∨ (Atom.axis a = 2 ∧ Atom.axis b = 2)) := by omega
    have h03 : ¬ (Atom.axis a = 0 ∧ Atom.axis b = 3) := by omega
    have h30 : ¬ (Atom.axis a = 3 ∧ Atom.axis b = 0) := by omega
    have h33 : ¬ (Atom.axis a = 3 ∧ Atom.axis b = 3) := by omega
    simp [h00, h11, h03, h30, h33]
  unfold n2AOOverlap Atom.one
  simp [F.total_val, hp]

theorem n2SAOOverlap_eq_transform (R : ℝ) :
    n2SAOOverlap R = Sym.saoMatᵀ * n2AOOverlap R * Sym.saoMat := by
  ext i j
  have h1 : (Sym.saoMatᵀ * n2AOOverlap R * Sym.saoMat) i j =
      ∑ a : AO, ∑ b : AO, Sym.saoMat a i * Sym.saoMat b j * n2AOOverlap R a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1]
  unfold n2SAOOverlap Sym.overlapF
  split_ifs with hij
  · simp_rw [Sym.select_val, Finset.mul_sum]
    rcases le_total i j with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold n2AOOverlap; ring
    · rw [min_eq_right hle, max_eq_left hle, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [n2AOOverlap_symm R a b]
      unfold n2AOOverlap; ring
  · have hselect : ∑ a : AO, ∑ b : AO, Sym.saoMat a i * Sym.saoMat b j * n2AOOverlap R a b =
        (Sym.select i fun a => Sym.select j fun b => Atom.one Atom.primOverlap a b).val R := by
      simp_rw [Sym.select_val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold n2AOOverlap; ring
    rw [hselect, F.rat_val, Rat.cast_zero]
    symm
    have h_inv_self : ∀ a : AO, invAO (invAO a) = a := by decide
    have hsao_inv : ∀ k : AO, (Sym.saoDef k).2.1 = invAO (Sym.saoDef k).1 := by decide
    have hsign_val (k : AO) :
        (if (Sym.saoDef k).2.2 then (1 : ℝ) else -1) * invSign (Sym.saoDef k).1 =
          if Sym.irrep k = 0 ∨ Sym.irrep k = 6 ∨ Sym.irrep k = 7 then 1 else -1 := by
      fin_cases k <;> simp [Sym.saoDef, invSign, Atom.axis, Sym.irrep]
    let d1 := Sym.saoDef i; let d2 := Sym.saoDef j
    let s1 : ℝ := if d1.2.2 then 1 else -1
    let s2 : ℝ := if d2.2.2 then 1 else -1
    have hexpand : (Sym.select i fun a => Sym.select j fun b => Atom.one Atom.primOverlap a b).val R =
        n2AOOverlap R d1.1 d2.1 + s2 * n2AOOverlap R d1.1 (invAO d2.1) +
        s1 * n2AOOverlap R (invAO d1.1) d2.1 + s1 * s2 * n2AOOverlap R (invAO d1.1) (invAO d2.1) := by
      unfold Sym.select
      dsimp only [d1, d2, s1, s2]
      rw [hsao_inv i, hsao_inv j]
      cases (Sym.saoDef i).2.2 <;> cases (Sym.saoDef j).2.2 <;>
        simp [n2AOOverlap] <;> ring
    rw [hexpand]
    by_cases hax : (Atom.axis d1.1 = 1 ∨ Atom.axis d1.1 = 2 ∨ Atom.axis d2.1 = 1 ∨ Atom.axis d2.1 = 2) ∧
        Atom.axis d1.1 ≠ Atom.axis d2.1
    · have h1' := n2AOOverlap_axis_zero R hax
      have h2' := n2AOOverlap_axis_zero R (a := d1.1) (b := invAO d2.1) (by simpa [axis_invAO] using hax)
      have h3' := n2AOOverlap_axis_zero R (a := invAO d1.1) (b := d2.1) (by simpa [axis_invAO] using hax)
      have h4' := n2AOOverlap_axis_zero R (a := invAO d1.1) (b := invAO d2.1) (by simpa [axis_invAO] using hax)
      rw [h1', h2', h3', h4']; ring
    · -- Same transverse character, so opposite gerade/ungerade parity!
      have hopp : (s1 * invSign d1.1) * (s2 * invSign d2.1) = -1 := by
        dsimp only [s1, s2, d1, d2]
        rw [hsign_val i, hsign_val j]
        have opposite : ∀ a b : AO, Sym.irrep a ≠ Sym.irrep b →
            ¬ ((Atom.axis (Sym.saoDef a).1 = 1 ∨ Atom.axis (Sym.saoDef a).1 = 2 ∨
                Atom.axis (Sym.saoDef b).1 = 1 ∨ Atom.axis (Sym.saoDef b).1 = 2) ∧
                Atom.axis (Sym.saoDef a).1 ≠ Atom.axis (Sym.saoDef b).1) →
            ¬ ((Sym.irrep a = 0 ∨ Sym.irrep a = 6 ∨ Sym.irrep a = 7) ↔
               (Sym.irrep b = 0 ∨ Sym.irrep b = 6 ∨ Sym.irrep b = 7)) := by decide +kernel
        have hn := opposite i j hij hax
        split_ifs <;> norm_num <;> tauto
      have hinv1 := n2AOOverlap_inv R d1.1 d2.1
      have hinv2 : n2AOOverlap R (invAO d1.1) d2.1 =
          invSign d1.1 * invSign d2.1 * n2AOOverlap R d1.1 (invAO d2.1) := by
        have h := n2AOOverlap_inv R (invAO d1.1) d2.1
        rw [h_inv_self] at h
        have hsi : invSign (invAO d1.1) = invSign d1.1 := by unfold invSign; rw [axis_invAO]
        have hs1sq : invSign d1.1 * invSign d1.1 = 1 := by unfold invSign; split_ifs <;> norm_num
        have hs2sq : invSign d2.1 * invSign d2.1 = 1 := by unfold invSign; split_ifs <;> norm_num
        rw [hsi] at h
        have hprod_sq : (invSign d1.1 * invSign d2.1) * (invSign d1.1 * invSign d2.1) = 1 := by
          calc (invSign d1.1 * invSign d2.1) * (invSign d1.1 * invSign d2.1)
              = (invSign d1.1 * invSign d1.1) * (invSign d2.1 * invSign d2.1) := by ring
            _ = 1 := by rw [hs1sq, hs2sq, mul_one]
        calc n2AOOverlap R (invAO d1.1) d2.1
            = 1 * n2AOOverlap R (invAO d1.1) d2.1 := (one_mul _).symm
          _ = (invSign d1.1 * invSign d2.1) *
                (invSign d1.1 * invSign d2.1 * n2AOOverlap R (invAO d1.1) d2.1) := by
              rw [← mul_assoc, hprod_sq]
          _ = invSign d1.1 * invSign d2.1 * n2AOOverlap R d1.1 (invAO d2.1) := by rw [← h]
      have hs2sq : s2 * s2 = 1 := by dsimp only [s2]; split_ifs <;> norm_num
      have hs12 : s1 * invSign d1.1 * invSign d2.1 = -s2 := by
        have hm : (s1 * invSign d1.1 * invSign d2.1) * s2 = -1 := by linarith [hopp]
        calc s1 * invSign d1.1 * invSign d2.1
            = (s1 * invSign d1.1 * invSign d2.1) * (s2 * s2) := by rw [hs2sq, mul_one]
          _ = ((s1 * invSign d1.1 * invSign d2.1) * s2) * s2 := by ring
          _ = -s2 := by rw [hm]; ring
      rw [hinv1, hinv2]
      linear_combination (n2AOOverlap R d1.1 d2.1) * hopp +
        (n2AOOverlap R d1.1 (invAO d2.1)) * hs12

theorem n2SAOOverlap_symm (R : ℝ) (i j : AO) : n2SAOOverlap R i j = n2SAOOverlap R j i := by
  rw [n2SAOOverlap_eq_transform]
  have hT : (Sym.saoMatᵀ * n2AOOverlap R * Sym.saoMat)ᵀ =
      Sym.saoMatᵀ * n2AOOverlap R * Sym.saoMat := by
    have hAO : (n2AOOverlap R)ᵀ = n2AOOverlap R := by
      ext a b; exact n2AOOverlap_symm R b a
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAO, Matrix.mul_assoc]
  exact congrFun (congrFun hT j) i

theorem n2SAOCoreH_symm (R : ℝ) (i j : AO) : n2SAOCoreH R i j = n2SAOCoreH R j i := by
  by_cases h : Sym.irrep i = Sym.irrep j
  · simp [n2SAOCoreH, Sym.coreF, h, min_comm, max_comm]
  · have h' : Sym.irrep j ≠ Sym.irrep i := Ne.symm h
    simp [n2SAOCoreH, Sym.coreF, h, h']

-- ============================================================================
-- 7. Positive Cholesky Factors L and Inverse Transpose L^{-T}
-- ============================================================================

namespace Bank

-- BEGIN MODEL DATA
def overlapEnv : SubInt → AO → AO → PolyEnv := ![
  ![
    ![unpack 0x7fffffffbe74bc70575380000001d627da6eda5f7ffffff65ce32155aea4800000279ae78e1fcaa37fffff870f4a3addbd9580000103b77f738124167ffffea000fdd0c6d0d6820000e35ac8b2430b13 0x80000000000000001df97fffffffffffffff56398000000000000001c336800000000000000562c37fffffffffffff60dc118000000000000ed4f2b07ffffffffffeee6fa46280000000000dd7d19ff5, unpack 0x8000000018a9168af0377ffffffe4b503e518bfc8000000dbc255c9e0d618000000381af42ccb1547ffff8c44589c8928ec68000894c886c49b7ea7b7ffa4834a7c47a6504b980934f38da1f8684873f 0x8000000000000000008f800000000000000006b07fffffffffffffff6839800000000000000848607fffffffffffff9ce800800000000000047a29657fffffffffffd75493fd7fffffffffff92f73bff, unpack 0x7fffffff927165e13dc77fffffff6fecbf813e0180000038df0148ad60807ffffe66e2552af2d9497ffff762b186df8dc5128001026d12ca8a7b28b67ff61d6fa8dd3dbb0c8c802d0b8f95a739a84bab 0x7ffffffffffffffff15280000000000000003502800000000000000094597fffffffffffffdac8b08000000000000364a4b77fffffffffffd55c4ceb80000000000078d4aba7800000000010ff162ddc, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x8000000018a9168af0377ffffffe4b503e518bfc8000000dbc255c9e0d618000000381af42ccb1547ffff8c44589c8928ec68000894c886c49b7ea7b7ffa4834a7c47a6504b980934f38da1f8684873f 0x8000000000000000008f800000000000000006b07fffffffffffffff6839800000000000000848607fffffffffffff9ce800800000000000047a29657fffffffffffd75493fd7fffffffffff92f73bff, unpack 0x7ffffffff7de60ed9b0d80000000aa47abef6fbb80000000acc3379c36247fffff104b1ba4e50e8f80000cc79360011a1dda8000a80422bd742aa3537fe58332a10ebebde33d82e8ab0c1bfac1be8d9c 0x80000000000000000035800000000000000001157fffffffffffffffce5a80000000000000024a157ffffffffffffffbd9767ffffffffffffe96c9498000000000001bc1d98b7fffffffffff746ac2e6, unpack 0x7ffffffff5f2d8d4cc0a800000018b856989c9287ffffff257689016677b7ffffed6b63f71613291800024205efb801f99337fff035af4e8c98c71887ff12d457a21e7b1fa3780e43196c7d9541e2dfb 0x7ffffffffffffffffe0f80000000000000000f9f80000000000000006fb67ffffffffffffff2329e800000000000005f752c80000000000001ca88077fffffffffffdbe9d0c08000000000004e6cd105, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x7fffffff927165e13dc77fffffff6fecbf813e0180000038df0148ad60807ffffe66e2552af2d9497ffff762b186df8dc5128001026d12ca8a7b28b67ff61d6fa8dd3dbb0c8c802d0b8f95a739a84bab 0x7ffffffffffffffff15280000000000000003502800000000000000094597fffffffffffffdac8b08000000000000364a4b77fffffffffffd55c4ceb80000000000078d4aba7800000000010ff162ddc, unpack 0x7ffffffff5f2d8d4cc0a800000018b856989c9287ffffff257689016677b7ffffed6b63f71613291800024205efb801f99337fff035af4e8c98c71887ff12d457a21e7b1fa3780e43196c7d9541e2dfb 0x7ffffffffffffffffe0f80000000000000000f9f80000000000000006fb67ffffffffffffff2329e800000000000005f752c80000000000001ca88077fffffffffffdbe9d0c08000000000004e6cd105, unpack 0x800000002162ae89d2a380000006a8d08519e52e7fffff9c5177a7836d4d80000002b213f6a164c98000455965e2613668a47ffc5525a19180cb72e3800905d24c7c6738cb4182a2080fbf932a573fff 0x8000000000000000042b7fffffffffffffff63308000000000000004ada7800000000000002210577ffffffffffffc004de4800000000000199e157980000000000105c2f5697fffffffffe85ffbd3c3, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x80000000418b438fa8ad7ffffffe29d8259125a180000009a31cdeaa515c7fffffd8651871e0355d80000078f0b5c522426b7ffffefc48808c7edbea8000015fff022f392f2a81ffff1ca5374dbcf479 0x7fffffffffffffffe2078000000000000000a9c77ffffffffffffffe3cca7ffffffffffffffa9d3d800000000000009f23ef7ffffffffffff12b0d5080000000000111905b9e7ffffffffff2282e600b, unpack 0x7fffffffe756e9750fc980000001b4afc1ae74047ffffff243daa361f29f7ffffffc7e50bd334eac8000073bba76376d713a7fff76b37793b64815858005b7cb583b859afb47805d5e8495a18e30b3b1 0x7fffffffffffffffff717ffffffffffffffff950800000000000000097c77ffffffffffffff7b7a0800000000000006318007ffffffffffffb85d69b80000000000028ab6c038000000000006d08c401, unpack 0x800000006d8e9a1ec239800000009013407ec1ff7fffffc720feb7529f80800001991daad50d26b78000089d4e7920723aee7ffefd92ed357584d74a8009e2905722c244f3747fd2f4706a58c657b455 0x80000000000000000eae7fffffffffffffffcafe7fffffffffffffff6ba7800000000000002537507ffffffffffffc9b5b498000000000002aa3b3157fffffffffff872b54597fffffffffef00e9d224, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffe756e9750fc980000001b4afc1ae74047ffffff243daa361f29f7ffffffc7e50bd334eac8000073bba76376d713a7fff76b37793b64815858005b7cb583b859afb47805d5e8495a18e30b3b1 0x7fffffffffffffffff717ffffffffffffffff950800000000000000097c77ffffffffffffff7b7a0800000000000006318007ffffffffffffb85d69b80000000000028ab6c038000000000006d08c401, unpack 0x8000000008219f1264f37fffffff55b8541090457fffffff533cc863c9dc800000efb4e45b1af1717ffff3386c9ffee5e2267fff57fbdd428bd55cad801a7ccd5ef141421cc3811754f3e4053e4171e8 0x7fffffffffffffffffcb7ffffffffffffffffeeb800000000000000031a67ffffffffffffffdb5eb8000000000000004268a800000000000016936b77fffffffffffe43e26758000000000008b953d1a, unpack 0x800000000a0d272b33f67ffffffe747a967636d88000000da8976fe998858000012949c08e9ecd6f7fffdbdfa1047fe066cd8000fca50b1736738e78800ed2ba85de184e05c97f1bce693826abe1d205 0x800000000000000001f17ffffffffffffffff0617fffffffffffffff904a800000000000000dcd627fffffffffffffa08ad47ffffffffffffe3577f980000000000024162f407fffffffffffb1932efb, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x800000006d8e9a1ec239800000009013407ec1ff7fffffc720feb7529f80800001991daad50d26b78000089d4e7920723aee7ffefd92ed357584d74a8009e2905722c244f3747fd2f4706a58c657b455 0x80000000000000000eae7fffffffffffffffcafe7fffffffffffffff6ba7800000000000002537507ffffffffffffc9b5b498000000000002aa3b3157fffffffffff872b54597fffffffffef00e9d224, unpack 0x800000000a0d272b33f67ffffffe747a967636d88000000da8976fe998858000012949c08e9ecd6f7fffdbdfa1047fe066cd8000fca50b1736738e78800ed2ba85de184e05c97f1bce693826abe1d205 0x800000000000000001f17ffffffffffffffff0617fffffffffffffff904a800000000000000dcd627fffffffffffffa08ad47ffffffffffffe3577f980000000000024162f407fffffffffffb1932efb, unpack 0x7fffffffde9d51762d5d7ffffff9572f7ae61ad280000063ae88587c92b37ffffffd4dec095e9b377fffbaa69a1d9ec9975c8003aada5e6e7f348d1d7ff6fa2db38398c734bf815df7f0406cd5a8bf5d 0x7ffffffffffffffffbd580000000000000009cd07ffffffffffffffb52597fffffffffffffddefa980000000000003ffb21c7fffffffffffe661ea877ffffffffffefa3d0a97800000000017a0042c3d, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffff271e94a79a57fffffffc052817ef596800000140058834fdd547ffffef4f459dcbc50a67ffffc8fe6372cf561da800166c28294dfc8d6017fe8d0bb3b5f14f5dc738292e57743ffef37834b 0x8000000000000000007f800000000000000003d27fffffffffffffff7922800000000000000462fc800000000000001afa0a7ffffffffffffc454ce78000000000001761e88380000000000169799911, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffff271e94a79a57fffffffc052817ef596800000140058834fdd547ffffef4f459dcbc50a67ffffc8fe6372cf561da800166c28294dfc8d6017fe8d0bb3b5f14f5dc738292e57743ffef37834b 0x8000000000000000007f800000000000000003d27fffffffffffffff7922800000000000000462fc800000000000001afa0a7ffffffffffffc454ce78000000000001761e88380000000000169799911, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000000d8e16b5865b800000003fad7e810a6a7fffffebffa77cb022ac8000010b0ba62343af5a8000037019c8d30a9e267ffe993d7d6b203729ff80172f44c4a0eb0a238d816d1a88bc0010c87c11 0x7fffffffffffffffff817ffffffffffffffffc2e800000000000000086de7ffffffffffffffb9d047fffffffffffffe505f680000000000003bab3197fffffffffffe89e177d7ffffffffffe968666ef, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000000d8e16b5865b800000003fad7e810a6a7fffffebffa77cb022ac8000010b0ba62343af5a8000037019c8d30a9e267ffe993d7d6b203729ff80172f44c4a0eb0a238d816d1a88bc0010c87c11 0x7fffffffffffffffff817ffffffffffffffffc2e800000000000000086de7ffffffffffffffb9d047fffffffffffffe505f680000000000003bab3197fffffffffffe89e177d7ffffffffffe968666ef]],
  ![
    ![unpack 0x7ffffffff633f40995e18000000036cce92205127fffffff1e37f90db40080000002fcf33cbd11aa7ffffff84de32b5f2e578000000e24f4a1e8a2907fffffef622b3d6b6e848200000966cdeb388902 0x7ffffffffffffffffe89800000000000000004e28000000000000000283880000000000000007dc67fffffffffffffae855f800000000000066ac6107fffffffffffb0e78372800000000002ca0e2e04, unpack 0x800000000fdfc445968d7fffffff63dd7366033380000000e4508f8243798000003f94685b9b21d47ffffa14a2ca97651c688000628a73206a04bec07ffc0af7d83b0be9ba9f808a1adc9bd19323b1e2 0x7fffffffffffffffffeb800000000000000001957fffffffffffffffe5b580000000000000011aa07ffffffffffffff173a680000000000000dcbf3e800000000000002dae937ffffffffffe91fc94c8, unpack 0x80000000060d1fdaf3327ffffffcfc5b70fe4e398000001d9cfd39f251058000001c49a79a79cd477ffff25a54838100edcc8000bbde72753a9a92f47ff98049d6d92652f24c801d78ee6427c1a97110 0x80000000000000000099800000000000000002e2800000000000000070ce7fffffffffffffecb9ae80000000000000fbfc9f80000000000000bd23f17fffffffffff35c09921800000000009ac3207f8, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x800000000fdfc445968d7fffffff63dd7366033380000000e4508f8243798000003f94685b9b21d47ffffa14a2ca97651c688000628a73206a04bec07ffc0af7d83b0be9ba9f808a1adc9bd19323b1e2 0x7fffffffffffffffffeb800000000000000001957fffffffffffffffe5b580000000000000011aa07ffffffffffffff173a680000000000000dcbf3e800000000000002dae937ffffffffffe91fc94c8, unpack 0x7ffffffff8a2003948198000000039707123574a80000005c0932c9e7f947fffff3358ce6b98a581800005fc323c10af22528000dd995c1d2a16ddf77fe87caa08d0741208cb82b87cb01014718ef284 0x7fffffffffffffffffeb800000000000000000fa7ffffffffffffffffb787fffffffffffffffbdf5800000000000000a35067fffffffffffff3c7cb3800000000000053747578000000000007dd0a020, unpack 0x7ffffffff36a33f6d38b80000000f8dedaa8c0678000000104f079fdf3a17ffffe9f3432c1b662ff80001a02c113dc9f5ed07fffb74a48960c996c397feecebb2b169588e51880c4fe07573afa798163 0x800000000000000000267ffffffffffffffff88680000000000000004f3880000000000000006be67fffffffffffffd0b117800000000000016383d38000000000000cd178497fffffffffff9d32cda5, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x80000000060d1fdaf3327ffffffcfc5b70fe4e398000001d9cfd39f251058000001c49a79a79cd477ffff25a54838100edcc8000bbde72753a9a92f47ff98049d6d92652f24c801d78ee6427c1a97110 0x80000000000000000099800000000000000002e2800000000000000070ce7fffffffffffffecb9ae80000000000000fbfc9f80000000000000bd23f17fffffffffff35c09921800000000009ac3207f8, unpack 0x7ffffffff36a33f6d38b80000000f8dedaa8c0678000000104f079fdf3a17ffffe9f3432c1b662ff80001a02c113dc9f5ed07fffb74a48960c996c397feecebb2b169588e51880c4fe07573afa798163 0x800000000000000000267ffffffffffffffff88680000000000000004f3880000000000000006be67fffffffffffffd0b117800000000000016383d38000000000000cd178497fffffffffff9d32cda5, unpack 0x7fffffffbe25725e5cfb8000000519826f6643587fffffe5b08d4c376e0f7ffffdb5cb2917942bc380003acc2d9b454c19b07ffdcf0eb9d30b2305d87ffdd740d29ccf08b84582a7b6f332629db2ef51 0x800000000000000002ad80000000000000000aca7ffffffffffffffdc0b7800000000000001969937ffffffffffffff0a8e67ffffffffffff152526c800000000000e2a63d3b7ffffffffffd1da28edf, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x8000000009cc0bf66a1f7fffffffc93316ddfaee80000000e1c806f24c007ffffffd030cc342ee5680000007b21cd4a0d1a97ffffff1db0b5e175d70800000109dd4c294917c81fffff6993214c7768a 0x800000000000000001777ffffffffffffffffb1e7fffffffffffffffd7c87fffffffffffffff823a80000000000000517aa17ffffffffffff99539f08000000000004f187c8e7ffffffffffd35f1d1fc, unpack 0x7ffffffff0203bba6973800000009c228c99fccc7fffffff1baf707dbc877fffffc06b97a464ddca800005eb5d35689ae3987fff9d758cdf95fb415e8003f50827c4f4164561806692e0d3ef8191890d 0x800000000000000000157ffffffffffffffffe6c80000000000000001a4b7ffffffffffffffee562800000000000000e8c5a7fffffffffffff2340c47fffffffffffffd2516d8000000000016e036b39, unpack 0x7ffffffff9f2e0250cce8000000303a48f01b1c77fffffe26302c60daefb7fffffe3b658658632b980000da5ab7c7eff12347fff44218d8ac5656d0c80067fb62926d9ad0db47fe287119bd83e568ef0 0x7fffffffffffffffff677ffffffffffffffffd1e7fffffffffffffff8f32800000000000001346527fffffffffffff0403617fffffffffffff42dc0f800000000000ca3f66df7ffffffffff653cdf808, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffff0203bba6973800000009c228c99fccc7fffffff1baf707dbc877fffffc06b97a464ddca800005eb5d35689ae3987fff9d758cdf95fb415e8003f50827c4f4164561806692e0d3ef8191890d 0x800000000000000000157ffffffffffffffffe6c80000000000000001a4b7ffffffffffffffee562800000000000000e8c5a7fffffffffffff2340c47fffffffffffffd2516d8000000000016e036b39, unpack 0x80000000075dffc6b7e77fffffffc68f8edca8b67ffffffa3f6cd361806c800000cca73194675a7f7ffffa03cdc3ef50ddae7fff2266a3e2d5e9220980178355f72f8bedf7358147834fefeb8e710d00 0x800000000000000000157fffffffffffffffff06800000000000000004888000000000000000420b7ffffffffffffff5cafa80000000000000c3834d7ffffffffffffac8b8a97fffffffffff822f5fe0, unpack 0x800000000c95cc092c757fffffff072125573f997ffffffefb0f86020c5f80000160cbcd3e499d017fffe5fd3eec2360a130800048b5b769f36693c780113144d4e96a771ae87f3b01f8a8c505867e9d 0x7fffffffffffffffffda8000000000000000077a7fffffffffffffffb0c87fffffffffffffff941a800000000000002f4ee97ffffffffffffe9c7c2d7ffffffffffff32e87b780000000000062cd325b, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffff9f2e0250cce8000000303a48f01b1c77fffffe26302c60daefb7fffffe3b658658632b980000da5ab7c7eff12347fff44218d8ac5656d0c80067fb62926d9ad0db47fe287119bd83e568ef0 0x7fffffffffffffffff677ffffffffffffffffd1e7fffffffffffffff8f32800000000000001346527fffffffffffff0403617fffffffffffff42dc0f800000000000ca3f66df7ffffffffff653cdf808, unpack 0x800000000c95cc092c757fffffff072125573f997ffffffefb0f86020c5f80000160cbcd3e499d017fffe5fd3eec2360a130800048b5b769f36693c780113144d4e96a771ae87f3b01f8a8c505867e9d 0x7fffffffffffffffffda8000000000000000077a7fffffffffffffffb0c87fffffffffffffff941a800000000000002f4ee97ffffffffffffe9c7c2d7ffffffffffff32e87b780000000000062cd325b, unpack 0x8000000041da8da1a3057ffffffae67d9099bca88000001a4f72b3c891f18000024a34d6e86bd43d7fffc533d264bab3e650800230f1462cf4dcfa28800228bf2d6330f747bb8158490ccd9d624d100b 0x7ffffffffffffffffd537ffffffffffffffff53680000000000000023f497fffffffffffffe6966d800000000000000f571a8000000000000eadad947fffffffffff1d59c2c5800000000002e25d7121, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffffe7a9d328d237fffffff5c98f7a22d138000000e3171d95d29f37fffff9cd7b194543f137ffff734bca6bceb29268001410f8b32fd965b257fedf53d6965dc6c911b826b5e254e212f8e73b2 0x7fffffffffffffffffc5800000000000000002cb7ffffffffffffffffe6d7ffffffffffffffe23c3800000000000001d96807fffffffffffff9332ef7fffffffffffefd01991800000000001483fea6c, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffffe7a9d328d237fffffff5c98f7a22d138000000e3171d95d29f37fffff9cd7b194543f137ffff734bca6bceb29268001410f8b32fd965b257fedf53d6965dc6c911b826b5e254e212f8e73b2 0x7fffffffffffffffffc5800000000000000002cb7ffffffffffffffffe6d7ffffffffffffffe23c3800000000000001d96807fffffffffffff9332ef7fffffffffffefd01991800000000001483fea6c, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x80000000018562cd72dd80000000a367085dd2ed7ffffff1ce8e26a2d60d80000063284e6babc0ed800008cb43594314d6da7ffebef074cd0269a4db80120ac2969a23936ee58194a1dab1ded0718baa 0x8000000000000000003b7ffffffffffffffffd35800000000000000001938000000000000001dc3d7fffffffffffffe26980800000000000006ccd11800000000000102fe66f7ffffffffffeb7c01594, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x80000000018562cd72dd80000000a367085dd2ed7ffffff1ce8e26a2d60d80000063284e6babc0ed800008cb43594314d6da7ffebef074cd0269a4db80120ac2969a23936ee58194a1dab1ded0718baa 0x8000000000000000003b7ffffffffffffffffd35800000000000000001938000000000000001dc3d7fffffffffffffe26980800000000000006ccd11800000000000102fe66f7ffffffffffeb7c01594]]]

def coreEnv : SubInt → AO → AO → PolyEnv := ![
  ![
    ![unpack 0x8000000a4d4ece4e86637fffffab34744df7859c8000027a5d56008d4a067fffeb76fde0dd1a4b1f8000d235a2e6792f50847ff5f80ce7e58925756780835d0ce32f5225102748c944197e6416b2f878 0x7ffffffffffffffb0f198000000000000042b56e7ffffffffffffe6bf4e47fffffffffffffd59cc18000000000006f0fc6b27ffffffffffa1ed94b6580000000003c565321bd7ffffffffdba8a218a8a, unpack 0x7ffffffde4040c48b27380000021b26fef4075677fffff5c9b876061e7c27ffff4bfa08f2a9234c080013e6b623a41e9805c7fece8b5a7f0306bc91780c2ee93dfdbd7fe81a8706190f283ab7dbd2a88 0x7fffffffffffffffa04d7ffffffffffffffea7cf800000000000002f6ac87ffffffffffffe377320800000000000092bf62a7fffffffffffd3a7114b800000000001cb05306680000000000f1f20350e, unpack 0x8000000afbac367f0b1a80000019dbeb5502c8f87ffffa78279557eb33ec80001d6e07405310b8788001852230e76c7b9b687fe02a77cb8316916d658121c3c4d576499160687afba74f65c49857909f 0x8000000000000003fbee7fffffffffffffebc6077fffffffffffff7fb4ba8000000000000dd102d77fffffffffff69e94a73800000000003ae70a144800000000009e511c46f7ffffffffdb389bfcb18, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x7ffffffde4040c48b27380000021b26fef4075677fffff5c9b876061e7c27ffff4bfa08f2a9234c080013e6b623a41e9805c7fece8b5a7f0306bc91780c2ee93dfdbd7fe81a8706190f283ab7dbd2a88 0x7fffffffffffffffa04d7ffffffffffffffea7cf800000000000002f6ac87ffffffffffffe377320800000000000092bf62a7fffffffffffd3a7114b800000000001cb05306680000000000f1f20350e, unpack 0x7fffffff885cc6d8c77c8000001167f807341e8d7ffffea139f5c080e0ae800010e587306e0d377480000bb5404c35bb1f547fe9447659b3704c18f081cde0ab0f36284fdf7a63593d67d29be8f67b5d 0x800000000000000005307fffffffffffffff9db78000000000000006002e7fffffffffffffaeacde80000000000003462c567fffffffffffe3dfd0d280000000000105c9f6167ffffffffffb4fa24ad7, unpack 0x800000028dc4b537bb8d800000005f529bfec0f97ffffddd1b21b0e1faee800028c858e976dc0bb47ffe8f892383e1b6edea7ffacb3066da404107f58145b8e52eddf83c5e477441a7a3548f16f32921 0x7ffffffffffffffffed48000000000000000f18b7ffffffffffffff446b580000000000000b4e5137ffffffffffff536140b800000000000565215e48000000000025da6cd4a7fffffffff941add56ab, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x8000000afbac367f0b1a80000019dbeb5502c8f87ffffa78279557eb33ec80001d6e07405310b8788001852230e76c7b9b687fe02a77cb8316916d658121c3c4d576499160687afba74f65c49857909f 0x8000000000000003fbee7fffffffffffffebc6077fffffffffffff7fb4ba8000000000000dd102d77fffffffffff69e94a73800000000003ae70a144800000000009e511c46f7ffffffffdb389bfcb18, unpack 0x800000028dc4b537bb8d800000005f529bfec0f97ffffddd1b21b0e1faee800028c858e976dc0bb47ffe8f892383e1b6edea7ffacb3066da404107f58145b8e52eddf83c5e477441a7a3548f16f32921 0x7ffffffffffffffffed48000000000000000f18b7ffffffffffffff446b580000000000000b4e5137ffffffffffff536140b800000000000565215e48000000000025da6cd4a7fffffffff941add56ab, unpack 0x80000000b500007df6aa7fffffc7af6c73cf5a3480000129c343edec3e4b80002a98eb1dc93263b47ffca32dc42e32163a57801444a9ea769a628ca780bd57c85809c88d68b3675449771975fd2dfc7d 0x80000000000000014c1a7ffffffffffffff765aa7fffffffffffffb790778000000000000675297e7fffffffffffe46bfc377ffffffffffed6ba6a6b80000000000ac96093ad8000000000294f3631eb, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffff8cd78ba2c88c18000002b6d5e2cedce507fffffa6a3c9438d5b507ffff82b0077e08d1fed8000a7ca1f68dcea24847ff65b3c1f8ef192af888082cb88fcc24761457748c9a93f036841865628 0x80000000000000050b6f7fffffffffffffbbe90280000000000001a6a78e7fffffffffffff3265cf7fffffffffff9dd8e78a8000000000053524e3407fffffffffcc9d9d94d58000000001ce2a8227ca, unpack 0x80000002d68e3a4b25ae7fffffd4950dd74e28d1800001237c65d68344888000049588250640b1b17fff1a6cb0111e45b1d8800e7778e59df8cc6fef7f7aaf6a1aad6ca41e12762a91d671d767393c1f 0x80000000000000003e5a800000000000000224d17fffffffffffffcd9e3680000000000001b6d04f7ffffffffffff91787aa8000000000000737282f8000000000004341ef807fffffffffd500050bd7, unpack 0x7ffffff5b7f14f8329617fffffddf15fd79fbf07800005e429110ffa9ec57fffde90de6ade68ef367ffea58e0175b54352ee801e2aed196d42853d217eed09d2220da74b2cb984a1b929d6c7274533b5 0x7ffffffffffffffbc97b8000000000000015ac24800000000000007a5d957ffffffffffff21d261980000000000099158bb17ffffffffffc21ec01967ffffffffff88d75ea5680000000022e5b0178f6, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x80000002d68e3a4b25ae7fffffd4950dd74e28d1800001237c65d68344888000049588250640b1b17fff1a6cb0111e45b1d8800e7778e59df8cc6fef7f7aaf6a1aad6ca41e12762a91d671d767393c1f 0x80000000000000003e5a800000000000000224d17fffffffffffffcd9e3680000000000001b6d04f7ffffffffffff91787aa8000000000000737282f8000000000004341ef807fffffffffd500050bd7, unpack 0x7fffffff07297cfa65818000000443d5a3cf533e8000008ac05eae7bc67a7ffff1a1882879e831a48000675a8f42d2bf25d280098adcfabce1cf325d7f1de8ba5ec2066d4131762d3224a9c28ad73bd4 0x800000000000000009937fffffffffffffffa38680000000000000019b127ffffffffffffffc68d680000000000001147ee87fffffffffffec85fced7fffffffffff9dc3b2a380000000001fbec3ddf0, unpack 0x7ffffffc262b0a572d7380000026e7bab6e8c73b80000040d067868820517fffe2a833592413ef698001a4954cf4142452107ffb90bcf0a59ede0ff17f4843b683729cc7fccb8730201df1b868143434 0x80000000000000000b208000000000000001639d7fffffffffffffe26a9a80000000000000bd331c80000000000008467a037fffffffffff188db7a480000000000736436ed6800000000033bb91befe, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffff5b7f14f8329617fffffddf15fd79fbf07800005e429110ffa9ec57fffde90de6ade68ef367ffea58e0175b54352ee801e2aed196d42853d217eed09d2220da74b2cb984a1b929d6c7274533b5 0x7ffffffffffffffbc97b8000000000000015ac24800000000000007a5d957ffffffffffff21d261980000000000099158bb17ffffffffffc21ec01967ffffffffff88d75ea5680000000022e5b0178f6, unpack 0x7ffffffc262b0a572d7380000026e7bab6e8c73b80000040d067868820517fffe2a833592413ef698001a4954cf4142452107ffb90bcf0a59ede0ff17f4843b683729cc7fccb8730201df1b868143434 0x80000000000000000b208000000000000001639d7fffffffffffffe26a9a80000000000000bd331c80000000000008467a037fffffffffff188db7a480000000000736436ed6800000000033bb91befe, unpack 0x7ffffffef873288c2c048000007e5c384956662d7ffffb4ed723ce5582fe7fffe77b6b83c454da6f8003f897536aad8084c37fd709780ccbc572ca5b80877d8c15ca3f03c337757e9bf22959f116e90a 0x7fffffffffffffff84b0800000000000000e6f497fffffffffffff87879c800000000000028b50cb7fffffffffffef4f09c37fffffffffffb837a07b800000000019beb335957ffffffffea75b450a6a, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000001f685a09d40e8000000c39f7c54950f27ffffeed48fcb65c4eba8000058af8dbfb5cbfa38000c954a3f606e90b967fe8e67308a90ce4960d814495e1d0ba7b1badd56b2d5f900a0cef648232 0x80000000000000000a5c800000000000000056347ffffffffffffff96672800000000000002c54717ffffffffffffec6949c80000000000013f4eadb7fffffffffffba8a0aa97ffffffffff211d71088, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000001f685a09d40e8000000c39f7c54950f27ffffeed48fcb65c4eba8000058af8dbfb5cbfa38000c954a3f606e90b967fe8e67308a90ce4960d814495e1d0ba7b1badd56b2d5f900a0cef648232 0x80000000000000000a5c800000000000000056347ffffffffffffff96672800000000000002c54717ffffffffffffec6949c80000000000013f4eadb7fffffffffffba8a0aa97ffffffffff211d71088, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffff86f96ca50c497ffffffa042957fe7a33800000db603173413d127ffff93fc20efc1655cd7fff97c8d6feed36e54f800d36d10fbdbfc4d8237f7ba3ecb6f324e22b3c74cbb2628189ac4a37bb 0x7ffffffffffffffff6a97fffffffffffffffd36b80000000000000033af27ffffffffffffff6e24f80000000000000a4cbab7fffffffffffe67555018000000000009a37609a80000000001158b0da1b, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffff86f96ca50c497ffffffa042957fe7a33800000db603173413d127ffff93fc20efc1655cd7fff97c8d6feed36e54f800d36d10fbdbfc4d8237f7ba3ecb6f324e22b3c74cbb2628189ac4a37bb 0x7ffffffffffffffff6a97fffffffffffffffd36b80000000000000033af27ffffffffffffff6e24f80000000000000a4cbab7fffffffffffe67555018000000000009a37609a80000000001158b0da1b]],
  ![
    ![unpack 0x80000001f3c62c198bd37fffffeefae4e615d6e5800000a33e1d97c177df7ffff828a2fc458cf42c80006ff65b79751f81be7ff96ba598d81770cfb58064215690265858ca7149a5a2feaec1715c5e15 0x7fffffffffffffffff6b7ffffffffffffffb77dd8000000000000038146f7ffffffffffffe25f6aa80000000000010d45fc87fffffffffff327e9d8380000000000a1d87c51d7fffffffff9333ac5f61, unpack 0x7ffffffea7f8e2ecaf2880000009ea6a53c40d178000004cea2c6d2b5f267ffff3fd5c47096a4a278000df44bbc060e48f187ff3049f49cb523d82a18085fae7a9e1af6a52ab7199e6abd95f51d06c6f 0x8000000000000000158c7fffffffffffffff81597fffffffffffffff730880000000000000220f937fffffffffffffe9d2367fffffffffffea16424b8000000000004281c9d180000000001ff94f6fff, unpack 0x7ffffffe9b025ff1be348000004d6f6eeea02fe87ffffd7f0609e94bbdf37ffff51ce806a10021698001b8f89f6b5d03df807fea19eb82d9469aedab80ba23f46eafd9d67ba97cbed3b4e6431b7b6691 0x7fffffffffffffff7e238000000000000005b8947fffffffffffffda2d29800000000000010a12397ffffffffffff9830c457fffffffffff5b95ff468000000000151e2d52a57fffffffff2a5bada933, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x7ffffffea7f8e2ecaf2880000009ea6a53c40d178000004cea2c6d2b5f267ffff3fd5c47096a4a278000df44bbc060e48f187ff3049f49cb523d82a18085fae7a9e1af6a52ab7199e6abd95f51d06c6f 0x8000000000000000158c7fffffffffffffff81597fffffffffffffff730880000000000000220f937fffffffffffffe9d2367fffffffffffea16424b8000000000004281c9d180000000001ff94f6fff, unpack 0x7fffffff8c85736968e58000000af738edf7b0767fffff4485ecb6ff51d0800007076191715eb5d6800063c153f6f6ae59687feaaa1ab08443fd654c81788baf22bda61de865667e1ea2085883d11b0b 0x8000000000000000008b7fffffffffffffffeac0800000000000000132027ffffffffffffff864e4800000000000001afee67ffffffffffffc7aa7b48000000000003a940931800000000003bbd086df, unpack 0x8000000034f717fd9c9780000010d76256f564b07ffffe624e32e73af1828000162eb25ded4f4f8e7fff7e3a14c5bc8d92ed7ff573d791336369d6a38125b9916bf1ce10e50a7698391a2cd23adb1202 0x8000000000000000013c7ffffffffffffffffa487ffffffffffffffd0bbf800000000000003ad5017ffffffffffffe8a17d97fffffffffffe60ab0a28000000000037215c6307fffffffffd2061679a8, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x7ffffffe9b025ff1be348000004d6f6eeea02fe87ffffd7f0609e94bbdf37ffff51ce806a10021698001b8f89f6b5d03df807fea19eb82d9469aedab80ba23f46eafd9d67ba97cbed3b4e6431b7b6691 0x7fffffffffffffff7e238000000000000005b8947fffffffffffffda2d29800000000000010a12397ffffffffffff9830c457fffffffffff5b95ff468000000000151e2d52a57fffffffff2a5bada933, unpack 0x8000000034f717fd9c9780000010d76256f564b07ffffe624e32e73af1828000162eb25ded4f4f8e7fff7e3a14c5bc8d92ed7ff573d791336369d6a38125b9916bf1ce10e50a7698391a2cd23adb1202 0x8000000000000000013c7ffffffffffffffffa487ffffffffffffffd0bbf800000000000003ad5017ffffffffffffe8a17d97fffffffffffe60ab0a28000000000037215c6307fffffffffd2061679a8, unpack 0x80000002a74a73f160607fffffdecfdbc042003f7fffff079dafdc33435780002aaeea2f031074657ffdf84ab7b59e9c9fb08004b8be131a3c30df2f80eae510d78f45312c9068f59171c823460d23e8 0x7fffffffffffffffd0b68000000000000004a7917fffffffffffffe5a03f7ffffffffffffedc3f7d8000000000001556e8227fffffffffffdcb8b6df7ffffffffff841098748800000000020a31a209e, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffff19f358cbfaf680000000f4ae1f0d1f4f8000004f93933167c5c47ffff961290e9ad2cac580006c8988e0b6e8b3647ff9727352834290aa93806418c2d832fac34c9d49a5a82bc90668a4f16b 0x800000000000000003a88000000000000004594b7fffffffffffffcabbfe80000000000001af21517ffffffffffff1b9d77a800000000000a68ab7d57ffffffffff834898d058000000000496ab941d7, unpack 0x80000001976c36d0c5337ffffff24f02b3c924517fffffec282b863a5e8b8000089c7b66c1f0e2dc7fff548ea72a3892b4838009e53425237c1d50a17fa914af25f126ad54a37559bcd1a2a2e4e35682 0x7fffffffffffffffeab18000000000000000763f800000000000000128cb7fffffffffffffd4162a80000000000000af05a78000000000000cc4981b8000000000004914a7457fffffffffd7b5ed0b68, unpack 0x800000019a588d7709b57fffffafc887d1db0b56800002a4ec6fe576d3558000091a5d1534d21f0f7ffe5cca88352b9705f38014ed39f8a4b24bbf117f4fbd849096530aa0eb82f5d92bb4e292617cc5 0x800000000000000082387ffffffffffffffa3aae8000000000000026b46f7ffffffffffffee88c99800000000000073d5aec80000000000099d8130c7fffffffffeb74963afd8000000000cdc547e887, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x80000001976c36d0c5337ffffff24f02b3c924517fffffec282b863a5e8b8000089c7b66c1f0e2dc7fff548ea72a3892b4838009e53425237c1d50a17fa914af25f126ad54a37559bcd1a2a2e4e35682 0x7fffffffffffffffeab18000000000000000763f800000000000000128cb7fffffffffffffd4162a80000000000000af05a78000000000000cc4981b8000000000004914a7457fffffffffd7b5ed0b68, unpack 0x7fffffffcaa0ec0c28647ffffffccf93f0712a8780000085e028a230fe077ffff702f393529bec0e80000dbb2d7725640aa1800ac85cb285e8c23a297f459f36b1ddd864354074a00b0c953d83d99852 0x8000000000000000003880000000000000000c5f7fffffffffffffffa05b7ffffffffffffff660f880000000000000c5287180000000000001ac94bb7ffffffffffefb6bde96800000000011531096ac, unpack 0x7ffffffe685f81e86f1780000001c3d7b300913580000109d05a90f0102d7fffea356ca42678eac38000db55f3094794f8eb8002a8cdfdb96f3200287f464fa8c32c47806dee85c8bd8a3f5043601f3d 0x7ffffffffffffffff2708000000000000000796f800000000000000175d87fffffffffffff986a46800000000000061dd4f37fffffffffffdce3a06d7ffffffffffda4fdede6800000000047dde2708f, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x800000019a588d7709b57fffffafc887d1db0b56800002a4ec6fe576d3558000091a5d1534d21f0f7ffe5cca88352b9705f38014ed39f8a4b24bbf117f4fbd849096530aa0eb82f5d92bb4e292617cc5 0x800000000000000082387ffffffffffffffa3aae8000000000000026b46f7ffffffffffffee88c99800000000000073d5aec80000000000099d8130c7fffffffffeb74963afd8000000000cdc547e887, unpack 0x7ffffffe685f81e86f1780000001c3d7b300913580000109d05a90f0102d7fffea356ca42678eac38000db55f3094794f8eb8002a8cdfdb96f3200287f464fa8c32c47806dee85c8bd8a3f5043601f3d 0x7ffffffffffffffff2708000000000000000796f800000000000000175d87fffffffffffff986a46800000000000061dd4f37fffffffffffdce3a06d7ffffffffffda4fdede6800000000047dde2708f, unpack 0x7ffffffa76edcb487e2d8000004680df81de0c047ffffffdc9fc48e8c5b57fffd30b93896a999bca8002d06944ef56ee8a3c7feae35248566da5eb6580125b4ce9564bde50ba76063441b1f729c98a68 0x7ffffffffffffffff2a17ffffffffffffffea5a480000000000000056051800000000000009f273c7ffffffffffffe75b37e7fffffffffff26b5e83180000000000d6e48a6da80000000000906dd7cce, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffbc79eb3676898000000b1d149ccd6b5c7fffff7989109b6e5ff07ffffde78dae4474162b8000d32f05341eb14b817feda7f6b0c4c1527fd380f4dc7cfa0c22b212406d4db1203b2107fb686b 0x7ffffffffffffffffc318000000000000000052a800000000000000103d07ffffffffffffffebf197fffffffffffff321b4d80000000000004d769ab800000000000a4ff92b27ffffffffff6c9d84751, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffbc79eb3676898000000b1d149ccd6b5c7fffff7989109b6e5ff07ffffde78dae4474162b8000d32f05341eb14b817feda7f6b0c4c1527fd380f4dc7cfa0c22b212406d4db1203b2107fb686b 0x7ffffffffffffffffc318000000000000000052a800000000000000103d07ffffffffffffffebf197fffffffffffff321b4d80000000000004d769ab800000000000a4ff92b27ffffffffff6c9d84751, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000000f7df77dcff57ffffff75a75747cf61c8000007f2f7945315af17fffffd950120f6e337a7fff7f814b1fa2c7f7a2800a7f6ef4ddbbe7d8767fa9636df879bc1444f173faf0f29e8b556c30f3 0x800000000000000002d18000000000000000069a7ffffffffffffffebb5b7ffffffffffffffebefe800000000000011b10587ffffffffffff850d7407fffffffffff4516b84180000000000e57930c21, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000000f7df77dcff57ffffff75a75747cf61c8000007f2f7945315af17fffffd950120f6e337a7fff7f814b1fa2c7f7a2800a7f6ef4ddbbe7d8767fa9636df879bc1444f173faf0f29e8b556c30f3 0x800000000000000002d18000000000000000069a7ffffffffffffffebb5b7ffffffffffffffebefe800000000000011b10587ffffffffffff850d7407fffffffffff4516b84180000000000e57930c21]]]

def cholLEnv : SubInt → AO → AO → PolyEnv := ![
  ![
    ![unpack 0x7fffffffe8d6e297636680000000a6305b8ed1b77ffffffc97ce8b84acd48000000e0088a312b45d7fffffd53de5888ca74c8000005bd2b7561ff36f7fffff838d0e2a06b29c816a0a36c9b57998d32d 0x80000000000000000b207fffffffffffffffbf428000000000000000c4ef8000000000000000eba17fffffffffffffcd8017800000000000052108c47fffffffffff9fca1f1e800000000004e2f8cd80, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x800000001b1cda1c30197ffffffe8c6239ece34a8000000ae5f1cbf15bb97ffffffddf793d4324c07ffffaf017a51e1f7d72800060f9df81a590b2077ffbf515a0d2683cd290806829c540bc2d4e569b 0x7ffffffffffffffffb31800000000000000024ed7fffffffffffffff08578000000000000005b7457fffffffffffffee1b267fffffffffffff0999178000000000001c82666d7ffffffffffd5822d271, unpack 0x7ffffffff41df4e0e70a800000008df4acb59aed7ffffffd6a2c1ade18af7fffffbaa1584d6d671680000624f13b402bb05e80000728c9ae9dba30657ff8ff41908a0f73c6ac81a802bde2bd5931b464 0x800000000000000002037fffffffffffffffefdd800000000000000074e77ffffffffffffffd49d680000000000000031db7800000000000011ab8967fffffffffffe7e15e028000000000018e120a6e, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x7fffffffb9a244b26e377fffffff71b183d93e6580000028df59884b085d7ffffedc78362ae519a77ffff9ee65e0da42bc2e8000b6b17995a8e4ad5e7ff902ab844053970a03801fda046bc710567c0a 0x7ffffffffffffffff31d8000000000000000334a7fffffffffffffffeda17fffffffffffffe86a258000000000000282d7de7fffffffffffde1db85a80000000000089d06a6d80000000000a0f16fce6, unpack 0x7ffffffffca1a74a62b480000001073d801e6fea7fffffeff6e90a15489a7fffffcb07ceca729c6e80001530267964deb3d67fff0bd29c7484f47bf87ffb37a581e68002ba018081f2fa1b37040191d7 0x800000000000000003c980000000000000000a247ffffffffffffffedcc880000000000000096df47fffffffffffffa460bf80000000000005e9d1e57fffffffffffc3f4b9ae8000000000009f9e14af, unpack 0x7ffffffff7067816f4c280000001382d371bcfa57ffffffbf17b22c4013a7fffff3aba47ee1b1d0f800013d9447bcfeb66577ffef08c4c9144b2b1f180051552b4c909f55655818941b1026097167385 0x800000000000000002607ffffffffffffffff5387ffffffffffffffd66388000000000000035db227ffffffffffffe743fed7ffffffffffffb2ae5e6800000000000c40980717ffffffffffa84041930, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x80000000172f9df53dde7fffffff59bd168b6200800000036851a963241d7ffffff1ff3edfb44a238000002ac26cb51076e37fffffa42cf49f6027668000007c7329180ba740816a099606202b135190 0x7ffffffffffffffff5f0800000000000000037467fffffffffffffff86077ffffffffffffffd1c23800000000000003e09717ffffffffffffaa42a20800000000000613a89427ffffffffffb191ceca4, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffed59f169c1928000000144124ce22f417ffffff5df5d7ea5e2757fffffff7ef6c7b358d780000516bb6a4a20df437fff9ef9814851a5dcfd80040af9470fdbda73e5804205b0942a4a133c96 0x800000000000000000247ffffffffffffffff979800000000000000051da7ffffffffffffff9faff80000000000000648d5f7ffffffffffffb160e2d80000000000028e5e3fd8000000000003e1ec478, unpack 0x80000000080294ec3de37fffffff6c62cf0a04c38000000281b540b93b4a8000002752058999fdb080000054354c368ca0617fff75e368b98547c33c800c0db73b917d6110a881032219c8d6e32fe4aa 0x800000000000000000a17ffffffffffffffff2c580000000000000009f6e7ffffffffffffffd52097fffffffffffffd056bf80000000000004aec22d7fffffffffffcb9a1bc2800000000000bfc95eb8, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x8000000054953904d1f6800000003d6a38146bfe7fffffd871daea2aeadc8000011f0be86ce600c58000061d2c3ba27741c97fff49393e7d0ce9151b8006fd6d7c2b68368e0b7fe025ed6f6a17a66967 0x800000000000000009107fffffffffffffffdefd7fffffffffffffff5d92800000000000001b83547ffffffffffffdbe6ab78000000000001a461d3c7fffffffffffdf8256437ffffffffff203b56e31, unpack 0x7ffffffff1921963a8657fffffff2f5084669154800000077b71a30b46b8800000b98aaf494800767ffff418604f7b5cdfa87fff750741b3751efe53801777f3edfa2cf530a27f26ae3f3d80f43bfcf0 0x7ffffffffffffffffd3780000000000000002e727ffffffffffffffe2efa80000000000000046e5080000000000000b4cc727ffffffffffff5fea5d080000000000003c93755800000000004a15da9a6, unpack 0x7fffffff9bc825fb704b8000000248b848f29a0d7fffffdc946f53154a318000021ebed132fd42177ffff5e4626f1a2865907fff1bee5d6cc2feceaa80147f20c0afdd52a3d480cb58a431e444835ae5 0x800000000000000064497ffffffffffffffdc424800000000000000d70407fffffffffffffb195f4800000000000006a0f9e80000000000025b90c637ffffffffffd0a2630a880000000001f49de1add, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffffb4238bc30af800000001539e4f34d69800000047af897cc64d57fffffa467df792c98528000009c02a0e339b53680005f89fd156ecb1d897ff8c6366d657ce96b5a819ab420a1bf761b4169 0x800000000000000000307fffffffffffffffffd57fffffffffffffffe1098000000000000001aea97ffffffffffffffe8fea7fffffffffffff0509788000000000000c0bd7f1800000000000243f442e, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffffb4238bc30af800000001539e4f34d69800000047af897cc64d57fffffa467df792c98528000009c02a0e339b53680005f89fd156ecb1d897ff8c6366d657ce96b5a819ab420a1bf761b4169 0x800000000000000000307fffffffffffffffffd57fffffffffffffffe1098000000000000001aea97ffffffffffffffe8fea7fffffffffffff0509788000000000000c0bd7f1800000000000243f442e, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x8000000002d594bb3d69800000001b2fdd9e944a7ffffffc7f686061c9ff7ffffff855ae0cac4fe2800007760967f8ed64df7fff4258378aee27d0fe8009b4f9f994d2fda5dc8131b9148886a256c472 0x7ffffffffffffffffffc7ffffffffffffffffd8c800000000000000024ee7fffffffffffffffb20e7fffffffffffffec06ae8000000000000138d6b37ffffffffffffc0e0d3c7fffffffffff878995f0, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x8000000002d594bb3d69800000001b2fdd9e944a7ffffffc7f686061c9ff7ffffff855ae0cac4fe2800007760967f8ed64df7fff4258378aee27d0fe8009b4f9f994d2fda5dc8131b9148886a256c472 0x7ffffffffffffffffffc7ffffffffffffffffd8c800000000000000024ee7fffffffffffffffb20e7fffffffffffffec06ae8000000000000138d6b37ffffffffffffc0e0d3c7fffffffffff878995f0]],
  ![
    ![unpack 0x7ffffffffc8949eef5fe80000000135fed3f17347fffffffb02ca8e1a4e0800000010e734d86d61b7ffffffd4775de14dc6080000005003364c6eb047ffffffa200b36c293a4816a09e9bae2c96688d3 0x7fffffffffffffffff808000000000000000019d80000000000000000ee9800000000000000028dc7fffffffffffffe34225800000000000024489d97fffffffffffe40a0f54800000000000fc71c658, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x800000000c63ae738db37fffffff8b6cacba21ea80000000b9a50699342e8000002ca5d9922991707ffffbd140be62951180800045ac6595c7f47b127ffd33af419c310cbc478061a7a8b3a0309d94d3 0x80000000000000000002800000000000000000d67ffffffffffffffff4fe7fffffffffffffffb979800000000000000ab6f47fffffffffffff7fb4688000000000000b77e28d7ffffffffffea1aa5714, unpack 0x7ffffffffb85881bf40780000000282760461497800000011b0dc9e453f87fffffb71914f15d6938800003ebc37804c07456800024382ab1fae2e30b7ff956c5b2169033e9c0819acf283490d78acfcb 0x800000000000000000067fffffffffffffffff988000000000000000039e80000000000000003b397ffffffffffffff7a1638000000000000081d3207ffffffffffff87957768000000000008e8835fb, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![unpack 0x8000000004e12816cba47ffffffddb9e336cd10880000014f9b8719e036880000013e6525caace207ffff659d4ca7cf02ad7800084d78adb52ad55337ffb67946ae2d15df2798014d7123f547458f9d2 0x8000000000000000003c800000000000000003f28000000000000000532e7ffffffffffffff0fb5280000000000000c953807fffffffffffff8925907fffffffffff793c144d8000000000069f65a6be, unpack 0x7ffffffff97302359c4480000000cf0823fa5d667ffffffac30f64de8a3b7fffff66b6ecc040af47800011d48545a1186c167fff7dc259193fbcf6d27ff86e48f1983efb464e8075cdc63f031aaf8d5f 0x7fffffffffffffffff7d8000000000000000009580000000000000001a7b8000000000000000892e7fffffffffffffd6549080000000000001a7b0ae80000000000007dcc2087fffffffffff4a78c6c4, unpack 0x7ffffffff0d0728d291c8000000058e94f3308f68000000540c3886ae1c37fffff493bbe5a64372780000deacdb72d959f907fff51a9e5370188946a8001c785de509a37a594818f9e527d2b2bdc2f34 0x7fffffffffffffffff828000000000000000198f7ffffffffffffffeefd17fffffffffffffffba3f800000000000008d35727ffffffffffff973021e8000000000001276d8e8800000000001c3003fc9, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x800000000376bee30cb57fffffffec9ffd26c029800000004fd37369c8ac7ffffffef18c891202e180000002b88a587f41447ffffffaffcc6a87868c80000005dff4e4d9473e816a09e31504a861c463 0x800000000000000000897ffffffffffffffffe297ffffffffffffffff2787fffffffffffffffcfec800000000000001cdf6b7ffffffffffffdbaec0b8000000000001bf7e6ea7fffffffffff0387f138, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffff44fd2fb5d1d8000000071571d2152fc7fffffff513c1d6beaf27fffffd33aaa668961f68000042f05b8ea377e127fffba53290606dcfb028002cc5133e9ac3755b1804887d55e14462ef198 0x7fffffffffffffffffe47fffffffffffffffff57800000000000000021437ffffffffffffffe3cc88000000000000011c7677fffffffffffff586d387ffffffffffffe12717b8000000000011df4a09f, unpack 0x8000000006358d63f0697fffffffd73c7541f93a7ffffffe6259a24f3cc4800000279e3cfd4edf538000019ce0ff6be033417fff7b7e732578080b60800a0328d6f77e3767f38118536fd71cd4fbfa78 0x8000000000000000003b7ffffffffffffffffecb7ffffffffffffffff1958000000000000001c4e07fffffffffffffe58609800000000000010078e67ffffffffffffea7254e7fffffffffff56af827e, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffffc525fb49b05800000021ee2b70abc3d7fffffeb1895385cabb77fffffebe51346c85067800009a6a063fe06df827fff7b27b91959e0e6ec8004986c57dc73e2f35e7feb28ed5eb4d055e519 0x7fffffffffffffffff697fffffffffffffffffbe7fffffffffffffffb458800000000000000c3a407fffffffffffff6504397ffffffffffffe7d762f800000000000974238cc7ffffffffff8f1852c91, unpack 0x800000000b989942665d7fffffff38c37a5dc45b7ffffffcce004cfbec3f800000cd7734eadf106d7ffffa3af3f693c0fbd87fff41c9190f84638f798014f3ccebe021461e317f517e8822ec9c13326a 0x7fffffffffffffffff7a800000000000000004798000000000000000351e7ffffffffffffff915c5800000000000003e033a800000000000018b3a717fffffffffffc4440b758000000000017a22af86, unpack 0x80000000031298546bf680000000abff649b0f177fffffe807f8ae8648bd8000010d7b254615f57f800001d64c0d762977de7fff07ff4fd7dc949c2a8010d61b3b0948ae53d180ef454f468e019642cc 0x800000000000000000467ffffffffffffffff21a8000000000000000b2ed8000000000000004dcf77ffffffffffffed7c5cf8000000000001331c9407fffffffffff57f370a78000000000022fd0a23b, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffffdfa94f28deb7fffffffe59c2c706d9980000004348c09be4ed87fffffcfe24eed037d407ffffe84d36ab0b190aa80005c64a94af8beb3ed7ffa334ab5b0d110ff46818e318ffcaf6e301217 0x7ffffffffffffffffff4800000000000000000ec7ffffffffffffffffa4c7fffffffffffffffb15d800000000000000921c07fffffffffffffa80bae7ffffffffffffe148bbe80000000000068b79039, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffffdfa94f28deb7fffffffe59c2c706d9980000004348c09be4ed87fffffcfe24eed037d407ffffe84d36ab0b190aa80005c64a94af8beb3ed7ffa334ab5b0d110ff46818e318ffcaf6e301217 0x7ffffffffffffffffff4800000000000000000ec7ffffffffffffffffa4c7fffffffffffffffb15d800000000000000921c07fffffffffffffa80bae7ffffffffffffe148bbe80000000000068b79039, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffff905181132580000000297f25812cf87ffffffe3b8567aa338b7fffffde847ea800d3b5800006ccf4dee354d81a7fff6bd631c13d99214f80072ce6017883c594a48141d8f9efb5b7390320 0x800000000000000000127fffffffffffffffff927ffffffffffffffff9d28000000000000000b5677ffffffffffffff8e1d07ffffffffffffff5a2cf8000000000000583bb677fffffffffffb85ce3ba, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffff905181132580000000297f25812cf87ffffffe3b8567aa338b7fffffde847ea800d3b5800006ccf4dee354d81a7fff6bd631c13d99214f80072ce6017883c594a48141d8f9efb5b7390320 0x800000000000000000127fffffffffffffffff927ffffffffffffffff9d28000000000000000b5677ffffffffffffff8e1d07ffffffffffffff5a2cf8000000000000583bb677fffffffffffb85ce3ba]]]

def cholInvTEnv : SubInt → AO → AO → PolyEnv := ![
  ![
    ![unpack 0x800000000b914e95b8927fffffffacf118df222b80000001b4089ffd02df7ffffff8ffd7ece3be8b8000001560e41d2c15df7fffffd216ce5a0151ca8000003e395d4a05d20b80b504cb0321ea6bc3c6 0x7ffffffffffffffff9ea800000000000000025137fffffffffffffff7834800000000000000085c080000000000000137d107ffffffffffffd8cdc8b8000000000002f98ab7b7ffffffffffd9078975e, unpack 0x7ffffffff1a3bfcaff7080000000a7a1196c7f9d7ffffffb404a685e16ab80000001b0eaa6b926a48000022a3ae624bfb4807fffdb9648e88db754448000fdbf533e7f2c5ecf7fd387d84621922b5237 0x8000000000000000047f7fffffffffffffffdf968000000000000000be507ffffffffffffffcfee17ffffffffffffff292da800000000000026cb2537fffffffffffd7aaaa4b8000000000022031dc9b, unpack 0x800000001ff24822af747fffffff7e1249793d507ffffffc2883d6de950f7fffffe3a2eb44ad07f58000079aa5c002cbd1457fff97aea7f9b608f2368002593684ebbb867761800008789020dbd3d294 0x8000000000000000012f800000000000000037c67ffffffffffffffd1b84800000000000001993137ffffffffffffef015348000000000000c1892947fffffffffffc48a43927ffffffffffca5786625, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, unpack 0x8000000002881c9655d97fffffffdf7232a3c7928000000162fb4d3078aa8000000699180e2a80377ffffdda30ab5912bfb38000082eefdaf7865ef480028d7f971f2edca3c0809a8fe7fd027fdbc3e5 0x7fffffffffffffffff60800000000000000005207fffffffffffffffdbff8000000000000000cf017fffffffffffffff47ac7fffffffffffff9dc52f80000000000007eb98877fffffffffff953f6869, unpack 0x7ffffffffb3b726c7ace800000004cdd4e35b2e07fffffffe8fbc0bcde707ffffff1bf94620af7ec7ffffd0911c9c1c6bba880003c58340ff0cba4a88001b2461142980dca3c7fcced09e4d89a5b1cef 0x7fffffffffffffffffc67ffffffffffffffff0f480000000000000007c677fffffffffffffffe8428000000000000009836f7ffffffffffffc5bbd04800000000000390c22ce7ffffffffffee773417c, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, unpack 0x7fffffffe5e0e8cf917880000001232c1126255e7fffffef879bb73e98e8800000e9b9932a9924847ffff485d3d620ccee1a80007a292b9df789f42f7ffdd88a91b2eb6343cf80a6a642ce2d4b7e244f 0x8000000000000000014b7ffffffffffffffffe107fffffffffffffffe40880000000000000046c6a7fffffffffffff62dad98000000000000c9303de7fffffffffff5beef1b18000000000061116400f, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffff464f097567080000000532abbf9932f7ffffffe4bc710a7420280000007007ccef1c2107fffffea9ea086683cc48000002de9afb5be869b7fffffc1c64fd2dea71880b5051b64ec91b627bc 0x8000000000000000047e7fffffffffffffffe9228000000000000000175b80000000000000026e9c7fffffffffffffdb34a580000000000002cb57227fffffffffffcee057f78000000000027566d170, unpack 0x8000000018acabc9d5507fffffff30b0377d41827fffffff86ce47e0e8248000006b9bfce666bd7d7ffff9c6e1fd58f99bd08000333c7a5fc6e11ef17fff5244188387aa6e687fd1e12a39176b96a73d 0x7ffffffffffffffffeeb800000000000000006b37fffffffffffffffa66e80000000000000093d267fffffffffffff70f4c9800000000000048c4ca180000000000003192d177ffffffffffd1de52335, unpack 0x7ffffffe3faa7daebab78000001129e3c383e7877fffff64f400bedcb50480000556be754f58ee337fffd92c7b548e0fc3108000aa0925855c24bc3b80007c2f0d4e433e79c07feb10a63743909f4645 0x8000000000000006b72a7fffffffffffffcad727800000000000018527807ffffffffffff68cdeae8000000000002f9f03db7fffffffffff76bf48af7ffffffffffcf6feb07f80000000004aa23e24fa, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffc3e507295431800000028f86f84867957fffffe4b984edeee99a80000156a84ed08407917fffec9f93fdbf80a5d2800112dfc7402a10536e7ff43c73d983e91fbf0f80fce798f9b02744e8e8 0x7ffffffffffffffffd73800000000000000015247fffffffffffffff8e778000000000000001793a7fffffffffffffcbf4a380000000000007647c787fffffffffff6203fff78000000000099964fd86, unpack 0x7ffffff5397aa615a7148000008cef89cfcccd777ffffa70778c83de722b800031bfb32ee3dd3d547ffe6e477db0d4ed5b21800b51e3a81f7b5d92377fbafef88d3e2d2e7775810e4880c0db2cda942a 0x800000000000003a14567ffffffffffffde8c80d8000000000001153fe647fffffffffff826a07ba80000000000321a4176e7fffffffffef71d3dde58000000000385f6cce6580000000009743a39a89, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000009e49bc071e088000001409eff19584257ffffeb4f69da4539ce580000e87b224e7615f997fff72a844bffadbf6648004afb91617ef19119f7fdf83b7b80edb51c160814249a7b0904f7ec1a3 0x800000000000000be1077fffffffffffff66ed8c80000000000005f7171b7fffffffffffcd1288fa80000000000182f0c4f27ffffffffff5cb2b2f3280000000003b1849a3f87ffffffffefd64caf1c6, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000000121caf2f5b67fffffffe27bcece1adc7fffffffd4eb7bae9a62800000224425925c17567ffffeadf72e123cd4947fffe78656ee79ecef438002ceb1f1731faf1db7809f91ef2c2fc47757ca 0x7ffffffffffffffffff3800000000000000000b3800000000000000000977fffffffffffffff767b80000000000000069918800000000000001078be7ffffffffffffa4dd59e8000000000003390df8d, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000000121caf2f5b67fffffffe27bcece1adc7fffffffd4eb7bae9a62800000224425925c17567ffffeadf72e123cd4947fffe78656ee79ecef438002ceb1f1731faf1db7809f91ef2c2fc47757ca 0x7ffffffffffffffffff3800000000000000000b3800000000000000000977fffffffffffffff767b80000000000000069918800000000000001078be7ffffffffffffa4dd59e8000000000003390df8d, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffdeb675da2d8880000001a272714e044f7fffffeae78b31fcd2d48000012223449b4fe3ee7ffff091475997914f1c8000bc4d9ab4941f4c6b7ff9319b706a1afbf1f280d65d2f64d3d1f62296 0x7ffffffffffffffffedc80000000000000000f237fffffffffffffff3e1e800000000000000990107fffffffffffff8074c58000000000000706c8397fffffffffff9ce7332980000000000535d029f5, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffdeb675da2d8880000001a272714e044f7fffffeae78b31fcd2d48000012223449b4fe3ee7ffff091475997914f1c8000bc4d9ab4941f4c6b7ff9319b706a1afbf1f280d65d2f64d3d1f62296 0x7ffffffffffffffffedc80000000000000000f237fffffffffffffff3e1e800000000000000990107fffffffffffff8074c58000000000000706c8397fffffffffff9ce7332980000000000535d029f5]],
  ![
    ![unpack 0x8000000001bb569f85bb7ffffffff650142d83b58000000027e99d69786c7fffffff78c66df02894800000015c44f5ab84d37ffffffd7fe665f5503880000002effa56d0c91c80b504f18a825bfaa63e 0x8000000000000000003c7fffffffffffffffff4e7ffffffffffffffff7dc7fffffffffffffffef2d800000000000000e4e267ffffffffffffede00208000000000000df9fd387fffffffffff81ca4108, unpack 0x7ffffffffae59c683d50800000003105f989e3547fffffff9efba2d11c167fffffed30165c398c5b800001ce136d4ddce4c27fffe751255f1a914dc980008904cf83f5dc13087fd4f821256f9d01f8c3 0x7ffffffffffffffffffa7fffffffffffffffffd18000000000000000026a80000000000000008f757ffffffffffffff03bc780000000000000d1dd737ffffffffffff69582708000000000009f8f93b4, unpack 0x80000000043032b50976800000006a9862928d757ffffffd3bf45366f5f07fffffbb6eb9c1dbc9958000061d845b20c5602d7fffbfd7627e8f53f6bc80011826d181fe8e732e80033eb19a95a2f14eea 0x7fffffffffffffffff4a8000000000000000000a8000000000000000010a8000000000000003ba277fffffffffffffb936d280000000000000e985268000000000002aaecf5a7ffffffffffd377a577c, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, unpack 0x8000000000c974171c867ffffffff32a2ed4b9c78000000075db196a96a28000000ecabfec4175ca7ffffe3203508463f3ea7ffffcac07e7f499557c80029630649bad39ec06809f876f698491b079a6 0x7fffffffffffffffffff8000000000000000000e7ffffffffffffffffedc7ffffffffffffffff4648000000000000002dc5d7fffffffffffffcfd34580000000000002136c2a7fffffffffffe5d9b1fc, unpack 0x7ffffffffc083cf85a388000000003764e852e1480000001a726b9b697177ffffffc13672beaad947ffffcb892c2a1e2879680002a2faaf34f0fc060800277f11e808716fa027fd0f8e9f03aa5f91ce4 0x800000000000000000328000000000000000027f7fffffffffffffffd93c7fffffffffffffffa346800000000000002231427ffffffffffffe5a6d35800000000000023bc0c0800000000000b04c8f1b, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, unpack 0x7ffffffffa20648ea2b2800000007722522853f97ffffff7aecf24ebfab48000007853adbeb805aa7ffff9a5d508045d22e38000486081c159e8da0a7fff450fb44bab47d34d80a3ff1646cd1c403433 0x7fffffffffffffffffe47ffffffffffffffffe697ffffffffffffffffd6180000000000000037f1d7fffffffffffffb6dc7f800000000000032ee7a17fffffffffffe8943aff800000000000bbac920d, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffffe449c2574e48000000009b00c39b83f7fffffffd8163825645f800000008739d02a92f27ffffffea3bab8764e74800000028019e31505317ffffffd10057fc56e9080b504f4dd716c7d0894 0x7fffffffffffffffffb7800000000000000001088000000000000000061380000000000000001ba57ffffffffffffff17f818000000000000122cf087ffffffffffff20311698000000000007e3f2b9e, unpack 0x80000000073a7766c1aa7ffffffffaa7f112c9bd7ffffffbb9c74984a6468000004da84877ac35207ffffca5568ce758a8dd80001813984182da8ea07fffddb1284bb61c4f0c7fd129e50caf3bd10d30 0x80000000000000000026800000000000000002337fffffffffffffffc4a680000000000000027e587ffffffffffffff612857fffffffffffff48e631800000000000168402ed7ffffffffffe85c64d71, unpack 0x7fffffff95f4f4fe1caa800000047014088f217a7fffffce74dfb62d28da800001efb108ef12c06a7ffff2afdfdd52f7d1de80001ff73735e8d7c2388001d2368a6293455e497fed9b90b4667dc8f7c6 0x800000000000000028697ffffffffffffffefb178000000000000004cf7a8000000000000004fc317ffffffffffffe098fdc800000000000226990a77ffffffffffe351fb8be8000000000146915ec2a, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffffef518fa5292880000000c310f8abd4357ffffff579b281602e15800000b0fc715ef3d7277ffff408bcb2273344e48000badb021d8300c76d7ff7a6632033f0a911c780e9c8f69746c9105bf1 0x7ffffffffffffffffff97ffffffffffffffffe9f80000000000000000d088000000000000000fb187fffffffffffffd5cb26800000000000037301e67fffffffffffc9577537800000000002d68bed2c, unpack 0x7ffffffc1ae834844d6e8000002c213811e820717ffffe33d4b79154e8c2800011db70a80417bb4c7fff5b7c3816653a34c4800564a2e20ef1cf0ac77fd970c5b6c783da7abe80aa813edec4eb56c3a0 0x800000000000000229b17fffffffffffffee8a67800000000000008103e77ffffffffffffd181dc980000000000007e8f67680000000000072ba9c677ffffffffff515b520af8000000000a093a2e445, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7fffffff34b7cd04681f8000000b161459e53bc37fffff78222ee600b0a58000062d1085d0726fbf7fffbd83f07735d92c998002771190be57c159997fecba1e4a6a0819d0078111e6204ccebef7880c 0x8000000000000000e9727ffffffffffffff7824f800000000000004b40c27ffffffffffffdabca07800000000000101cdd497fffffffffffab2296938000000000007384de8880000000001473458af6, zeroEnv, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000000175ac7cbe287ffffffff63f7af858cf7ffffffeee2550e43e5e8000001b93c2631ae5d17fffffa144e33dbddf5c7fffe2bfe4a87133ce63800265aaa4b1bddfc6fa80a495504e53205f65f4 0x7fffffffffffffffffff7fffffffffffffffffcd800000000000000003fa7fffffffffffffffe29b7ffffffffffffffe94198000000000000034904d7ffffffffffffdf51d287fffffffffffed2da593, zeroEnv, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x800000000175ac7cbe287ffffffff63f7af858cf7ffffffeee2550e43e5e8000001b93c2631ae5d17fffffa144e33dbddf5c7fffe2bfe4a87133ce63800265aaa4b1bddfc6fa80a495504e53205f65f4 0x7fffffffffffffffffff7fffffffffffffffffcd800000000000000003fa7fffffffffffffffe29b7ffffffffffffffe94198000000000000034904d7ffffffffffffdf51d287fffffffffffed2da593, zeroEnv, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffff581d9e32e02800000009a4d66c40c3d7ffffff68bf7c77ba8c1800000988669d6a437687ffff6f0aa4f0f8a1f87800077a603ce7b9a800d7ffb75d7ed543e5b38a280cb9fd5349cf738b736 0x7fffffffffffffffffde800000000000000001bc7fffffffffffffffe6d980000000000000019e907fffffffffffffe41cf680000000000001c6f3447fffffffffffe52f365d8000000000017e42606d, zeroEnv],
    ![zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, zeroEnv, unpack 0x7ffffffff581d9e32e02800000009a4d66c40c3d7ffffff68bf7c77ba8c1800000988669d6a437687ffff6f0aa4f0f8a1f87800077a603ce7b9a800d7ffb75d7ed543e5b38a280cb9fd5349cf738b736 0x7fffffffffffffffffde800000000000000001bc7fffffffffffffffe6d980000000000000019e907fffffffffffffe41cf680000000000001c6f3447fffffffffffe52f365d8000000000017e42606d]]]

def cholInvHints : SubInt → Fin 4 → List ℤ := ![
  ![
    [2361167242868924266155, 24769190907137832, -18274961177260849, 8509879712300168, -2788979286200447, 678138854081005, -125350436063898, 17689803546317, -1876140405232, 143374691246, -7287481117, 210990463, 8367310, -6567989, 1826498, -294073, 27171, -656],
    [1721416516604344931550, 56861383212297151695, 1181596840659514433, -175112589885911878, -770503189210624, 469710994554010, -29349026799246, 2591242557562, -253663472359, 19321830782, -904295013, -5686705, 6926523, -1258024, 189014, -22795, 2075, -124],
    [2361199240217525450391, -24769862230872758, 18275976173443489, -8510877228239937, 2789694893716463, -678537762938980, 125530004861795, -17756763039726, 1897188795354, -149020385870, 8590262171, -470957135, 36610966, -182678, -948816, 195587, -17721, -95],
    [4608859641409811537903, -428762073162851318269, 49106494290030941688, -4579048720351359031, 401975244760685742, -35746933651184433, 3330837316948013, -315950624937931, 28843429637696, -2433000770301, 186595828666, -13226800000, 927993451, -71558075, 6272860, -581312, 53718, -4987]],
  ![
    [2361182579854665240833, 1169283864136053, -995223746513312, 541528529419944, -210745154185004, 62114643996616, -14300651788285, 2608115380702, -376404402691, 42101748586, -3437391237, 170118146, -636901, -414097, -29652, 10450, -582, -110],
    [1833830878305985762182, 59469123110481089637, 183251971451316291, -166914927804583823, 2573383801784842, 258854792154498, -11672589213807, 541897076272, -53720223855, 5290186986, -476266636, 25193007, -203157, -34519, 153, -171, 79, -12],
    [2361183903015350709514, -1169285174624183, 995226020007955, -541531107731539, 210747302030638, -62116044075235, 14301394566635, -2608444692974, 376528706327, -42142234887, 3448879892, -172977604, 1263791, 292804, 50355, -13558, 990, 64],
    [3938338942090075883512, -281329641715516702065, 29616009599198444162, -2453163560382273956, 185628794777737874, -13577669977146448, 1020829063366165, -81946105181436, 6816578818773, -556852447287, 42852659774, -3007237379, 187880562, -10503720, 576730, -38425, 3285, -290]]]

def cholSqrtHints : SubInt → AO → List ℤ := ![
  ![
    [6678457352074233487533, -35029281728835142, 25845236222086195, -12035316301544541, 3944591823927166, -959244704095837, 177367507605337, -25052664839930, 2664422791285, -205755176608, 10996435571, -436072380, 11964032, 5724055, -2121505, 364536, -33597, 562],
    [7821617050521075695314, -129180811314284125010, 515883695447710523, 442743913120468437, -19524779772337428, -727752020486154, 154375279689674, -12961852236659, 850078255953, -51844081185, 2416467749, 18560546, -21688797, 3698860, -528827, 65887, -6508, 435],
    [7254303988241516891317, 93770209570271975110, -19560174141093285417, 1430249549954258980, -55530993481418383, -1141336654106510, 349258806386781, -10713937366206, -2993712725954, 427598799494, -11281558560, -3276064146, 452483267, -21971936, -353340, 77864, -1601, 475],
    [6678412100989883530804, 35029519077617794, -25845595077427962, 12035668976687124, -3944844829390650, 959385739674948, -177430994762522, 25076338595726, -2671864520889, 207751231027, -11457038201, 527984462, -27866249, -3337338, 1811196, -329718, 30255, -299],
    [4780163930990958953314, 222349253022926449770, -9951995708430438807, 23702527620513504, 11068220137684249, 705424873511960, -163114482247032, 9031728154148, 391718771705, -111717731727, 10100328629, -410233264, -21610602, 5183008, -433537, 20603, -1153, 167],
    [3751076332125412226498, 378095414965112984700, -16434099568151068819, -728348603532419026, 152790724157248971, -9971927867248719, 608605594878097, -106935015250092, 17038223753103, -1629111560946, 82301342765, 668351667, -620309011, 106157798, -18738634, 3286100, -517098, 71826],
    [7576144622191298381207, -133291229038567406773, 6884311754430980417, 43912979929712384, -25781390522469189, 1261140363525950, 23180083148062, -5264891571969, 82068229584, 25892007409, -2133461009, -10024505, 14122862, -1026950, -5482, 6132, -391, -8],
    [7576144622191298381207, -133291229038567406773, 6884311754430980417, 43912979929712384, -25781390522469189, 1261140363525950, 23180083148062, -5264891571969, 82068229584, 25892007409, -2133461009, -10024505, 14122862, -1026950, -5482, 6132, -391, -8],
    [5639593376987773688418, 179061425276938072856, -13666111934721824335, 537627549796647949, -2157917808696944, -985824184672595, 30413059297270, 3133080965221, -263943103394, -8135441065, 2629288667, -169974081, -2393304, 1211184, -80325, -526, 441, -26],
    [5639593376987773688418, 179061425276938072856, -13666111934721824335, 537627549796647949, -2157917808696944, -985824184672595, 30413059297270, 3133080965221, -263943103394, -8135441065, 2629288667, -169974081, -2393304, 1211184, -80325, -526, 441, -26]],
  ![
    [6678435662186212249387, -1653617793916168, 1407460125616605, -765838358072315, 298039794318039, -87844114463831, 20224569625841, -3688606786690, 532382132495, -59562334594, 4867297918, -242099777, 1233146, 521304, 52910, -16426, 1038, 130],
    [7578092308984923096518, -122874609048440979146, 2609882851455137483, 282534325923948281, -20519713226031791, 311200827495670, 43538774271503, -4891807782867, 303909629455, -16021415426, 1085150713, -70445224, 1967226, 117029, -13282, 818, -147, 27],
    [7371659203848133439229, 32823885897235594876, -12562257903400805016, 1002840043767183362, -51443017828299962, 1478632703439956, 95804460983397, -16774731420226, 996649401363, 37271434357, -14062008012, 1202362729, -3960709, -8886713, 837515, -16079, -3205, 231],
    [6678433790954425660827, 1653618257243688, -1407460929418345, 765839269643119, -298040553696147, 87844609466372, -20224832237646, 3688723216158, -532426080468, 59576648662, -4871359772, 243110747, -1454786, -478423, -60231, 17523, -1184, -116],
    [5171100601182229069046, 184695108876717952321, -9548067464297302906, 116215078757404554, 11151053839078963, -454816399245831, -44090425971259, 6832583357860, -367884268670, -2449239052, 2121716252, -221146038, 14918880, -487602, -39568, 7521, -509, 3],
    [4413766121713478067463, 310575895036081325176, -17870477308071895542, 132376949955963085, 75853661192261462, -6747085261723094, 186760520462161, 4097057556732, 1119804961952, -355905417204, 41137666363, -2496649604, 41705795, 5845171, -455375, 8977, -1263, 534],
    [7345375492198084616784, -106984498227052180732, 6657632232401057915, -106728034934375766, -13543163964957571, 1183670797952996, -29466731391323, -2213953102241, 226350541593, -4276056043, -732623475, 76975193, -2637186, -183775, 30160, -1553, -37, 10],
    [7345375492198084616784, -106984498227052180732, 6657632232401057915, -106728034934375766, -13543163964957571, 1183670797952996, -29466731391323, -2213953102241, 226350541593, -4276056043, -732623475, 76975193, -2637186, -183775, 30160, -1553, -37, 10],
    [5937039638804699670234, 132362483515490127883, -10676291122144064290, 490035694649363722, -9424661966519428, -497490979515459, 45933635864330, -503428443145, -153658295263, 11961631902, -98845815, -59301508, 5972365, -207136, -14129, 2248, -107, -2],
    [5937039638804699670234, 132362483515490127883, -10676291122144064290, 490035694649363722, -9424661966519428, -497490979515459, 45933635864330, -503428443145, -153658295263, 11961631902, -98845815, -59301508, 5972365, -207136, -14129, 2248, -107, -2]]]

def cholInvRootHints : SubInt → AO → List ℤ := ![
  ![
    [3339206050571593472804, 17514522191232390, -12922438686129515, 6017481817334671, -1972169413800533, 479551838225907, -88652013041634, 12514497223420, -1328491390599, 101879943353, -5268065904, 172131955, 1953054, -4050931, 1214790, -199426, 18417, -405],
    [2851168122203700669518, 47089522389128068167, 589672382272575235, -154757728951142785, 1856892101192440, 390327710430089, -35335941865230, 2749593754073, -227592388044, 17019316909, -837367223, -3706107, 6447186, -1138843, 167875, -20518, 1921, -119],
    [3074139880914536391774, -39736788167263373952, 8802614070538991149, -827021951853554989, 65791873585061518, -4636411823509392, 313510436991470, -28017822128029, 3281269041596, -349695091961, 26928762584, -1316342944, 37233866, -1001255, -63552, 42397, -5933, 208],
    [3339228676113768970540, -17514878214406385, 12922976969142205, -6018010830048631, 1972548921995884, -479763391594723, 88747243777553, -12550007857234, 1339653985086, -104874025034, 5958969875, -310000094, 21900275, 470851, -749328, 147195, -13405, 6],
    [4665267869570225006190, -217004864461992640762, 19806767445416681254, -1396234556598871147, 96456091043653003, -7677742746182127, 710225219394169, -65408548703836, 5245479119539, -338400332683, 15851468981, -429243789, 10975499, -3553210, 692749, -83598, 8255, -818],
    [5945158995443505017705, -599251297064949422760, 86449187912958740497, -10184823081406022570, 1046824998974856723, -93138133289758528, 5917779865045937, 110099507395311, -131084666692663, 30841841342941, -5393885227333, 805452644940, -106798059289, 12610864826, -1284061729, 99648384, -2207755, -1240833],
    [2943547979959288477527, 51787439066769584981, -1763626649504352671, -95148236799952404, 9645215754759729, -47382423078215, -32674898299409, 1269183607753, 110454963963, -12342651109, 147215266, 55307500, -4552086, 22708, 22857, -1624, -21, 10],
    [2943547979959288477527, 51787439066769584981, -1763626649504352671, -95148236799952404, 9645215754759729, -47382423078215, -32674898299409, 1269183607753, 110454963963, -12342651109, 147215266, 55307500, -4552086, 22708, 22857, -1624, -21, 10],
    [3954317928226577861771, -125552634187359247077, 13568670636739450372, -1112029129669386559, 81670097472235006, -5938130206232078, 454377545351186, -36175452030268, 2834263500531, -210677020961, 14929461821, -1057255982, 79226099, -6278462, 495968, -37362, 2703, -197],
    [3954317928226577861771, -125552634187359247077, 13568670636739450372, -1112029129669386559, 81670097472235006, -5938130206232078, 454377545351186, -36175452030268, 2834263500531, -210677020961, 14929461821, -1057255982, 79226099, -6278462, 495968, -37362, 2703, -197]],
  ![
    [3339216895477343905606, 826808665294420, -703729660907688, 382918723251193, -149019517470527, 43921809731208, -10112153507485, 1844245178935, -266169092458, 29774010365, -2431618081, 120544422, -505761, -282092, -22796, 7663, -447, -74],
    [2942791442655016004514, 47715748671814195248, -239807973299132095, -130037796001199353, 4163505231380238, 129589451072542, -14000670098315, 856350314789, -55348136451, 4409852301, -403355825, 24072660, -384043, -37059, 1744, -165, 60, -10],
    [3025200240793721030208, -13470349723745644980, 5215310935228776459, -457725544129323134, 33869504974543047, -2341132806305899, 130191774393954, -6358118316330, 389391911613, -49069203260, 6777189658, -613364451, 29435212, -78735, -52076, -3642, 835, -13],
    [3339217831093237199922, -826809360285703, 703730866610297, -382920090607403, 149020656537687, -43922552235022, 10112547425191, -1844419823141, 266235014415, -29795481469, 2437710860, -122060879, 838219, 217766, 33775, -9312, 664, 49],
    [4312572297168648161565, -154031234623859554562, 13464357446725542867, -862231825951856342, 49819108212527359, -2962563796035395, 211366422016916, -18107082127135, 1545442806497, -116669310071, 7390690850, -354908556, 8318164, 428797, -45130, -942, 523, -55],
    [5052543470489369907970, -355523642912634130801, 45473283247638221164, -4790721245545350942, 445044203941151014, -38242710561530553, 3097789528974098, -223964009267471, 11600918274657, 179658638850, -172332239919, 33348897277, -4858923893, 615968518, -71227569, 7649559, -766023, 70946],
    [3036025213716771179399, 44219336974558094370, -2107714678372979632, -26664378906915211, 7762236832496300, -301111394961352, -10641080278436, 1613674292871, -41302350960, -4362274933, 442854331, -12185165, -950201, 130578, -6484, -120, 46, -3],
    [3036025213716771179399, 44219336974558094370, -2107714678372979632, -26664378906915211, 7762236832496300, -301111394961352, -10641080278436, 1613674292871, -41302350960, -4362274933, 442854331, -12185165, -950201, 130578, -6484, -120, 46, -3],
    [3756206216440289367971, -83742203800488087809, 8621582516825187761, -652834675034197795, 42933010756252056, -2660925371192582, 168020203264377, -11422041763968, 813279728940, -57119177620, 3789301683, -232289110, 13470747, -815539, 56795, -4300, 306, -20],
    [3756206216440289367971, -83742203800488087809, 8621582516825187761, -652834675034197795, 42933010756252056, -2660925371192582, 168020203264377, -11422041763968, 813279728940, -57119177620, 3789301683, -232289110, 13470747, -815539, 56795, -4300, 306, -20]]]

def pairKBox : Shell → Shell → Prim → Prim → I := ![
  ![![![⟨112474633750256898218, 112474633750256898222⟩, ⟨239379385159130933138, 239379385159130933143⟩, ⟨89212244021808188769, 89212244021808188774⟩], ![⟨239379385159130933138, 239379385159130933143⟩, ⟨1353317934763172296453, 1353317934763172296462⟩, ⟨832889694041080392240, 832889694041080392249⟩], ![⟨89212244021808188769, 89212244021808188774⟩, ⟨832889694041080392240, 832889694041080392249⟩, ⟨933611267912176990702, 933611267912176990710⟩]], ![![⟨-16815316595511822014, -16815316595511822011⟩, ⟨23478120941027691690, 23478120941027691723⟩, ⟨17878045276906279442, 17878045276906280075⟩], ![⟨-166370746196767824614, -166370746196767824610⟩, ⟨275617264342945198568, 275617264342945198576⟩, ⟨218179656802853157484, 218179656802853157540⟩], ![⟨-207338212980474025515, -207338212980474025510⟩, ⟨511248950538379003314, 511248950538379003321⟩, ⟨454056703646772098505, 454056703646772098513⟩]], ![![⟨101986086524842218004, 101986086524842218016⟩, ⟨66943782382805050715, 66943782382805050805⟩, ⟨10700036998443600013, 10700036998443600393⟩], ![⟨1009050363128751638037, 1009050363128751638055⟩, ⟨785874738930897615781, 785874738930897615801⟩, ⟨130580852880703541023, 130580852880703541059⟩], ![⟨1257520951736154983810, 1257520951736154983828⟩, ⟨1457737549535793570301, 1457737549535793570317⟩, ⟨271753620329377099486, 271753620329377099495⟩]]],
  ![![![⟨-16815316595511822014, -16815316595511822011⟩, ⟨-166370746196767824614, -166370746196767824610⟩, ⟨-207338212980474025515, -207338212980474025510⟩], ![⟨23478120941027691690, 23478120941027691723⟩, ⟨275617264342945198567, 275617264342945198576⟩, ⟨511248950538379003314, 511248950538379003321⟩], ![⟨17878045276906279443, 17878045276906280076⟩, ⟨218179656802853157483, 218179656802853157540⟩, ⟨454056703646772098505, 454056703646772098513⟩]], ![![⟨47192717672144973041, 47192717672144973045⟩, ⟨-130504000510055198743, -130504000510055198738⟩, ⟨-120798316860802344903, -120798316860802344898⟩], ![⟨-130504000510055198743, -130504000510055198738⟩, ⟨753739249962160839950, 753739249962160839957⟩, ⟨1054658080995598895718, 1054658080995598895727⟩], ![⟨-120798316860802344903, -120798316860802344898⟩, ⟨1054658080995598895718, 1054658080995598895727⟩, ⟨2314722987985856696530, 2314722987985856696543⟩]], ![![⟨-286227176307728048022, -286227176307728048013⟩, ⟨-372109481511521711410, -372109481511521711401⟩, ⟨-72297974400474735294, -72297974400474735288⟩], ![⟨791516009363095023732, 791516009363095023748⟩, ⟨2149156504031405038148, 2149156504031405038167⟩, ⟨631214448367994977647, 631214448367994977657⟩], ![⟨732650350378140349962, 732650350378140349978⟩, ⟨3007174264063813431037, 3007174264063813431065⟩, ⟨1385365191159339097130, 1385365191159339097143⟩]]],
  ![![![⟨101986086524842218005, 101986086524842218016⟩, ⟨1009050363128751638038, 1009050363128751638055⟩, ⟨1257520951736154983811, 1257520951736154983829⟩], ![⟨66943782382805050716, 66943782382805050805⟩, ⟨785874738930897615781, 785874738930897615801⟩, ⟨1457737549535793570301, 1457737549535793570318⟩], ![⟨10700036998443600012, 10700036998443600393⟩, ⟨130580852880703541022, 130580852880703541059⟩, ⟨271753620329377099487, 271753620329377099494⟩]], ![![⟨-286227176307728048022, -286227176307728048013⟩, ⟨791516009363095023732, 791516009363095023749⟩, ⟨732650350378140349962, 732650350378140349978⟩], ![⟨-372109481511521711409, -372109481511521711402⟩, ⟨2149156504031405038149, 2149156504031405038168⟩, ⟨3007174264063813431037, 3007174264063813431065⟩], ![⟨-72297974400474735294, -72297974400474735288⟩, ⟨631214448367994977647, 631214448367994977657⟩, ⟨1385365191159339097130, 1385365191159339097143⟩]], ![![⟨1735988103635981782854, 1735988103635981782887⟩, ⟨2256870369498571604722, 2256870369498571604762⟩, ⟨438492337084255415739, 438492337084255415756⟩], ![⟨2256870369498571604720, 2256870369498571604762⟩, ⟨6127946340929395732486, 6127946340929395732547⟩, ⟨1799798321789365171360, 1799798321789365171387⟩], ![⟨438492337084255415737, 438492337084255415755⟩, ⟨1799798321789365171359, 1799798321789365171388⟩, ⟨829143151399712535146, 829143151399712535158⟩]]]]

def piInvBox : I := ⟨1503175937680384627962, 1503175937680384627968⟩
-- END MODEL DATA

end Bank

-- ============================================================================
-- 7. Fast Pure-Nat Kernel Evaluator (`FastTM`, reused by Overlap, CoreH & ERI)
-- ============================================================================

namespace FastTM
noncomputable section

structure Signed where
  pos : ℕ
  neg : ℕ

def signed (v : ℤ) : Signed := ⟨v.toNat, (-v).toNat⟩
def Signed.val (v : Signed) : ℤ := (v.pos : ℤ) - v.neg

def mulDown (n : ℕ) (u v : Signed) : Signed :=
  let a := Nat.add (Nat.mul u.pos v.pos) (Nat.mul u.neg v.neg)
  let b := Nat.add (Nat.mul u.neg v.pos) (Nat.mul u.pos v.neg)
  let m := spread n
  let t := Nat.land (Nat.sub (Nat.add a (Nat.mul H m)) b) (Nat.mul (D - 1) m)
  let r := Nat.add b t
  ⟨Nat.div (Nat.sub a r) D, Nat.div (Nat.add (Nat.sub r a) (D - 1)) D⟩

def plus (u v : Signed) : Signed :=
  ⟨Nat.add u.pos v.pos, Nat.add u.neg v.neg⟩

def hornerList (u : Signed) : List ℤ → Signed
  | [] => ⟨0, 0⟩
  | c :: cs => plus (signed c) (mulDown (3 * (cs.length + 1) + 1) u (hornerList u cs))

def fastAtAnchor (j : Fin 6) (k : Fin 9) (p : TM) : TM :=
  let (a, b) := N2TM.anchorPair k
  let L := Series.length a
  let u := (((TM.rat a).sub p).mul (TM.rat (1 / b))).quad
  let c := (hornerList (signed u.c) (N2TM.anchorCoeffs j k)).val
  let okFast := u.ok && decide (u.n = 3 ∧ u.m + u.e ≤ D ∧ 0 ≤ u.e ∧ 0 ≤ u.m)
  ⟨3 * L + 1, c, 2 * (D : ℤ), L * (100 + 2 * u.e) + N2TM.anchorTail j k, okFast⟩

def n2Cached (m : Option ℕ) (p : TM) : TM :=
  Series.bindNat (N2TM.anchorIdx (Series.choose p)).val fun ki =>
    fastAtAnchor (N2TM.modeIdx m) (Fin.ofNat 9 ki) p

private theorem signed_val (v : ℤ) : (signed v).val = v := by
  simp only [signed, Signed.val]; omega

private theorem plus_val (u v : Signed) : (plus u v).val = u.val + v.val := by
  change (↑(u.pos + v.pos) : ℤ) - ↑(u.neg + v.neg) = (↑u.pos - ↑u.neg) + (↑v.pos - ↑v.neg)
  omega

private theorem split_div (a b : ℕ) :
    (↑((a - b) / D) : ℤ) - ↑(((b - a) + (D - 1)) / D) = ((a : ℤ) - b) / D := by
  norm_num [D]; omega

private theorem mulDown_val (n : ℕ) (u v : Signed) :
    (mulDown n u v).val = shrink n (u.val * v.val) := by
  let a := u.pos * v.pos + u.neg * v.neg
  let b := u.neg * v.pos + u.pos * v.neg
  have hp : u.val * v.val = (a : ℤ) - b := by
    simp only [Signed.val, a, b, Nat.cast_add, Nat.cast_mul]; ring
  let t := ((a + H * spread n - b) &&& ((D - 1) * spread n))
  have ht : low n (u.val * v.val) = (t : ℤ) := by
    unfold low
    rw [hp, show ((a : ℤ) - b + ↑(H * spread n)).toNat = a + H * spread n - b by omega]
  change ↑((a - (b + t)) / D) - (↑(((b + t - a) + (D - 1)) / D) : ℤ) = _
  rw [split_div, shrink, ht, hp, Nat.cast_add b t, sub_add_eq_sub_sub]

private theorem hornerList_val (u : Signed) (cs : List ℤ) :
    (hornerList u cs).val = N2TM.codeList u.val cs := by
  induction cs with
  | nil => simp [hornerList, N2TM.codeList, Signed.val]
  | cons c cs ih => rw [hornerList, N2TM.codeList, plus_val, mulDown_val, signed_val, ih]

private theorem fastAtAnchor_eq (j : Fin 6) (k : Fin 9) (p : TM) :
    fastAtAnchor j k p = N2TM.atAnchor j k p := by
  simp only [fastAtAnchor, N2TM.atAnchor, hornerList_val, signed_val]

theorem n2Cached_eq (m : Option ℕ) : n2Cached m = N2TM.n2SeriesModel m := by
  funext p
  simp only [n2Cached, N2TM.n2SeriesModel, fastAtAnchor_eq]

structure NatTM where
  n : ℕ
  c : Signed
  m : ℕ
  e : ℕ
  ok : Bool

def forceNatTM {α : Type} (p : NatTM) (f : NatTM → α) : α :=
  match p with
  | ⟨n, ⟨cp, cn⟩, m, e, ok⟩ =>
    Series.bindNat n fun n => Series.bindNat cp fun cp =>
      Series.bindNat cn fun cn => Series.bindNat m fun m =>
        Series.bindNat e fun e =>
          if ok then f ⟨n, ⟨cp, cn⟩, m, e, true⟩ else f ⟨n, ⟨cp, cn⟩, m, e, false⟩

theorem forceNatTM_eq {α : Type} (p : NatTM) (f : NatTM → α) : forceNatTM p f = f p := by
  cases p with
  | mk _ c _ _ b =>
    cases c
    cases b <;> simp [forceNatTM, Series.bindNat_eq]

def ofTM (p : TM) : NatTM :=
  ⟨p.n, signed p.c, p.m.toNat, p.e.toNat, p.ok && decide (0 ≤ p.m ∧ 0 ≤ p.e)⟩

def toTM (p : NatTM) : TM := ⟨p.n, p.c.val, p.m, p.e, p.ok⟩

def fastAdd (p q : NatTM) : NatTM :=
  ⟨max p.n q.n, plus p.c q.c, p.m + q.m, p.e + q.e, p.ok && q.ok⟩

def fastMul (p q : NatTM) : NatTM :=
  let n := p.n + q.n
  let m := p.m * q.m
  ⟨n, mulDown n p.c q.c, m / D + n,
    (p.e * (q.m + q.e) + p.m * q.e) / D + 1 + n,
    p.ok && q.ok && decide (m < H)⟩

def minus (q : NatTM) : NatTM := { q with c := ⟨q.c.neg, q.c.pos⟩ }

def fastSub (p q : NatTM) : NatTM := fastAdd p (minus q)

def scalar (x : ℚ) : NatTM := ofTM (TM.rat x)

def fastAuxCTM (s : SubInt) (m : Option ℕ) (c : ℚ) : NatTM :=
  if c = 0 then
    match m with
    | none => ofTM (TM.rat 1)
    | some k => ofTM (TM.rat (1 / (2 * (k : ℚ) + 1)))
  else if decide (52 ≤ c * (subMinQ s) ^ 2) then
    match m with
    | none => ofTM ⟨1, 0, 0, 1, true⟩
    | some k =>
      if hk : k < 5 then
        let kc := N2TM.asympConst k c
        let prod := ({ TM.fixed kc.i with ok := kc.ok }).mul (N2TM.invRPowTable s ⟨k, hk⟩)
        ofTM { prod with e := prod.e + 1, ok := prod.ok && decide (k ≤ 4) }
      else
        let kc := N2TM.asympConst k c
        let prod := ({ TM.fixed kc.i with ok := kc.ok }).mul (N2TM.invRPowTM s k)
        ofTM { prod with e := prod.e + 1, ok := prod.ok && decide (k ≤ 4) }
  else
    let p := (TM.rat c).mul (N2TM.r2TM s)
    let res := Series.memo p (n2Cached m)
    match m with
    | none => ofTM res
    | some k => ofTM { res with ok := res.ok && decide (k ≤ 4) }

def Matches (s : SubInt) (q : NatTM) (f : F) : Prop :=
  q.ok = true → toTM q = f.tm s

theorem ofTM_matches (s : SubInt) (f : F) : Matches s (ofTM (f.tm s)) f := by
  intro h
  simp only [ofTM, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  simp only [toTM, ofTM, signed_val, Int.toNat_of_nonneg h.2.1, Int.toNat_of_nonneg h.2.2,
    decide_eq_true h.2, Bool.and_true]

theorem scalar_matches (s : SubInt) (x : ℚ) : Matches s (scalar x) (F.rat x) :=
  ofTM_matches s (F.rat x)

theorem add_matches {s : SubInt} {p q : NatTM} {a b : F}
    (ha : Matches s p a) (hb : Matches s q b) : Matches s (fastAdd p q) (a + b) := by
  intro h
  obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp h
  change toTM (fastAdd p q) = (a.tm s).add (b.tm s)
  rw [← ha hp, ← hb hq]
  simp only [toTM, fastAdd, TM.add, plus_val, Nat.cast_add]

theorem neg_matches {s : SubInt} {q : NatTM} {b : F}
    (hb : Matches s q b) : Matches s (minus q) (-b) := by
  intro h
  change toTM (minus q) = (b.tm s).neg
  rw [← hb h]
  simp only [toTM, minus, TM.neg, Signed.val, neg_sub]

theorem sub_matches {s : SubInt} {p q : NatTM} {a b : F}
    (ha : Matches s p a) (hb : Matches s q b) : Matches s (fastSub p q) (a - b) :=
  add_matches ha (neg_matches hb)

theorem mul_matches {s : SubInt} {p q : NatTM} {a b : F}
    (ha : Matches s p a) (hb : Matches s q b) : Matches s (fastMul p q) (a * b) := by
  intro h
  change ((p.ok && q.ok) && decide (p.m * q.m < H)) = true at h
  obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  change toTM (fastMul p q) = (a.tm s).mul (b.tm s)
  rw [← ha hp, ← hb hq]
  have hh : decide (p.m * q.m < H) = decide ((p.m : ℤ) * q.m < H) := by
    simp only [← Nat.cast_mul, Nat.cast_lt]
  unfold toTM fastMul TM.mul
  dsimp only
  rw [mulDown_val, hh]
  simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_ediv, Nat.cast_one]

theorem fastAuxCTM_matches (s : SubInt) (m : Option ℕ) (c : ℚ) :
    Matches s (fastAuxCTM s m c) (F.auxC m c) := by
  have heq : fastAuxCTM s m c = ofTM ((F.auxC m c).tm s) := by
    unfold fastAuxCTM F.auxC N2TM.auxCTM
    dsimp only
    split_ifs
    · cases m <;> rfl
    · cases m with
      | none => rfl
      | some k =>
        dsimp only
        split_ifs with hk
        · rw [← N2TM.invRPowTable_eq s ⟨k, hk⟩]
        · rfl
    · cases m <;> simp only [n2Cached_eq]
  rw [heq]
  exact ofTM_matches s (F.auxC m c)

def collect (f : Prim → NatTM) : NatTM := fastAdd (fastAdd (f 0) (f 1)) (f 2)

theorem collect_matches {s : SubInt} {g : Prim → NatTM} {f : Prim → F}
    (h : ∀ i, Matches s (g i) (f i)) : Matches s (collect g) (F.total f) :=
  add_matches (add_matches (h 0) (h 1)) (h 2)

def fastSelect (i : AO) (f : AO → NatTM) : NatTM :=
  let d := Sym.saoDef i
  if d.2.2 then fastAdd (f d.1) (f d.2.1) else fastSub (f d.1) (f d.2.1)

theorem fastSelect_matches {s : SubInt} (i : AO) {g : AO → NatTM} {f : AO → F}
    (h : ∀ a, Matches s (g a) (f a)) : Matches s (fastSelect i g) (Sym.select i f) := by
  unfold fastSelect Sym.select
  dsimp only
  split
  · exact add_matches (h _) (h _)
  · exact sub_matches (h _) (h _)

theorem pairKBox_eq :
    ∀ s t : Shell, ∀ i j : Prim,
      (Atom.pairK s t i j).i = Bank.pairKBox s t i j ∧ (Atom.pairK s t i j).ok = true := by
  decide +kernel

theorem piInvBox_eq : K.pi.inv.i = Bank.piInvBox ∧ K.pi.inv.ok = true := by
  decide +kernel

def fastPairK (sa sb : Shell) (i j : Prim) : NatTM :=
  ofTM { TM.fixed (Bank.pairKBox sa sb i j) with ok := true }

theorem fastPairK_matches (s : SubInt) (sa sb : Shell) (i j : Prim) :
    Matches s (fastPairK sa sb i j) (F.const (Atom.pairK sa sb i j)) := by
  have h := pairKBox_eq sa sb i j
  have heq : fastPairK sa sb i j = ofTM ((F.const (Atom.pairK sa sb i j)).tm s) := by
    unfold fastPairK F.const
    dsimp only
    rw [h.1, h.2]
  rw [heq]
  exact ofTM_matches s _

def fastFactorK (rho : ℚ) : NatTM :=
  let rpi := (IntInterval.rat rho).mul Bank.piInvBox
  ofTM { TM.fixed ((IntInterval.rat 2).mul rpi.sqrt) with ok := decide (0 ≤ rpi.lo) }

theorem fastFactorK_matches (s : SubInt) (rho : ℚ) :
    Matches s (fastFactorK rho) (F.const (Atom.factorK rho)) := by
  have hpi := piInvBox_eq
  have heq : fastFactorK rho = ofTM ((F.const (Atom.factorK rho)).tm s) := by
    unfold fastFactorK F.const Atom.factorK
    change ofTM { TM.fixed ((IntInterval.rat 2).mul ((IntInterval.rat rho).mul Bank.piInvBox).sqrt) with
        ok := decide (0 ≤ ((IntInterval.rat rho).mul Bank.piInvBox).lo) } =
      ofTM { TM.fixed ((IntInterval.rat 2).mul ((IntInterval.rat rho).mul K.pi.inv.i).sqrt) with
        ok := true && ((true && K.pi.inv.ok) && decide (0 ≤ ((IntInterval.rat rho).mul K.pi.inv.i).lo)) }
    rw [hpi.1, hpi.2]
    simp only [Bool.true_and]
  rw [heq]
  exact ofTM_matches s _

def fastPrimOverlap (s : SubInt) (a b : AO) (i j : Prim) : NatTM :=
  let sa := Atom.shell a; let sb := Atom.shell b
  let xa := Atom.axis a; let xb := Atom.axis b
  let za := Atom.site a; let zb := Atom.site b
  let al := Atom.exponent sa i; let be := Atom.exponent sb j
  let p := al + be
  let mu := al * be / p
  let zp := (al * za + be * zb) / p
  let cExp := mu * (za - zb) ^ 2
  let rT := ofTM (N2TM.rTM s)
  let r2T := fastMul rT rT
  let rad := fastMul (fastPairK sa sb i j) (fastAuxCTM s none cExp)
  let arg := fastMul (scalar cExp) r2T
  let inv2p := (1 : ℚ) / (2 * p)
  if xa = 0 ∧ xb = 0 then rad
  else if (xa = 1 ∧ xb = 1) ∨ (xa = 2 ∧ xb = 2) then fastMul rad (scalar inv2p)
  else if xa = 0 ∧ xb = 3 then fastMul rad (fastMul (scalar (zp - zb)) rT)
  else if xa = 3 ∧ xb = 0 then fastMul rad (fastMul (scalar (zp - za)) rT)
  else if xa = 3 ∧ xb = 3 then
    fastMul (fastMul rad (scalar inv2p)) (fastSub (scalar 1) (fastMul (scalar 2) arg))
  else scalar 0

def fastOverlap (s : SubInt) (i j : AO) : NatTM :=
  if Sym.irrep i = Sym.irrep j then
    fastSelect (min i j) fun a => fastSelect (max i j) fun b =>
      collect fun p => collect fun q => fastPrimOverlap s a b p q
  else scalar 0

private theorem fastPrimOverlap_matches (s : SubInt) (a b : AO) (i j : Prim) :
    Matches s (fastPrimOverlap s a b i j) (Atom.primOverlap a b i j) := by
  unfold fastPrimOverlap Atom.primOverlap
  dsimp only
  let cExp := Atom.exponent (Atom.shell a) i * Atom.exponent (Atom.shell b) j /
    (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j) *
    (Atom.site a - Atom.site b) ^ 2
  have hR : Matches s (ofTM (N2TM.rTM s)) F.Rvar := ofTM_matches s F.Rvar
  have hR2 : Matches s (fastMul (ofTM (N2TM.rTM s)) (ofTM (N2TM.rTM s))) F.R2 := mul_matches hR hR
  have hrad := mul_matches (fastPairK_matches s (Atom.shell a) (Atom.shell b) i j)
    (fastAuxCTM_matches s none cExp)
  have harg := mul_matches (scalar_matches s cExp) hR2
  split_ifs
  · exact hrad
  · exact mul_matches hrad (scalar_matches s _)
  · exact mul_matches hrad (mul_matches (scalar_matches s _) hR)
  · exact mul_matches hrad (mul_matches (scalar_matches s _) hR)
  · exact mul_matches (mul_matches hrad (scalar_matches s _))
      (sub_matches (scalar_matches s _) (mul_matches (scalar_matches s _) harg))
  · exact scalar_matches s 0

theorem fastOverlap_matches (s : SubInt) (i j : AO) :
    Matches s (fastOverlap s i j) (Sym.overlapF i j) := by
  unfold fastOverlap Sym.overlapF Atom.one
  split_ifs
  · refine fastSelect_matches _ fun a => fastSelect_matches _ fun b =>
      collect_matches fun p => collect_matches fun q => fastPrimOverlap_matches s a b p q
  · exact scalar_matches _ _

def fastPrimKinetic (s : SubInt) (a b : AO) (i j : Prim) : NatTM :=
  let sa := Atom.shell a; let sb := Atom.shell b
  let xa := Atom.axis a; let xb := Atom.axis b
  let za := Atom.site a; let zb := Atom.site b
  let al := Atom.exponent sa i; let be := Atom.exponent sb j
  let p := al + be
  let mu := al * be / p
  let zp := (al * za + be * zb) / p
  let cExp := mu * (za - zb) ^ 2
  let rT := ofTM (N2TM.rTM s)
  let r2T := fastMul rT rT
  let rad := fastMul (fastPairK sa sb i j) (fastAuxCTM s none cExp)
  let arg := fastMul (scalar cExp) r2T
  let inv2p := (1 : ℚ) / (2 * p)
  if xa = 0 ∧ xb = 0 then fastMul (fastMul rad (scalar mu)) (fastSub (scalar 3) (fastMul (scalar 2) arg))
  else if (xa = 1 ∧ xb = 1) ∨ (xa = 2 ∧ xb = 2) then
    fastMul (fastMul (fastMul rad (scalar inv2p)) (scalar mu)) (fastSub (scalar 5) (fastMul (scalar 2) arg))
  else if xa = 0 ∧ xb = 3 then
    fastMul (fastMul (fastMul rad (fastMul (scalar (zp - zb)) rT)) (scalar mu)) (fastSub (scalar 5) (fastMul (scalar 2) arg))
  else if xa = 3 ∧ xb = 0 then
    fastMul (fastMul (fastMul rad (fastMul (scalar (zp - za)) rT)) (scalar mu)) (fastSub (scalar 5) (fastMul (scalar 2) arg))
  else if xa = 3 ∧ xb = 3 then
    fastMul (fastMul rad (scalar (inv2p * mu)))
      (fastAdd (fastSub (scalar 5) (fastMul (scalar 16) arg)) (fastMul (scalar 4) (fastMul arg arg)))
  else scalar 0

def fastPrimNucSite (s : SubInt) (xa xb : ℕ) (p pa pb pc : ℚ) : NatTM :=
  let cNuc := p * pc ^ 2
  let inv2p := (1 : ℚ) / (2 * p)
  let rT := ofTM (N2TM.rTM s)
  let r2T := fastMul rT rT
  if xa = 0 ∧ xb = 0 then fastAuxCTM s (some 0) cNuc
  else if (xa = 1 ∧ xb = 1) ∨ (xa = 2 ∧ xb = 2) then
    fastMul (scalar inv2p) (fastSub (fastAuxCTM s (some 0) cNuc) (fastAuxCTM s (some 1) cNuc))
  else if xa = 0 ∧ xb = 3 then
    fastSub (fastMul (fastMul (scalar pb) rT) (fastAuxCTM s (some 0) cNuc))
      (fastMul (fastMul (scalar pc) rT) (fastAuxCTM s (some 1) cNuc))
  else if xa = 3 ∧ xb = 0 then
    fastSub (fastMul (fastMul (scalar pa) rT) (fastAuxCTM s (some 0) cNuc))
      (fastMul (fastMul (scalar pc) rT) (fastAuxCTM s (some 1) cNuc))
  else if xa = 3 ∧ xb = 3 then
    let c0 := fastAdd (scalar inv2p) (fastMul (scalar (pa * pb)) r2T)
    let c1 := minus (fastAdd (scalar inv2p) (fastMul (scalar ((pa + pb) * pc)) r2T))
    let c2 := fastMul (scalar (pc * pc)) r2T
    fastAdd (fastAdd (fastMul c0 (fastAuxCTM s (some 0) cNuc))
      (fastMul c1 (fastAuxCTM s (some 1) cNuc))) (fastMul c2 (fastAuxCTM s (some 2) cNuc))
  else scalar 0

def fastPrimNuclear (s : SubInt) (a b : AO) (i j : Prim) : NatTM :=
  let sa := Atom.shell a; let sb := Atom.shell b
  let xa := Atom.axis a; let xb := Atom.axis b
  if (xa = 1 ∨ xa = 2 ∨ xb = 1 ∨ xb = 2) ∧ xa ≠ xb then scalar 0
  else
    let za := Atom.site a; let zb := Atom.site b
    let al := Atom.exponent sa i; let be := Atom.exponent sb j
    let p := al + be
    let mu := al * be / p
    let zp := (al * za + be * zb) / p
    let cExp := mu * (za - zb) ^ 2
    let rad := fastMul (fastPairK sa sb i j) (fastAuxCTM s none cExp)
    let pa := zp - za; let pb := zp - zb
    let nuc := fastAdd (fastPrimNucSite s xa xb p pa pb (zp - (-1/2)))
      (fastPrimNucSite s xa xb p pa pb (zp - (1/2)))
    minus (fastMul (fastMul (fastMul rad (fastFactorK p)) (scalar 7)) nuc)

def fastCore (s : SubInt) (i j : AO) : NatTM :=
  if Sym.irrep i = Sym.irrep j then
    fastSelect (min i j) fun a => fastSelect (max i j) fun b =>
      fastAdd (collect fun p => collect fun q => fastPrimKinetic s a b p q)
        (collect fun p => collect fun q => fastPrimNuclear s a b p q)
  else scalar 0

private theorem fastPrimKinetic_matches (s : SubInt) (a b : AO) (i j : Prim) :
    Matches s (fastPrimKinetic s a b i j) (Atom.primKinetic a b i j) := by
  unfold fastPrimKinetic Atom.primKinetic
  dsimp only
  let cExp := Atom.exponent (Atom.shell a) i * Atom.exponent (Atom.shell b) j /
    (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j) *
    (Atom.site a - Atom.site b) ^ 2
  have hR : Matches s (ofTM (N2TM.rTM s)) F.Rvar := ofTM_matches s F.Rvar
  have hR2 : Matches s (fastMul (ofTM (N2TM.rTM s)) (ofTM (N2TM.rTM s))) F.R2 := mul_matches hR hR
  have hrad := mul_matches (fastPairK_matches s (Atom.shell a) (Atom.shell b) i j)
    (fastAuxCTM_matches s none cExp)
  have harg := mul_matches (scalar_matches s cExp) hR2
  split_ifs
  · exact mul_matches (mul_matches hrad (scalar_matches s _))
      (sub_matches (scalar_matches s _) (mul_matches (scalar_matches s _) harg))
  · exact mul_matches (mul_matches (mul_matches hrad (scalar_matches s _)) (scalar_matches s _))
      (sub_matches (scalar_matches s _) (mul_matches (scalar_matches s _) harg))
  · exact mul_matches (mul_matches (mul_matches hrad (mul_matches (scalar_matches s _) hR))
      (scalar_matches s _)) (sub_matches (scalar_matches s _) (mul_matches (scalar_matches s _) harg))
  · exact mul_matches (mul_matches (mul_matches hrad (mul_matches (scalar_matches s _) hR))
      (scalar_matches s _)) (sub_matches (scalar_matches s _) (mul_matches (scalar_matches s _) harg))
  · exact mul_matches (mul_matches hrad (scalar_matches s _))
      (add_matches (sub_matches (scalar_matches s _) (mul_matches (scalar_matches s _) harg))
        (mul_matches (scalar_matches s _) (mul_matches harg harg)))
  · exact scalar_matches s 0

private theorem fastPrimNucSite_matches (s : SubInt) (xa xb : ℕ) (p pa pb pc : ℚ) :
    Matches s (fastPrimNucSite s xa xb p pa pb pc) (Atom.primNucSite xa xb p pa pb pc) := by
  unfold fastPrimNucSite Atom.primNucSite
  dsimp only
  have hR : Matches s (ofTM (N2TM.rTM s)) F.Rvar := ofTM_matches s F.Rvar
  have hR2 : Matches s (fastMul (ofTM (N2TM.rTM s)) (ofTM (N2TM.rTM s))) F.R2 := mul_matches hR hR
  split_ifs
  · exact fastAuxCTM_matches s (some 0) _
  · exact mul_matches (scalar_matches s _)
      (sub_matches (fastAuxCTM_matches s (some 0) _) (fastAuxCTM_matches s (some 1) _))
  · exact sub_matches (mul_matches (mul_matches (scalar_matches s _) hR) (fastAuxCTM_matches s (some 0) _))
      (mul_matches (mul_matches (scalar_matches s _) hR) (fastAuxCTM_matches s (some 1) _))
  · exact sub_matches (mul_matches (mul_matches (scalar_matches s _) hR) (fastAuxCTM_matches s (some 0) _))
      (mul_matches (mul_matches (scalar_matches s _) hR) (fastAuxCTM_matches s (some 1) _))
  · exact add_matches
      (add_matches
        (mul_matches (add_matches (scalar_matches s _) (mul_matches (scalar_matches s _) hR2))
          (fastAuxCTM_matches s (some 0) _))
        (mul_matches (neg_matches (add_matches (scalar_matches s _) (mul_matches (scalar_matches s _) hR2)))
          (fastAuxCTM_matches s (some 1) _)))
      (mul_matches (mul_matches (scalar_matches s _) hR2) (fastAuxCTM_matches s (some 2) _))
  · exact scalar_matches s 0

private theorem fastPrimNuclear_matches (s : SubInt) (a b : AO) (i j : Prim) :
    Matches s (fastPrimNuclear s a b i j) (Atom.primNuclear a b i j) := by
  unfold fastPrimNuclear Atom.primNuclear
  dsimp only
  split_ifs
  · exact scalar_matches _ _
  · exact neg_matches (mul_matches (mul_matches (mul_matches
      (mul_matches (fastPairK_matches _ _ _ _ _) (fastAuxCTM_matches _ _ _))
      (fastFactorK_matches _ _)) (scalar_matches _ _))
      (add_matches (fastPrimNucSite_matches _ _ _ _ _ _ _) (fastPrimNucSite_matches _ _ _ _ _ _ _)))

theorem fastCore_matches (s : SubInt) (i j : AO) :
    Matches s (fastCore s i j) (Sym.coreF i j) := by
  unfold fastCore Sym.coreF Atom.one
  split_ifs
  · refine fastSelect_matches _ fun a => fastSelect_matches _ fun b =>
      add_matches (collect_matches fun p => collect_matches fun q => fastPrimKinetic_matches s a b p q)
        (collect_matches fun p => collect_matches fun q => fastPrimNuclear_matches s a b p q)
  · exact scalar_matches _ _

end
end FastTM


end
end W4_CoupledCluster.CCN2Integrals

/-! The data module also supplies the first-principles formulas and Taylor arithmetic
shared by the Cholesky proof and all seven ERI shards. -/
namespace W4_CoupledCluster.CCN2ERIData

open CCH4PolyEnvelope (IntInterval)
open CCBeH2Integrals (PolyEnv K)
open CCBeH2Integrals.Packed (TM I D)
open CCBeH2Integrals.Bank (unpack zeroEnv)
open CCN2Integrals

noncomputable section

abbrev Quartet := Sym.Quartet

-- ============================================================================
-- 1. Model Data & Precomputed Exact Constant Boxes (emitted by stage9_n2_first_principles.py)
-- ============================================================================

-- BEGIN ERI DATA
def aoRep : Fin 199 → Quartet := ![
  ((0,0),(0,0)),
  ((0,0),(0,1)),
  ((0,0),(0,5)),
  ((0,0),(0,6)),
  ((0,0),(0,9)),
  ((0,0),(1,1)),
  ((0,0),(1,5)),
  ((0,0),(1,6)),
  ((0,0),(1,9)),
  ((0,0),(2,2)),
  ((0,0),(2,7)),
  ((0,0),(4,4)),
  ((0,0),(4,5)),
  ((0,0),(4,6)),
  ((0,0),(4,9)),
  ((0,0),(5,5)),
  ((0,0),(5,6)),
  ((0,0),(5,9)),
  ((0,0),(6,6)),
  ((0,0),(6,9)),
  ((0,0),(7,7)),
  ((0,0),(9,9)),
  ((0,1),(0,1)),
  ((0,1),(0,5)),
  ((0,1),(0,6)),
  ((0,1),(0,9)),
  ((0,1),(1,1)),
  ((0,1),(1,5)),
  ((0,1),(1,6)),
  ((0,1),(1,9)),
  ((0,1),(2,2)),
  ((0,1),(2,7)),
  ((0,1),(4,4)),
  ((0,1),(4,5)),
  ((0,1),(4,6)),
  ((0,1),(4,9)),
  ((0,1),(5,6)),
  ((0,1),(5,9)),
  ((0,1),(6,6)),
  ((0,1),(6,9)),
  ((0,1),(7,7)),
  ((0,1),(9,9)),
  ((0,2),(0,2)),
  ((0,2),(0,7)),
  ((0,2),(1,2)),
  ((0,2),(1,7)),
  ((0,2),(2,5)),
  ((0,2),(2,6)),
  ((0,2),(2,9)),
  ((0,2),(4,7)),
  ((0,2),(5,7)),
  ((0,2),(6,7)),
  ((0,2),(7,9)),
  ((0,4),(0,4)),
  ((0,4),(0,5)),
  ((0,4),(0,6)),
  ((0,4),(0,9)),
  ((0,4),(1,4)),
  ((0,4),(1,5)),
  ((0,4),(1,6)),
  ((0,4),(1,9)),
  ((0,4),(2,7)),
  ((0,4),(4,5)),
  ((0,4),(4,6)),
  ((0,4),(4,9)),
  ((0,4),(5,9)),
  ((0,4),(6,6)),
  ((0,4),(6,9)),
  ((0,4),(7,7)),
  ((0,4),(9,9)),
  ((0,5),(0,5)),
  ((0,5),(0,6)),
  ((0,5),(0,9)),
  ((0,5),(1,1)),
  ((0,5),(1,4)),
  ((0,5),(1,6)),
  ((0,5),(1,9)),
  ((0,5),(2,2)),
  ((0,5),(2,7)),
  ((0,5),(4,4)),
  ((0,5),(4,9)),
  ((0,6),(0,6)),
  ((0,6),(0,9)),
  ((0,6),(1,1)),
  ((0,6),(1,4)),
  ((0,6),(1,5)),
  ((0,6),(1,6)),
  ((0,6),(1,9)),
  ((0,6),(2,2)),
  ((0,6),(2,7)),
  ((0,6),(4,4)),
  ((0,6),(4,5)),
  ((0,6),(4,6)),
  ((0,6),(4,9)),
  ((0,6),(6,6)),
  ((0,6),(6,9)),
  ((0,6),(7,7)),
  ((0,6),(9,9)),
  ((0,7),(0,7)),
  ((0,7),(1,2)),
  ((0,7),(1,7)),
  ((0,7),(2,4)),
  ((0,7),(2,5)),
  ((0,7),(2,6)),
  ((0,7),(2,9)),
  ((0,7),(4,7)),
  ((0,7),(6,7)),
  ((0,7),(7,9)),
  ((0,9),(0,9)),
  ((0,9),(1,1)),
  ((0,9),(1,4)),
  ((0,9),(1,6)),
  ((0,9),(1,9)),
  ((0,9),(2,2)),
  ((0,9),(2,7)),
  ((0,9),(4,4)),
  ((0,9),(4,5)),
  ((0,9),(4,6)),
  ((0,9),(4,9)),
  ((0,9),(6,6)),
  ((0,9),(6,9)),
  ((0,9),(7,7)),
  ((0,9),(9,9)),
  ((1,1),(1,1)),
  ((1,1),(1,6)),
  ((1,1),(1,9)),
  ((1,1),(2,2)),
  ((1,1),(2,7)),
  ((1,1),(4,4)),
  ((1,1),(4,6)),
  ((1,1),(4,9)),
  ((1,1),(6,6)),
  ((1,1),(6,9)),
  ((1,1),(7,7)),
  ((1,1),(9,9)),
  ((1,2),(1,2)),
  ((1,2),(1,7)),
  ((1,2),(2,6)),
  ((1,2),(2,9)),
  ((1,2),(4,7)),
  ((1,2),(6,7)),
  ((1,2),(7,9)),
  ((1,4),(1,4)),
  ((1,4),(1,6)),
  ((1,4),(1,9)),
  ((1,4),(2,7)),
  ((1,4),(4,6)),
  ((1,4),(4,9)),
  ((1,4),(6,9)),
  ((1,4),(7,7)),
  ((1,4),(9,9)),
  ((1,6),(1,6)),
  ((1,6),(1,9)),
  ((1,6),(2,2)),
  ((1,6),(2,7)),
  ((1,6),(4,4)),
  ((1,6),(4,9)),
  ((1,7),(1,7)),
  ((1,7),(2,4)),
  ((1,7),(2,6)),
  ((1,7),(2,9)),
  ((1,7),(4,7)),
  ((1,7),(7,9)),
  ((1,9),(1,9)),
  ((1,9),(2,2)),
  ((1,9),(2,7)),
  ((1,9),(4,4)),
  ((1,9),(4,6)),
  ((1,9),(4,9)),
  ((1,9),(7,7)),
  ((1,9),(9,9)),
  ((2,2),(2,2)),
  ((2,2),(2,7)),
  ((2,2),(3,3)),
  ((2,2),(3,8)),
  ((2,2),(4,4)),
  ((2,2),(4,9)),
  ((2,2),(7,7)),
  ((2,2),(8,8)),
  ((2,2),(9,9)),
  ((2,3),(2,3)),
  ((2,3),(2,8)),
  ((2,3),(7,8)),
  ((2,4),(2,4)),
  ((2,4),(2,9)),
  ((2,4),(4,7)),
  ((2,4),(7,9)),
  ((2,7),(2,7)),
  ((2,7),(3,8)),
  ((2,7),(4,4)),
  ((2,7),(4,9)),
  ((2,8),(2,8)),
  ((2,8),(3,7)),
  ((2,9),(2,9)),
  ((2,9),(4,7)),
  ((4,4),(4,4)),
  ((4,4),(4,9)),
  ((4,4),(9,9)),
  ((4,9),(4,9))]

def aoEriEnv : SubInt → Fin 199 → PolyEnv := ![
  ![
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000842aa848f17de95b5d9d 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080a40eac0b5442eb2f3f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7fffffffc22be9d603ef8000000175c6749023c77ffffff95baf2eb1b68580000018be7d07a08ed27fffffba16757d42e3018000008cac2e22276edf7fffff4ba46ac74399958000006f004309dadbd3 0x800000000000000027ef7fffffffffffffff19e5800000000000000185f1800000000000002e32137ffffffffffffc9056758000000000002c893efe7ffffffffffe22cb1ffb800000000010b401f921,
    unpack 0x800000002933f2ecd2a67ffffffd940cec03c358800000105de430f55354800000316680afa223fe7ffff49fe0229b3b7edd8000c439c7896bbcfd397ff8073848cf37e75a1f80253aacc4a86314a426 0x80000000000000000040800000000000000038e17ffffffffffffffcb77b8000000000000019e7ce7fffffffffffffa4c66a7fffffffffffff37a39b80000000000011d442f77ffffffffffd43833269,
    unpack 0x80000000bc5e068998248000000261ae6561e0007fffff9db20960e6381f80000238066d38a28532800010c010092724a8f17ffe77d6c0813b599df3800e075dae3f2749bb3e7fc193c9ec1b37bac494 0x80000000000000002ebd7fffffffffffffffd66e7ffffffffffffff24b7e80000000000000dffba17ffffffffffff705309d800000000000337ba93e80000000000150bb9b8c7fffffffffd30be80ae3,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080f848ff8b83c796a3f0 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000009e1e5d58db87ffffffff097e807c5a37ffffff9653e9563863c80000091cafcb2b9b0cf7ffff85ca93ee116141f80004b5f3cdbdef4836e7ffdfce35d5cd07eb12c8006f0d368764709ffba 0x7ffffffffffffffffff97fffffffffffffffffa87fffffffffffffffeebc80000000000000021a9e7fffffffffffffe938b97fffffffffffffdab6de80000000000016b382457ffffffffffe317ff9fa,
    unpack 0x7ffffffff9911bc7e17d7fffffffe30f8b72ff58800000096a7eb9b4b1a77fffff5bc17eed9f7d6580000208a50b8fde0ab980009b499d07dbc64e527ff341bf56cfb02960c780576d2f49636e53b2d9 0x80000000000000000027800000000000000001607fffffffffffffffde308000000000000000c836800000000000000923c27fffffffffffff5334da7ffffffffffffbede7678000000000010a7fc883,
    unpack 0x800000001d6442bead9a7fffffff365dca8ba3517fffffefb2dd9cfc9d78800001c5a518f56dc6167fffeeb704ce2195bc747fffd0fc7f103a5c1470800cc7b53ff3297f1f367f93ab8a549116285539 0x8000000000000000022a7ffffffffffffffff42f7fffffffffffffffc52c8000000000000006471e7fffffffffffffbf4dc280000000000002c71dad7fffffffffffedbe1d4e7ffffffffffdfe40cfc6,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080f7956c144418326f96 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffff96724fa8b007fffffff9313236454ea8000000b7d1158c6ca897fffffc3d694abfe53f97ffff8b7e447da6712028000c4df8f91799c476d7ff6e391df1a7a2c1c97802f0d30dc64ab0cc6c3 0x7fffffffffffffffff7980000000000000000a207ffffffffffffffface47ffffffffffffffe9dd9800000000000004afa8f7ffffffffffffc7e9e898000000000000537a62780000000000182df7436,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080f7956c144418326f96 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7fffffffecd567697b4b7fffffff86c79d414f6380000005fdc933d74b848000007415c1cef351707ffff3ef44b7cab24d63800085e7c317e2e229d77ffc8bb30658d0a399a5800b9d22c3b5daf88dc8 0x7ffffffffffffffffbba800000000000000005b8800000000000000156727fffffffffffffdd426e80000000000001fdc83c7ffffffffffff06d3fa17ffffffffffff98a753d8000000000059ef4cc3b,
    unpack 0x7fffffffec1f6196fb8180000000b3015e28350d80000005c8ac4058854b7ffffef0767f4bb86d8880000e967adf3c49cc8e7fffdeeba6939670d4c17ff8f0d3829034a1854a8049c6c9ce2f45f72527 0x7fffffffffffffffff857ffffffffffffffff5b98000000000000000e8127ffffffffffffff8369e8000000000000005417c800000000000023bd7c37fffffffffffe066289e80000000000226328a27,
    unpack 0x800000001b7253dac7307ffffffaa1c3286fdb898000002271a14ff5ee13800001d0944f2e5953e87fffd65937b2de363bf080012b8ac661143cdf0f800245af4ac35cf429617fb5a650dcdbc59de7b4 0x7ffffffffffffffff72480000000000000002ec68000000000000002d2577fffffffffffffb5d4f080000000000002a757c38000000000000447c23e7ffffffffffe61fa33cc8000000000100d0e8d0c,
    unpack 0x7fffffffe39f0c7411c8800000017a342942216b7fffffec89211e66cabc800001035b719d0c91ce7ffff2800243bd2ba49f8000b3e1f687f3b1ee757ff6a31f380a1a55fd8b807cc19f306093b539fb 0x7fffffffffffffffff9a8000000000000000085d7fffffffffffffff7409800000000000000824377fffffffffffff8dcb7e8000000000000612beb77fffffffffffae6e912780000000000441a9a978,
    unpack 0x7ffffffff998b172ece68000000057e950c8a3697ffffffb6f5957949ab38000003cef85130c9cd87ffffcd3c13317789ab680002a476c25f7ad451f7ffdcca4b1aa396b4381801d528c145768f4d018 0x800000000000000000dd7ffffffffffffffff43e800000000000000075fe7ffffffffffffffc91d8800000000000000e95c58000000000000057cc5a7ffffffffffff320533c800000000000e07e6c72,
    unpack 0x8000000005f9e9d4e9a57fffffffb6ae67c7b0788000000347c6b3e6a5687fffffdb6db62ba12f3c80000186380a3c35cdb47ffff0c3b3f86fcfda3b80008757971f7d34489c7ffc7a4d82845145e1d5 0x7ffffffffffffffffeb0800000000000000013187fffffffffffffff3ac98000000000000005fd4b7fffffffffffffe116e77fffffffffffffef4d368000000000000c78211f7fffffffffff1fd4e67b,
    unpack 0x800000000b351d4ecf307fffffff3d4dfacda1698000000836e74aa80da27fffffdd610f0fddb0887ffffc5f55a5c409aa84800074fa4c930a1e61b47ff7a5c1a285e42c9bec807ac5350a49fee2c517 0x80000000000000000040800000000000000001087fffffffffffffffd2a280000000000000034ee57fffffffffffffcceb5680000000000002705d9f7fffffffffffef6160a07fffffffffff883595c7,
    unpack 0x7ffffffff9bbe82bef3580000001391980255aae7fffffeeac87e9c3d58d8000007b37eb688b6e2a800000f1e5ece7de460b7fffae8e80b3574c57158004f399d9b30a15664c7fd69ddce7d08ca946fc 0x800000000000000002037ffffffffffffffffabd7fffffffffffffff5e12800000000000000b87787fffffffffffffb359e17ffffffffffffdf2deb480000000000045dbb92c7ffffffffffd9f6e04e4,
    unpack 0x800000000337ccf36f817fffffffc5de38c6f81d800000020bf97d5b0f618000000a5554b9e502097ffffc8d06d1fc559bed80005a4a293bcbe25d927ff922ce76360415e7fb80713fc0ff76f6796b7a 0x7fffffffffffffffffdd7fffffffffffffffff6180000000000000001c687ffffffffffffffe888980000000000000090cd48000000000000012e8737ffffffffffffd8727c67fffffffffffe068b1d2,
    unpack 0x7ffffffff40b759271477ffffffe219995e252148000001eaed463eee04c7fffff3bc7ed39ec356c7ffffc2ccd90727383358000b0ddb2a6088c020f7ff49b5ec57bb536a2bc808d978eab44ccd405ad 0x7ffffffffffffffff413800000000000000045368000000000000001bcc27fffffffffffffc68efd800000000000023028197ffffffffffffd5c69327fffffffffff33b129df80000000000a2bee9df6,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000801e11f089ff8f877776 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffff2c0b91809f28000000052c4244a24977ffffffe7e8a17d25be880000005ad8715c9deda7fffffefd657484fd67580000020af612e8fe0647fffffd5f3e3a58ec75a80000019f000135a3ad2 0x800000000000000005c07fffffffffffffffdb5c80000000000000008b2d80000000000000029bd67fffffffffffff98fbfb80000000000006ec16f77fffffffffffa851a9f68000000000036210af01,
    unpack 0x80000000074a4557722e7fffffff8f1728419d6c8000000324d69312af9a800000066804b49607357ffffe01f388a67c613080002355cec90441404a7ffe8de52f3e29857a8c8006c55770ff53d3dde8 0x80000000000000000056800000000000000004f87fffffffffffffff919f800000000000000487937fffffffffffffe37d75800000000000007755fe7fffffffffffff1f3a8d7fffffffffff941d6f97,
    unpack 0x800000002171b9c779ee800000004bfd367e52077fffffef5dc847b5b4af80000067f9afa4149da3800002bdc59e553d08f17fffbab83e118c61d52f800287ef5173e1a0c37c7ff4a87417a614aa270c 0x800000000000000007747fffffffffffffffe2287fffffffffffffff00da800000000000001d08867ffffffffffffe75ef6d8000000000000beb3d5880000000000013fd34ed7ffffffffff90d7fafd3,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080388f3d3663bdd3e424 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x80000000032c1d94b3f87ffffffff7a2fbb263dd7ffffffe85eec9803fc38000002203e4c0c9de717ffffe350eba9eef2053800011b5f6dc9c1574b77fff86ef35142a1a44a58001a19e4a624e2d6c87 0x80000000000000000023800000000000000000b47fffffffffffffffe3c4800000000000000147e27ffffffffffffffbab457fffffffffffff88c6cd8000000000000bbe21637fffffffffff56400d24,
    unpack 0x7ffffffffe05a109589180000000001017bfaf0e80000002062cdbc940597fffffd905fc360a0f2080000098a75643ad7b6280002267442ef239b3b77ffd1728e19763b408eb801425de8276e8800d84 0x7ffffffffffffffffff88000000000000000008d7ffffffffffffffffcd47fffffffffffffffd00280000000000000057d227fffffffffffffc6676e7fffffffffffff168500800000000000470a71ba,
    unpack 0x8000000004b64e5408e77fffffffce04ee5460077ffffffd221aa77799018000006455dbbc9696df7ffffbc79e50748d0a2d7ffff90b5faf99305bae8002da95920b9c82a5397fe735bbe9c14431aea0 0x80000000000000000012800000000000000002747fffffffffffffffdb3680000000000000003ddf800000000000000e4fbf7fffffffffffff91fd487ffffffffffffcc9a43c7fffffffffffefe7316f,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000803891f95709286e8f5b 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffe9b65bd12847fffffffe785df56afea80000002a929a457381b7ffffff0f81c666929b27ffffe5e7b93684c6cb980002d6f7053192449827ffde1262f60677cd02f800afd315f9f2fd7360a 0x7ffffffffffffffffff3800000000000000002587fffffffffffffffe43380000000000000002c55800000000000000de8027fffffffffffff2d00e580000000000002bace1f80000000000047f7406b,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000803891f95709286e8f5b 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffcc472d9f0da7fffffffdc36b98c2d5c8000000186ca9a671bea8000001ae2d847430db67ffffd2b0b66e02cb1a280001f77346ebd7070d67fff302a0a1575087c328002bacb6ac1a11c043b 0x7fffffffffffffffffa580000000000000000225800000000000000010b77ffffffffffffffa9a0e800000000000006b4fa27ffffffffffffc0b3b5f8000000000000671f7ac800000000000fb93fa37,
    unpack 0x7ffffffffb1b4f0d43b4800000002ec0f3532c4880000001234a466f8be17fffffc16efa815bad5980000370782de9cec2807ffff7b7f693f8360f5d7ffe5d1888a01f4a5061801138b1b316fa76ed29 0x7fffffffffffffffffb47fffffffffffffffff3c800000000000000034b97ffffffffffffffd9afd8000000000000008f0398000000000000053eec97ffffffffffff91b1a8b8000000000008470e7c4,
    unpack 0x8000000003c674505cef7ffffffed39454c9f9c0800000083bb026aae672800000661cdaa6de6b457ffff658d82764c07f018000471c788acfc1ff5380007d1ea8216827ce227feebbe1b5a3aed38f95 0x7ffffffffffffffffd5a8000000000000000193480000000000000002c567fffffffffffffef77fc80000000000000c299fe7ffffffffffffee03b167fffffffffffadba5472800000000003cea0d562,
    unpack 0x7fffffffff4b2d9dbe77800000001064fef12d297ffffffefe093d9d83148000000e1c40a34761727fffff419d9903c65b6a800009eefc9a968b65717fff7b9810ac064022fe8006e451e10ab428d670 0x800000000000000000147fffffffffffffffffdf7fffffffffffffffff387fffffffffffffffa9e58000000000000009627a7fffffffffffff7f9d8f8000000000000409c37f7ffffffffffff7b97f9e,
    unpack 0x8000000000217af1b3817ffffffff59ec9aa525680000000aa588adffcb87ffffff7bfc2a97197278000005adbc3fadcf39d7ffffc6ccece948c199780001fcdc1c2cb4fd2277fff2c122127b097984e 0x800000000000000000127ffffffffffffffffe3780000000000000000f9180000000000000003ec47ffffffffffffff19ae280000000000000dcfb067ffffffffffff7e733198000000000002bdbf257,
    unpack 0x80000000011ee6061afe7fffffffda7fa5245d3a8000000214b641db5f8e7ffffff265dfba6cf3ef7fffff6aaa021d635027800019552f4dce17923a7ffe143c6a7a7d5a0b9d801cc17a7afc08f091c3 0x7ffffffffffffffffffe7fffffffffffffffff8880000000000000000a897fffffffffffffffab687ffffffffffffffd0218800000000000008139c67ffffffffffff89f04af8000000000002aecca27,
    unpack 0x8000000000779cb73f048000000030745ce83d837ffffffc36bafc459b6d8000002403ec0d58f4e97fffffc1dc02475fb7b97ffff0b2d4d989f5e23980011749767216ef7efa7ff67111a881726102f4 0x800000000000000000097fffffffffffffffffb67ffffffffffffffffff680000000000000006ad57ffffffffffffff913c17fffffffffffffec205f80000000000009252c1b7fffffffffff773bff31,
    unpack 0x8000000000ddb1b56ca77ffffffff08196b033f0800000009878538d17dd80000001290c107876207fffff3a1fd7c4c51b4880001506306f989f0b4b7ffe63a7f7e27170fab8801a9d0b5cc3574f0b59 0x7ffffffffffffffffff9800000000000000000887ffffffffffffffffbcf7ffffffffffffffff9ba8000000000000001f7317fffffffffffffebbb7e800000000000009440d87ffffffffffff0ed7cbb,
    unpack 0x7ffffffffb375ab159c37fffffffce1e38287baf80000005cb3a929d9c877fffffc9805ff4f4af2f7fffffe83bfea226397b800022c0089471a5c0187ffd72ad3061ee404f7f8020fee2d7db46c45f36 0x7fffffffffffffffffc7800000000000000004ce7fffffffffffffffd04a7fffffffffffffff7c958000000000000025d3087ffffffffffffe9e6d2b7ffffffffffff6c73f7880000000000151acbd45,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080055da9af11d1d8d71f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7fffffffff8a18ac613a7ffffffffc26adc5aaae8000000020874e3a2cbe80000002f0e4c9078aa17fffffbc59d3b46cbc2b800002bf699e7063352d7fffee64b81ad35b315780003ad2a77b9155757f 0x7fffffffffffffffffdb7fffffffffffffffff5280000000000000001b527ffffffffffffffe9ccb800000000000000975fe800000000000000c53677ffffffffffffb3a93a88000000000003a2e6d3c,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080084ec016705494d0da 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7fffffffffddec81fceb7ffffffffb29b6bd9144800000005c8835932479800000001b194229cf587fffffa363a53b991040800006d1ee78c783613c7fffbd91053371cb4567800128e055bad9f92804 0x7fffffffffffffffffff8000000000000000005e7ffffffffffffffffa6a800000000000000019d88000000000000001fe957fffffffffffffd6102c80000000000000f3d1218000000000000768295c,
    unpack 0x7fffffffff04a88ad9d68000000009a39adda04e7fffffffae39fdf29588800000026df80b91adf37ffffff07c17d1133c6e8000004d5feab1d2327e7ffffef2792cd308bced800001f2f5372c0bba05 0x7fffffffffffffffffe57fffffffffffffffffb1800000000000000011bc7fffffffffffffff0958800000000000000743537ffffffffffffff5c3b57ffffffffffffdb0133f8000000000002a52a995,
    unpack 0x80000000004e291944f77ffffffff44d32d52140800000009d1d0b3a345d7ffffffc97962cb008027fffffcca2da89939c0e80000746653faef386aa7fff9d5c8f4bbcc2f7d78002144e7cf13d87be49 0x8000000000000000000b7fffffffffffffffff94800000000000000000b9800000000000000022617ffffffffffffffdcdf9800000000000001c91a87ffffffffffffe67a8da8000000000000ca5a633,
    unpack 0x800000000343e53b97967ffffffffef8aa1005167ffffffe013d1b753f64800000175314f28e47637fffffd98684f03fb3707ffff746415b1177764980008678f4b92c0f23f57ffcf6c68926a0ca0521 0x800000000000000000207ffffffffffffffffc6e800000000000000026cc7fffffffffffffff91fa7ffffffffffffff04d4f8000000000000126cef57ffffffffffff9d6ef0c7fffffffffffa4d4a377,
    unpack 0x7fffffffff663f50d7f0800000000398130f5095800000005c6545fe3c987ffffff9f9e53a36411a800000072d398e76ac558000031e2b2e612c61667fffd516de8c446ab7338000dce5d25229fa7fc9 0x80000000000000000002800000000000000001547fffffffffffffffea9e80000000000000009459800000000000000214fb7fffffffffffff9a04ee8000000000000464e2527ffffffffffff6d4e2bd,
    unpack 0x7fffffffff5e5625a9968000000007a58927af667fffffffaf7042b4268080000003118cb640e81c7fffffe4865a41c17a82800000dc1f35608139527ffffa44cf17bd4dce15800019751af8739a7864 0x7ffffffffffffffffffe7fffffffffffffffffb1800000000000000007507fffffffffffffff9d0d80000000000000035d6b7ffffffffffffff42c137fffffffffffff2eb93980000000000015862573,
    unpack 0x8000000000a9154a416d7ffffffff6b772315d418000000027566a9b62368000000423df9e98e6977fffff90277fc33bcc5e8000061ca4443e0677357fffc7f90abf880af45a800126c6f936e8732f37 0x7ffffffffffffffffffa800000000000000000347fffffffffffffffffe67fffffffffffffffebb580000000000000008a86800000000000000849f17fffffffffffff8ab7b57ffffffffffff7593d86,
    unpack 0x7fffffffff4f75aa6c2180000000128e5852421c7fffffff4a32c7ed660180000000b9aa193d697b8000004f8b1e59cee6307ffffae8e26ae7720c4e80002c5dd2c5dfdc820f7fff3a597e82bb2d1b9b 0x8000000000000000001d7ffffffffffffffffeaf8000000000000000030780000000000000007eda7ffffffffffffff91b63800000000000000c78d18000000000000278834c7fffffffffffeccbf3c5,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080055da9af11d1d8d71f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffc0fd5a40055800000001821d9d9aa177fffffff9389157864fe80000001892a58b48c827ffffffbcc54edb2f59e800000082cb21891165a7ffffff5ddb0f9343014800000060929826e6799 0x8000000000000000000e7ffffffffffffffff6cc800000000000000092927ffffffffffffffae2cf8000000000000010e3e180000000000001116c6b7fffffffffffe92c94b4800000000000fd78d9c9,
    unpack 0x8000000000a0563e49907ffffffff12b7d7b7e9180000000b91293610e2a7ffffffbdab85e52e0897ffffff772acad992574800001a77d266ee78d617fffeccbc9e3ccf6f132800064057adb0fcd2990 0x800000000000000000807ffffffffffffffffc9d7ffffffffffffffff9518000000000000001bd1d7fffffffffffffeb67b0800000000000007fbee47ffffffffffffe9504c37ffffffffffffa1befdf,
    unpack 0x8000000008657332e38d7fffffffba0f958c2a5d7fffffff7d5438db1b46800000172badadb8d0b37fffff8e2f1f5deda04a7ffffdae07be52731f6280002602ec7740b464717fff503899b5f316b7f8 0x800000000000000002b17fffffffffffffffd95680000000000000010981800000000000000069267fffffffffffff9402d280000000000005f264e57fffffffffffd6904f457fffffffffffd19fdec3,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080084ec016705494d0da 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x80000000006598f29845800000000d8128496e327ffffffee2fdb356393f8000000ded78e0a793707fffff7c498f1d99111b800003c3e812c324cfe87fffec7a2276037e9e1580003510703dee378a92 0x8000000000000000002e800000000000000000b97fffffffffffffffe6a180000000000000008f1c8000000000000009672f7fffffffffffff03d5fe8000000000000c41f87c7fffffffffffa328d56e,
    unpack 0x7ffffffffe9b7eb83b5f80000000052468748ddf800000009761514ae8237ffffff3e111c0564cca80000067b48a31b6e6ce80000095ef7715dc5d1a7fffc648baa40e938b128001d833c5f53eaa305e 0x7ffffffffffffffffff18000000000000000001e800000000000000006af7fffffffffffffff85b180000000000000048fbd7fffffffffffffedd07a7ffffffffffffe52d7c980000000000034da56ff,
    unpack 0x800000000077ba1008c97fffffffd1e1b9e256b780000000a62d93778bd1800000189c18a4926db67ffffe9333dd9dc1f526800005ffc517db917a6d800030e1fb58a21a0e5a7ffdb3abda3282cba0ad 0x7fffffffffffffffff9c800000000000000004f47ffffffffffffffff5b57ffffffffffffffd8a898000000000000028103a7fffffffffffff5646d87ffffffffffff3bf92dd800000000000b4a27b3d,
    unpack 0x7fffffffff663f50d7f0800000000398130f5095800000005c6545fe3c987ffffff9f9e53a36411a800000072d398e76ac558000031e2b2e612c61667fffd516de8c446ab7338000dce5d25229fa7fc9 0x80000000000000000002800000000000000001547fffffffffffffffea9e80000000000000009459800000000000000214fb7fffffffffffff9a04ee8000000000000464e2527ffffffffffff6d4e2bd,
    unpack 0x7ffffffffffba57e615c8000000009e93e3f7a3c7ffffffee964520808b880000012ec744017be137fffff278dfc555f82b28000068dd5542376ad217fffde9646b59a1deca680005901ef2aa9874237 0x800000000000000000568000000000000000050d7fffffffffffffffb2c58000000000000000e93f80000000000000184a4b7ffffffffffffe66fcc68000000000000c80077c7fffffffffffcc66cbf1,
    unpack 0x7ffffffffe9f4bf0abb18000000008fb5bc67a378000000073f23e015f5f7ffffff374a2a2ab00de80000052a232258b6472800004ee17c25cc033877fff858ba088cc7982c280034858e0d4d48ef785 0x7fffffffffffffffffc58000000000000000000a80000000000000001b087ffffffffffffffe9bc7800000000000000751d980000000000000154de67ffffffffffffcd1ec1f80000000000032ea1598,
    unpack 0x7ffffffffc8b7056c9a17fffffffe07e944ec3ba800000014dd21f70a084800000113fc915a10c3d7ffffeb52a0d337d1ce8800001bfa45103998e55800083bd5f3bf340f84a7ffb97e70ec444e13eab 0x7ffffffffffffffffe14800000000000000012867fffffffffffffffeed57ffffffffffffff8a9778000000000000065dd097ffffffffffffdf410f17ffffffffffff0da51c88000000000016018832b,
    unpack 0x7fffffffff6b04671d107ffffffffab569705ec380000000794186c768ec7ffffffa605d9888567480000035a8fbb9f6f3cf7ffffe4a1273a095548480000b73b9053f1410147fffcd1742d405bfe554 0x800000000000000000607ffffffffffffffffa6d80000000000000002dbd7fffffffffffffffec097fffffffffffffeaa174800000000000016b13137ffffffffffff1a41df9800000000000603278f7,
    unpack 0x7fffffffff1d653f43037ffffffff0aeb5177ce7800000017cfa38e184e27fffffef4688b07e9c9e80000052f5b2359c2e44800002fd2d291b0c75657fffadd38502a175eb72800315e4b19dcec76a6d 0x7ffffffffffffffffffb7ffffffffffffffffedb8000000000000000187d7ffffffffffffffef69080000000000000038ada8000000000000067281b7ffffffffffff664aeb08000000000006cd5b433,
    unpack 0x80000000037b80145f9d7ffffffffc818c8846c97ffffffe08895fd7ef8a8000001ef05007556a5e7fffff1d46c095659b8b800000df006bbb69acb9800032d2c4d117cf3ec57ffe3c3bb6fa446fbea4 0x7fffffffffffffffffd87ffffffffffffffffecb800000000000000025267ffffffffffffffee72e7ffffffffffffff9dda180000000000000aa278d7fffffffffffffb99db67fffffffffff7b7029b9,
    unpack 0x800000000052a27d80c37ffffffff6b01589f3b5800000008ffe7918f10c7ffffffb71c6113706617ffffff6a26a6e6320b7800003c1b9330e33d9e67fffbc88e30d9398c892800294454e83e965a802 0x7ffffffffffffffffff6800000000000000001277ffffffffffffffff30680000000000000002f978000000000000002d74f7fffffffffffffcdc92380000000000001510f257ffffffffffffa671862,
    unpack 0x7ffffffff6d509bd8ab080000000385d12b13d11800000021eab753cd3ff7fffffcfc1b9a368f9248000015b741301b4dfc7800000e80c526de2f0a57fff8d9d59e62c8038e780041dca1bf26a92a158 0x8000000000000000011c8000000000000000046f7fffffffffffffff271a8000000000000008aecc7fffffffffffffff1ffb7ffffffffffffc6747108000000000002082b28080000000000074a3641e,
    unpack 0x7fffffffffd2ed3b8ee7800000000081055c94fb7fffffffff1f027a353a80000000018b88afce207ffffffffdbf903d33af80000000024dc686ca3a7ffffffffe7bc839745180000000007d614bc44e 0x7ffffffffffffffff8b780000000000000003f737ffffffffffffffe09dd800000000000000d43097fffffffffffffb1c1e480000000000001918ede7ffffffffffff9012db18000000000001b084722,
    unpack 0x7ffffffff5fe100df66e80000000336f27181ef67fffffff3c9cc36efcd980000002705b32650e307ffffffa057a87dd17308000000a820f3b6ec3f37ffffff425a9ee22f8a78000000675a8d6e294d0 0x800000000000000005ee7fffffffffffffffde8c80000000000000002d6b800000000000000b2d147fffffffffffff2026b68000000000000b05d7b17fffffffffff960fff5e8000000000032ff0bc24,
    unpack 0x8000000010bfd783923a7fffffffa8d224758992800000014d722d920c1b7ffffffbd6ca8272a32d8000000a2b2be027cfae7fffffee33cb53308d7080000013fc3e9f77543f7ffffff52763325f8f6b 0x7ffffffffffffffff8c880000000000000002b357fffffffffffffff60807ffffffffffffff653718000000000000116efe77ffffffffffff01e772b800000000000a5428fd07ffffffffffacc2cef62,
    unpack 0x7fffffffe1c48bdf237580000000d1a1fbd7b9317ffffffbd7b4be958460800000109e808f3f129d7fffffce81a8a27ef40580000067d7a1fe4918a87fffff764954f157e767800000572652bd020241 0x80000000000000000d4e7fffffffffffffffc12680000000000000006a4880000000000000038c197fffffffffffffaf300f80000000000007b0b6a57fffffffffff76fd6c2f800000000006a3a9d9ff,
    unpack 0x7ffffffff789327a10e38000000042b7efaacf6f7ffffffe8ff1c9a36a8f8000000603eb239857ad7fffffed8b30a5464ab4800000278961610943e87fffffcacbfd7c3170ad8000002203e2aa7c5870 0x8000000000000000040d7ffffffffffffffff5b47fffffffffffffffd0097fffffffffffffff886d800000000000002d7ca67ffffffffffffeb91fdc7ffffffffffff3a2b4658000000000016c506a16,
    unpack 0x7fffffffe509abb7feeb80000000abd676ad65097ffffffcdd8f066a02808000000bae1b578a29397fffffdf63772e1e358f800000405fd7b8e36e0f7fffffaf6f1dd0066620800000303c1339533bdc 0x80000000000000000add7fffffffffffffffd971800000000000000025058000000000000002e4fc7fffffffffffff9c8af8800000000000099781c97fffffffffff68a4a4fd80000000000688628564,
    unpack 0x800000001564e8d08b027fffffff669e47380654800000030d8faef196087ffffff3fc838908df4080000022efcea9fec5e07fffffb8bd6d0a8404508000005b9e22138472247fffffc7e3fe11f936d8 0x7ffffffffffffffff66a8000000000000000285e7fffffffffffffff3bc0800000000000000cc3817fffffffffffff681724800000000000018e8ed38000000000003954bfe07ffffffffffbcf1b36f8,
    unpack 0x7fffffffe31e0e48d9c880000000c506289087917ffffffc245860ebb32e8000000f4c8cb0f68ddf7fffffd2b2f4a6e371128000005ea3a1746eee137fffff82e46cbc1dde898000004efbd5300a5984 0x80000000000000000bd37fffffffffffffffc3158000000000000000a4708000000000000001c2d17fffffffffffffab2e3980000000000008448bc67fffffffffff7474ec3180000000000680d1c002,
    unpack 0x7fffffffebabbfef2f4480000000771a5d0226707ffffffdfd2e6f0bc1348000000713ba93104d947fffffed2ab31c8d659380000023a2df3939e2237fffffd50b57c4e995cd80000018dd6c1df97ad0 0x800000000000000006fa7fffffffffffffffe5fa800000000000000020ba80000000000000063f767fffffffffffff50bb8c8000000000000bf2b93a7fffffffffff6ad7c988800000000005818c75d8,
    unpack 0x7fffffffdeecaf309bd180000000eb480a57e93d7ffffffb3e77e9e54a58800000133d117d093cb77fffffc63824d3542eff8000007a004f85a0f3767fffff5d6d534fae40988000006741c75c0f4218 0x80000000000000000f507fffffffffffffffbf1f80000000000000001839800000000000000560a67fffffffffffffc0d12480000000000006834acc7fffffffffff7a990fee800000000006f76d9d41,
    unpack 0x800000000677e7fe1aad7fffffffa8e9a5d0f42880000002482f1860bf5d7ffffff5c09804490b11800000206dfa2c7f18017fffffb9b6145a6929758000005e9966c6555d9b7fffffc3f310718459ac 0x7ffffffffffffffffaaf80000000000000000f087fffffffffffffff98428000000000000019e4f87ffffffffffffe0c783180000000000014721cf77fffffffffff820578638000000000010e1bdc65,
    unpack 0x8000000015ccbbff845b7fffffffa2ffca96e6fb7ffffffc4ecdeebb684c8000005db5c0039eccf77ffffba607c18695f1688000224387e040d717707fff5647a446723d924c80018e33893854bc87dc 0x7ffffffffffffffffe5980000000000000001f3d7ffffffffffffffe86e5800000000000000d31e47fffffffffffffbb64327ffffffffffffe3805628000000000004a2091777ffffffffffb7191869c,
    unpack 0x7fffffffd7add9b20bd480000001962cb6ae5f947ffffffdd2b0d1fd9bc47fffff79499bbf3cf0dc800007bc5a9dd81825a77fffc2eba853769a8ff38001232d009e4679cbef7ffd644b2f3f8b9de9d6 0x800000000000000000d080000000000000004db87ffffffffffffffb688a800000000000001e446e800000000000004a8bf37ffffffffffff18a8ba98000000000007744a90d800000000001b7af7beb,
    unpack 0x800000000c21baff1a077fffffff30669c58b214800000066007731662d28000000378f4881467ed7ffffc8a1717cb04fe19800040d15123012cab927ffd4f6f1d3d841aa3d1800cab14e84fefc30af9 0x80000000000000000062800000000000000002577fffffffffffffffb0ec8000000000000004b5a67fffffffffffffca80e8800000000000021f4d457fffffffffffef19114a7fffffffffffad02ad2b,
    unpack 0x80000000004da2ddf66e7fffffffe852bef6a30d800000015b12806296497ffffff6dc973c9fda8780000000427cc93167d6800002c2fcfc6e735a447fffdcb98fbb24316c888000bc3d907febf28703 0x800000000000000000177ffffffffffffffffbe58000000000000000316f7fffffffffffffff64857ffffffffffffff150b6800000000000010fccd07ffffffffffff5b49f298000000000003eb40875,
    unpack 0x80000000034f81c21659800000003b4a2806741d7ffffffac2991acf8d2e8000003defb936af2d237ffffdf6396b076ba45c80000c73bc42a52a406b7fffcde6f764453a94ba8000632ee473905d8910 0x7fffffffffffffffff8d80000000000000000f457fffffffffffffff320c800000000000000555598000000000000013b1f97ffffffffffffbec20468000000000003bef726c7ffffffffffdf8456070,
    unpack 0x80000000169c16a20a017fffffff02b1c5c05c9b80000003f5daafe96986800000405a18223ae19e7ffff9e908c7c6d8b3d7800043d9834a3c4c8b857ffe55eb14b2f63b360e8004b1979e27fe224e7b 0x7fffffffffffffffffb0800000000000000002d57fffffffffffffffeb368000000000000002ec7b7fffffffffffffb211598000000000000452dc627fffffffffffeab0ffe67ffffffffffe44febccd,
    unpack 0x7fffffffed24efbb6bb78000000176439c0bd1d97ffffff2682e2b815609800000208868672e6bc3800003f94a42e7b7671f7fffbe5e5bc3b6b9f0638001e039ff5ddb0674ea7ffa398151f88947e8f1 0x7fffffffffffffffff1f800000000000000008a87fffffffffffffffbf537ffffffffffffffef7d48000000000000058f72e7ffffffffffff8b9884b80000000000051007cca7fffffffffff33a70e0a,
    unpack 0x800000000c3d3216d3ae7fffffff31ac3b6413cd8000000640c00b11e15c80000004abcffe7228647ffffc8578c18d276f03800040b99b16da4f746b7ffd511a1ce9953b3e40800ca243e2bbf9cbbd8e 0x8000000000000000007c800000000000000002907fffffffffffffffa177800000000000000559887fffffffffffffc91e2780000000000001f5424d7ffffffffffff17543d07fffffffffff9c1a0fa5,
    unpack 0x80000000149b482af0f37fffffff6e06e67ead987ffffffe503fd053b12a80000064c51c0fbbb1417ffffa4ad03c058f100f800031cfebb7a786c9707ffef8e3974abc83efed80028b2cc9ef2a1bb76f 0x7fffffffffffffffff77800000000000000006487fffffffffffffffb794800000000000000485b37fffffffffffffbf60ef80000000000001c790458000000000001293daa27ffffffffffd245fd33a,
    unpack 0x800000000bf13f5a92c27fffffff2dacc04dba7a80000006a11317e3118380000000f77722e8d8847ffffc93edf3eddbeccc800041001121659fb3a17ffd4c0aa722ffbfa4aa800cbd21186ac10391f5 0x8000000000000000003c800000000000000001227fffffffffffffffd35e800000000000000387ce7fffffffffffffcb1fc2800000000000028308447fffffffffffea3e28467fffffffffffcd8a12ba,
    unpack 0x800000000ba3628cf431800000000129a89afce37ffffff9d11247dafc4b80000060d16eabbc7f3c7ffffc831ff83a27b96b80001589cbafc2c1a5617fffaae8ac51e073c7188000a5fcc365d133c8cb 0x800000000000000000957ffffffffffffffff1e780000000000000008aeb7ffffffffffffffda8c77ffffffffffffffcb2337fffffffffffff391ca4800000000000272637537ffffffffffd51ce65a3,
    unpack 0x800000000b39be8ef1c07ffffffeed1117b9325f8000000b1a529c7501857fffffd265cfa23544917ffffe1253d69edcd48580002965580a8e8605637ffeb5f9139cfab4d0d380042d5c6ade1af5a6b7 0x800000000000000000f47fffffffffffffffef988000000000000000b0577ffffffffffffffdab117fffffffffffffb366fc8000000000000766554a7fffffffffffa852bf528000000000018c371fba,
    unpack 0x8000000016dfa9e9c73480000000bf7b64ca0c827fffffe9e3c03c3d6fea800000e383ce2dd8ce227ffffc05deb1cb79725f7ffff2e33427a0fd500680010ded08211634ba3b7ffbb5ada8aeabf6bb73 0x7fffffffffffffffff9d7fffffffffffffffe4758000000000000000df6380000000000000066ae87fffffffffffff5c93fd80000000000000e6105280000000000076ff03447ffffffffff84345f06b,
    unpack 0x80000000150f40bb620b7fffffff17715fdc7bdd80000003975f21f641168000003846b2eadf3dc37ffffaa5c8240d6882be800040ae18061dbe15d47ffe1d0b316f69789b738006c204a5e5f50389b1 0x7fffffffffffffffffb5800000000000000003637fffffffffffffffd7818000000000000004298c7fffffffffffffad3abf80000000000003c6428f7ffffffffffff31a67877ffffffffffe36dd1621,
    unpack 0x7ffffffff2164e045b4d80000000b509b1068f967ffffffbc63733f72aa27ffffff20e09a3e4c2ed8000026c4e9e97288dcb7fffe319111cf523a6b58000bff9a2688e4f3c757ffdadf6f72a2be0685f 0x80000000000000000048800000000000000000fe7fffffffffffffffd6247fffffffffffffffcfb8800000000000003522e07ffffffffffffc3b96f88000000000001bf853d9800000000000a488ef10,
    unpack 0x80000000107e856012f47fffffff55b7743d50d680000001f325137c45ba80000037a267744e10747ffffb410105056560878000392f1dceca53ac057ffe4c9e752ae635c2b780063a17e8a4f3390cae 0x7fffffffffffffffffe4800000000000000003277fffffffffffffffc88f8000000000000004078b7fffffffffffffc4861f8000000000000227ced07fffffffffffffa8df927ffffffffffe5c8a1745,
    unpack 0x800000001bae63993d2a7ffffffe96245784e14e8000000793459fe2f730800000358824b803ce4c7ffff971f35cf61d684780004fe2d251d7940f3f7ffdbd9cf775fdeb26008007cfb72da8b1ff3d67 0x7fffffffffffffffff477ffffffffffffffffee180000000000000004f4f7fffffffffffffffc9807fffffffffffffa7773480000000000006bbda6f7fffffffffffcb10f85c7ffffffffffeca3a72ed,
    unpack 0x7fffffffffd6697d79df80000000053a5fd29e0a7fffffffa756b56353dd80000003a7f2bba02e6a7fffffe580aa63e241d980000085d7bb0061c5ff7ffffe4675373c5b36cb800002e1e97bcf8da40d 0x8000000000000000002e7ffffffffffffffffcd280000000000000001a7d7fffffffffffffffdd567ffffffffffffff7f9bc800000000000006e41d87ffffffffffffd346b3980000000000008d28709,
    unpack 0x7fffffffff1ac1059aed7ffffffffcdce9c14c3c800000002cfe6acf74cd80000004900dfc097e7b7fffff8dbb433e224b7b800004ec882394eafe6b7fffdf3f84850b2511be80006f5bfe3ffe869b2c 0x7fffffffffffffffffd5800000000000000001ca7ffffffffffffffffe287ffffffffffffffef0ca8000000000000011d8b27fffffffffffff881b8a7ffffffffffffe0d9334800000000000445655ca,
    unpack 0x8000000000105282cbc18000000004c11a16575a7fffffff5361c433fcca8000000a8b459d4886aa7fffff9a79c2425cfb99800002849c0dffc34c4c7ffff5f77a59499274b38000138b36a75cb3b003 0x7fffffffffffffffffd38000000000000000014a800000000000000008f57ffffffffffffffecf42800000000000000baa607fffffffffffffdd8f747ffffffffffffecedb4980000000000006c69b06,
    unpack 0x7fffffffff5b00e0ed5a8000000003c954b55f47800000000ac6836c235b7fffffff8204d174d5527ffffff5fdb5a1e2b7c0800000bbcc956b00b3807ffffaa1001b30efc877800011cb3f93e313b702 0x7fffffffffffffffffef800000000000000002327fffffffffffffffe98f80000000000000001f6f8000000000000008d91b7fffffffffffff7d278f80000000000002f582758000000000000b0e8f52,
    unpack 0x7fffffffff29e644d2068000000006d5bf7025617fffffffd2a22765fc0780000000fe799daf57da7ffffffb8e7b0a64c0a68000000ef1aab90ee4137fffffde09acfd28b1258000002788d65b88b70d 0x8000000000000000000a7ffffffffffffffffea98000000000000000109f7fffffffffffffff91037fffffffffffffffacb18000000000000036f54d7ffffffffffffc4f84278000000000002c1d4e94,
    unpack 0x8000000000a5c41c9acc7ffffffffced9775c7a97fffffff7f575fb50f6b8000000b462b128c9d1d7fffff8252ff5dc41fa2800003742c95d32b18687ffff0f08804cefa33fd80001fd2f0b99c7821e6 0x7fffffffffffffffffdc8000000000000000006f800000000000000010e77ffffffffffffffec36980000000000000088ff88000000000000012e3d57ffffffffffffd3019c080000000000002928ea0,
    unpack 0x7ffffffffe1b23b39c7b80000000192fee4204987fffffffdc8f37bd11e87ffffff5ba6a5b87b9ca8000009867915ec0c71a7ffffb64f31539c9b308800014ff84754ba8f1a97fffd233260cedaa6c0d 0x8000000000000000007b7ffffffffffffffffcd77fffffffffffffffe8538000000000000002c5d87fffffffffffffea01d77fffffffffffffd99dde80000000000007d80d247fffffffffffeb6eea41,
    unpack 0x80000000003ad0e694e47ffffffffc22781a30c47fffffffd80ce1ed989880000005b1829a2926cd7fffffb9d18b96467e05800001f6080fdd4ff85b7ffff7a4bedea8e1f640800010f9822446926ee2 0x7fffffffffffffffffa58000000000000000042a7ffffffffffffffff5eb7ffffffffffffffe9594800000000000001555157fffffffffffff86a46b7fffffffffffff8bd7eb8000000000000ee921ec,
    unpack 0x8000000000017e31c2878000000007482a8897a37fffffff40dfc91e76d78000000aa9e2ef761fdf7fffff9bec86069eb54b8000027dfc1a39029dc37ffff5c8dcbc2a2618f880001518794964dd4e0c 0x7fffffffffffffffffee8000000000000000014b7ffffffffffffffffc4c7fffffffffffffff74e18000000000000008f9b07fffffffffffffbb9f938000000000000150058d7ffffffffffff7106b6a,
    unpack 0x7ffffffffef71aed305680000000049ab8f64a6a800000004e70d70625d37ffffff9118240a1f629800000486c04155f00a67ffffe28fd9de992444c8000076231dca2ba81537ffff17e207a38b00b7e 0x800000000000000000027ffffffffffffffffea780000000000000000cab7ffffffffffffffff5d97ffffffffffffffce28b8000000000000025561a7ffffffffffffdd5315c8000000000002a2f85c1,
    unpack 0x8000000049d77148d41d7ffffffb66d9ac1c5e7880000012d1a030e77930800000be4b8683fff0777ffff238402ab2c3e9af80006c9fe18ed8bf28c37ffe0ca168d2d450642f80045fb404b3445de4ed 0x7fffffffffffffffdbb57fffffffffffffff978880000000000000160ef47fffffffffffff063bd88000000000000331578e800000000000356849ea7ffffffffffcdafafd4c80000000000c39bac0cb,
    unpack 0x80000000361a30ad6d67800000004790e4af00a07fffffe4a31be2289ef3800000c10a6aca45e66580000438d72a42838a037fff85204c46dbb912858004a94fa39ee16285947fead3cae8ac7e31fdc5 0x800000000000000007517fffffffffffffffdd467ffffffffffffffffa0e8000000000000013a4aa7ffffffffffffe2e478180000000000015bfec767fffffffffffca84f7a97ffffffffff74d62d710,
    unpack 0x8000000006fff753a5fb7fffffff96d9772bb17c7ffffffffde6487d776880000022857efc6095f47fffff2a25b6b377a2067ffffcedd2dc2bf2a926800041b762b65b9b8bd77ffebaf37cf63ab7ae7a 0x7ffffffffffffffffedd7ffffffffffffffff9e88000000000000001365d7ffffffffffffff0fa4e800000000000002d1ec4800000000000050c58b97fffffffffffae2fac438000000000017f61055a,
    unpack 0x8000000000d2b457152d80000002587f341f7f267fffffe87fe925fd69947fffffefdeb4a54af06780000a3787bb2cba07147fff87ac681b90b777318002d86ef338160952fc7ff825aa3f80bfed7428 0x800000000000000005227ffffffffffffffff0967ffffffffffffffe7835800000000000002d51b37ffffffffffffdd2e932800000000000067878db800000000000be1333017ffffffffff5ee8d5992,
    unpack 0x7fffffffdeaf786f15797ffffffd7f9d6649d686800000280fabe6d631b27fffff57cf2f443561307ffff98a685c6f8d29f6800075cf09b07090d3657ffcc8e5875e50fce6ed8009aa38440d888e882d 0x7ffffffffffffffff94a80000000000000002fe07fffffffffffffff713f7fffffffffffffddb57b80000000000002d07ad77fffffffffffee8bc3257fffffffffff41aa7a0c80000000001058f1345f,
    unpack 0x80000000372053bf76e5800000005197db156b167fffffe42f293d511576800000c0fca5aba6e5048000044d8f48168ca9767fff84f0085fa9f9c1098004a65ea294cd463fca7feae57dddfd38529655 0x8000000000000000083a7fffffffffffffffd5137fffffffffffffffee1d8000000000000017d7267ffffffffffffe0271fe800000000000161a1efd7fffffffffffd60b319b7ffffffffff6b9e5cb47,
    unpack 0x7fffffffe7809219195080000001ee09c9253e4c7ffffff70b37e4d51e5b7fffff86f8a92e461491800009c41bc8a323a93a7fffa89b334b4c4363b28001c036173f4bb3e99d7ffbbf5d8095fc5d3d37 0x80000000000000000442800000000000000005fa7ffffffffffffffd1e24800000000000002ece1f7ffffffffffffebc97aa7ffffffffffffb2a0b44800000000000b2e5db237ffffffffffbfeff770a,
    unpack 0x80000000343e07c32820800000003060618946877fffffe59b1e047a65d7800000c154251e59eecb8000040b4ce9f729f5f37fff859355349e7809108004af2d5c62e8be509e7feaafb7b142fc87012c 0x8000000000000000056a7fffffffffffffffe93780000000000000004991800000000000000a46de7ffffffffffffe8057b9800000000000158789507fffffffffffafb18d1b7ffffffffff8800c0d8e,
    unpack 0x7fffffffe36510f0b9f680000000afad2a8416d180000005bdc75d4b8ade7fffff6969e058f20d9d800005f98a8ce164ee757fffdac501e78320c2168000907f405ea5bb99477ffeea35f9491da12180 0x80000000000000000693800000000000000006b27ffffffffffffffbc88d80000000000000335a867fffffffffffff52a8607ffffffffffff772a7e580000000000058bca1af800000000001c8bb0b61,
    unpack 0x8000000026f9d0c8483d800000015f3d81b1b7fe7fffffe204c387504a29800000ab759bf98aaccf800002acf5f99efed4407fffb5d8051f41e7ca73800236fa338c489a2dbc7ff90066dc6c38053967 0x800000000000000005d57fffffffffffffffbb698000000000000001fd7f8000000000000011a47e7ffffffffffffda05783800000000000142146f5800000000000550f7fd47ffffffffff3589e55a6,
    unpack 0x7fffffff7ac506a63bee80000000b265e1ac38d48000002b2e81a5fc18f97ffffe17dcffb4bf142c800007c1ab01452fe75e800019fcee0cd3e186f67ffe2c087865558e9a9680073252bcf4238bcbae 0x800000000000000004f18000000000000000ee267ffffffffffffff0301b800000000000004c07d780000000000003e8de7a7fffffffffffb9f0bfe7800000000000de5edc958000000000149abc28a5,
    unpack 0x800000000855bf2f9a96800000018a971b5c6f7e7fffffeb44eb91dd903880000018fbfa96b17c6d80000848ffceb47865027fff8c24da1fbee11d5980033dd627c854485bbe7ff4b1cf5013a4fb8f0c 0x800000000000000002dc800000000000000013027ffffffffffffffe5cc68000000000000018c2ff7ffffffffffffeca5bd480000000000006ecb4f680000000000048693b057ffffffffff9a3b4bbed,
    unpack 0x8000000004c142f6e0bd7ffffffeb853dc1ab6d78000000d38c1afa7af547fffffed6020f24684837ffffc157f8e1b8865998000334262dc3989c7a87ffeb68a45ca918359da8003e387f0d5487c1b8f 0x7ffffffffffffffffe0a7fffffffffffffffe7298000000000000001ce167fffffffffffffecab25800000000000007ac9b78000000000000268ba197fffffffffff97795a2f800000000003f6de3f68,
    unpack 0x800000000b12ff9cece7800000011b2d25b18a097fffffef83e261364a9f80000010d97ad2a2e8cc80000746bfb44988101d7fff9971b95aa6330a958002ec169f61c0f28c547ff5960e1a01c4e61b1f 0x8000000000000000029c800000000000000005c87fffffffffffffff115b80000000000000131b867ffffffffffffeda1b7180000000000008d43b1280000000000020d0e48b7ffffffffffad15a5539,
    unpack 0x800000000717f04b4cc78000000274c28444747a7fffffe1900a3a1f01bb8000002fbfbc2ee8536580000a4a8c9da44d3c487fff712ed958a446380f8003e1cc3e1ba1ee47327ff2ecddb10262f266ed 0x800000000000000007c480000000000000001b5b7ffffffffffffffc42d58000000000000033321f7ffffffffffffe2e119a80000000000003d31646800000000000b910eac97ffffffffff595e54aa0,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080b54f934038c23e486a 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffff9b94e47c76b800000004c59cb477f628000000279c4b0e1560c7fffff886398c8f3b0aa800003ca483ebe99216e80005a05092c15c248cd7ff67f7baa29573becdf8046dfa2b59433180045 0x8000000000000000001c800000000000000001127fffffffffffffffdd688000000000000001559580000000000000030f4e7ffffffffffffed7d9da8000000000000fa660d8800000000000022daa09,
    unpack 0x8000000008f3dd011d967fffffff38f44fa224a48000000111b5d25b2dc2800000eb14bf8f5bec3e7fffefd927be60d9635780002bfcd37838fcaeb08007c9edfec3e7cdc6eb7fae131ea22ec836eb12 0x800000000000000001447ffffffffffffffff7d47fffffffffffffffa21b8000000000000008f6e07fffffffffffffc991987ffffffffffffe903a0d8000000000001b5a2aed7fffffffffff54ea3afa,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080b54523f55f3c11d657 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffbe05be086447fffffffbe9de95f8c368000000915fe9ea9c2e37fffffada2e057514da57ffffc5f34c3794b5e13800092a95651fb4348e17ff868acf5eeb0ea7a768029601c44e5fc6566fd 0x8000000000000000002b800000000000000002ac7fffffffffffffffc2e2800000000000000175be800000000000001055657ffffffffffffe85361a800000000000058b5569800000000000b115a9d3,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080b54523f55f3c11d657 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffff5e2ebc6a12980000000d13c042b79227ffffffd87c6fe1dd0427fffff569a3a848ac32b80000cc7cd10537a24437fffcd8b501e94ab70107ffa70f2c3886810b151804074d5c24e712a3a99 0x7fffffffffffffffff18800000000000000004798000000000000000491c7ffffffffffffffac85d80000000000000178f8e800000000000007327d97fffffffffffffd1013e800000000000136296ff,
    unpack 0x8000000003c51e1ca91a7ffffffcb7a7d3088bdd80000021e18bc5e83eb2800000c1818ccfb45dff7fffe057085904bf4837800126f4621d2512a523800015c8c4b19cdce2617fc439f1b16be1961485 0x7ffffffffffffffffca3800000000000000049d37ffffffffffffffe8f537fffffffffffffe9b44c80000000000001acfada7ffffffffffff90c89eb7fffffffffff72d7c0c4800000000008d01ab4a7,
    unpack 0x7ffffffffdc9b4afe4138000000019eb740448a4800000015c13b31df15c7fffffc8493173b46088800001fdd1931e55c81a8000253aa597d7d2c7a47ff9e79a5ea2666fa26f8073a58632d47dde715f 0x800000000000000000097fffffffffffffffffeb7ffffffffffffffff9f480000000000000006be57ffffffffffffffea3f97fffffffffffffbbfa0a80000000000004a18e8b8000000000000166b72f,
    unpack 0x80000000039e5ff9ad1e7fffffffb4e5369caee480000000e8712f6a5fcb8000003ca5f62266983b7ffffb6a668f1304e8f080001581bc765cfd07128001ce96388c6bee35e77fe0f0d07e50b54dc9fc 0x800000000000000000097fffffffffffffffff75800000000000000003d37fffffffffffffffe6cb7fffffffffffffff1e16800000000000005860cb7ffffffffffff8b37ebe80000000000018daa599,
    unpack 0x7ffffffffe92a7ba61e27ffffffff3946c451c838000000300e71122e4bb7fffffcc5037fb5e99d1800000c37b6b469254a880003010a1de3ae130677ffa1960670dc61f4eaa806eac8f0fec8d313dca 0x7ffffffffffffffffffd7fffffffffffffffffe1800000000000000004137fffffffffffffffc4ec8000000000000001fe2b80000000000000063eff7ffffffffffffd05833680000000000045edac2a,
    unpack 0x7ffffffffdd2ff54cd6d800000005b231b3c9dcd7ffffffdeefa2e5e854d7fffffc27646bd2e13a08000046d970841d0ed6780000fac52a90d1acb987ff985c850d1fc2751fb807d72dfd85cd1e4afc0 0x7fffffffffffffffffc98000000000000000025c7ffffffffffffffffea77fffffffffffffff5b998000000000000003179b7fffffffffffffdddade80000000000008e3da147fffffffffff87b9978a,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080280d0f37509baeaf05 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7fffffffffe028e87be07fffffffeae85fa17bbb8000000240f4548833fa7fffffebe6f2d5890e097fffff1ce740b1de338c800022b5653b9e403c717ffe49b3d62af52a58648008cd7abb2ea2f41ef8 0x800000000000000000027fffffffffffffffff578000000000000000075a800000000000000002f57ffffffffffffffbe29c800000000000003274cf7ffffffffffffe875c95800000000000138fa7f7,
    unpack 0x7fffffffff261c5162917ffffffff1dd0edca63480000001f9d76def62907fffffe65bffd36c76267fffffe7da542e7cdc6d80001da107a5fedf6f337ffe082215ee06ea960d800bd5fc69f0e55bccdd 0x7fffffffffffffffffff7fffffffffffffffff9d800000000000000005247fffffffffffffffe0a380000000000000007356800000000000000829af7ffffffffffffd91263c8000000000003868c028,
    unpack 0x8000000006ecf96a560d7fffffffd4434215b82a7ffffffc28310a2481e8800000596b632f486b977ffffd627446f7018dad7fffefc5af27333157b1800229a55da7c163cce17ff06ca5695a6a92bc67 0x7fffffffffffffffffbd80000000000000000048800000000000000023e47ffffffffffffffdf5be80000000000000046cda800000000000010d11b97ffffffffffff25f0fd17fffffffffffb8bf2ddb,
    unpack 0x7ffffffffda908d449b6800000000c14b5d0230d8000000250ce1691cdb07fffffce471551d7909d80000128ff04e10fa36f80000e3917066a2713547ffec7bb39f8b1b42bcc8007723d52b11502f019 0x8000000000000000002f7fffffffffffffffffc77fffffffffffffffeb81800000000000000117257ffffffffffffffbb0097fffffffffffffbb87c180000000000004574ed080000000000011391d81,
    unpack 0x7fffffffff88138892d57fffffffefc8b793c17a80000001e513f2f1eccb7fffffecfa853983a7bf7fffff72c73af4c29c8480001d05a70d12d20a387ffe4b409a58d5695a2f800bd64125f3eb8f1a49 0x800000000000000000017ffffffffffffffffffc7fffffffffffffffff797ffffffffffffffffe728000000000000000dc587ffffffffffffffb09057ffffffffffffe9ce7c18000000000002565f646,
    unpack 0x800000000227dd3ae7167ffffffff8f88d88027c7ffffffe501511add811800000231bde6ce7e35a7fffff09571e4fc969cd7ffff88bfeb3db3628fb8000d6c641e0268890637ff9eb2836ce1069fcc7 0x7ffffffffffffffffff7800000000000000000188000000000000000038a7fffffffffffffffd5e87ffffffffffffffeb9b4800000000000002eb1b07fffffffffffffa73d737fffffffffffc74f5b08,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080280d0f37509baeaf05 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffc6b98a691338000000049528c5c732d7ffffffefb43fc531cf37fffffd51a80d68e841680000313470e24e4feaf7ffff62111a71e54bfe27ffeb2684a09c9dc0366800db4143b76547615c5 0x8000000000000000001a800000000000000000107fffffffffffffffec8a80000000000000012b007ffffffffffffffbbfc97fffffffffffff5988338000000000000d928f647fffffffffffbdffad4f,
    unpack 0x800000000316263e26957fffffff60c0aeee802580000006e951a1116e4c80000031a9650814c8247ffff8446f001319951b800044aa37da39a884c78000305db0e2704218317ff1fd4eaf074b82c4c6 0x800000000000000000c47ffffffffffffffff8447fffffffffffffffeda980000000000000051f277fffffffffffffd075407fffffffffffffd17c5c8000000000000b7ce7f67fffffffffffff8d5a1b,
    unpack 0x7ffffffffda908d449b6800000000c14b5d0230d8000000250ce1691cdb07fffffce471551d7909d80000128ff04e10fa36f80000e3917066a2713547ffec7bb39f8b1b42bcc8007723d52b11502f019 0x8000000000000000002f7fffffffffffffffffc77fffffffffffffffeb81800000000000000117257ffffffffffffffbb0097fffffffffffffbb87c180000000000004574ed080000000000011391d81,
    unpack 0x7fffffffff19beb5379c8000000067d08ca82fce7ffffffc73c980156d8c7fffffdd5ada0893e88d80000331044ac75c7e4d80000278f1a05f84d03c7ffd8c40aaf9163df6f68016077f404d15fc651c 0x7fffffffffffffffff918000000000000000038a80000000000000000dbd7ffffffffffffffe81218000000000000000ee81800000000000003d01348000000000000a869c387fffffffffff292f8610,
    unpack 0x7ffffffff7ccd54d871b7fffffff4f2e7a38f8798000000dcd7ac23c6efd7ffffffb14bf3de575457ffff7ac4fdde7ad93c6800048d11660c5d9db1c80013424801ea3eaae867fe79e01e1bbc2a268a7 0x7fffffffffffffffff93800000000000000021bb7ffffffffffffffed6507ffffffffffffffe4d91800000000000007ea28d7ffffffffffffba3f4ea7ffffffffffffa4d55d58000000000025a5ff04c,
    unpack 0x8000000004069aae7ad57fffffff62f147673afe80000006425ee6a97a498000001f21f24d16d5b17ffff9d550d835d9161e80004103c1741b11aa8e7fff9bec9ea8cfe6cd997ff51abbe21b51d94a29 0x80000000000000000005800000000000000001277ffffffffffffffff5b77fffffffffffffff92048000000000000009591380000000000000476b827fffffffffffef8ea0f3800000000000aa57e431,
    unpack 0x7ffffffffb939cc6766a8000000017fb54e2638680000002da2b01d62a2f7fffffb02622ace0f5bf800003777c00a6645a6b7ffffe8aad57e5a48eef7ffde37c85369a7e1128801d5b5fd71bc5e16091 0x80000000000000000008800000000000000000117ffffffffffffffffaa1800000000000000019f78000000000000004557d7fffffffffffffab49a77fffffffffffffb7ff86800000000000741dc1c6,
    unpack 0x8000000001092b32ef8980000000af5ea21081fc7ffffff69a6232d80a6a7fffffef4a43192a2583800006ec12d7b67de8437fffc1aaae2276cac1487ffeca69f1199ec7c84480227454c828c5146fa0 0x7fffffffffffffffffee7ffffffffffffffffaaa80000000000000003f0e80000000000000005aca7fffffffffffffdad54a80000000000000f22e75800000000000148071e67ffffffffffe4cca94f8,
    unpack 0x7fffffffeeeb9d3c0b1e800000001a0926071e738000000de132609c49af7fffff43d4c03c49b65e7ffffd4c2e258dba91348000b8c92ebe63053c627ff79c0782291d352edc80239554afabb9f4bc8d 0x80000000000000000025800000000000000005027fffffffffffffff9cec800000000000000258d08000000000000023903d7ffffffffffffc5a861980000000000017062f3d800000000001863d9713,
    unpack 0x800000001f7efa4730857ffffffee5481816e04c7ffffff38f90ccc74b67800001840e7e1e8b8f447ffff4ee7e2a56c32c467fffb2807c79cd400e2a80073dfbf57f8d7e0ff57fda3dc2f188fba0d046 0x800000000000000000e87fffffffffffffffff3d7fffffffffffffffb04d8000000000000002b4697ffffffffffffff23dea80000000000001f3934b7fffffffffffe49ba0167ffffffffffe72f33db9,
    unpack 0x7ffffffffa0a988df6618000000035e9cdf37d98800000035c49e9ece91c7fffff8a8b943972b8b480000345303d6e89f43780005de493f6869ad6597ff694405fe7fee2ade980456acc53d7f7f061c7 0x8000000000000000000b800000000000000001457fffffffffffffffe5a58000000000000000b9ba80000000000000071b6d7fffffffffffff0110e78000000000000a2ba8828000000000003a1c44cb,
    unpack 0x7ffffffffddbfd0de06e7fffffff1c0faa4dbd9e8000000f2de8ff1430717fffffdc3d5f8a7e62fa7ffff62667d77838ead68000b76b6a5967d39a067ffa0cd2086bb6215cc68014b7ecbd01cfe5428e 0x7fffffffffffffffffd2800000000000000009257fffffffffffffffa8af7ffffffffffffffebd8c8000000000000041612e7ffffffffffffe0002097fffffffffffeba48df38000000000021bf98c63,
    unpack 0x7ffffffff9892c03d2558000000075eaf32875ae80000000b0c351e703417fffff84d2645da36fd7800004cffe3a8b3839dc8000524186fae80bd72a7ff657d7f8d3f10e19728049b848214ed594a8ef 0x8000000000000000001f800000000000000001067fffffffffffffffda1b8000000000000001d9ed7ffffffffffffffbb7e47ffffffffffffecb17e380000000000017d6bc787fffffffffff919f90a1,
    unpack 0x80000000490ca2c7e1407ffffffb0e407dbedfc58000000ad3a8a7a32bb08000026d6033ac42f4187fffdd60ca1cb8a65c9c80008cd23eb231cee1b480038ad06e718b2c34487fde9521199495b682f4 0x7ffffffffffffffff77580000000000000005208800000000000000100c67fffffffffffffcaa7ff80000000000001a464f78000000000000ac6c3967ffffffffffebed952e1800000000005869991fc,
    unpack 0x8000000001410b083f1d7fffffffbe1b16bc67b880000003c2c9773edcdd7ffffff5d4f40407d6377ffffdbfc850d89821d280002b31a1ad711744f87ffe95e2a6d6b5f21b908004ea5da398837fde37 0x8000000000000000000d7ffffffffffffffffe8880000000000000000ed07fffffffffffffffd3cf7ffffffffffffffb487f800000000000008381677ffffffffffff74d8c978000000000004d536450,
    unpack 0x7fffffffff62088e247d8000000001da9ca808e8800000011a5911326f987fffffe9840cfa38c8ac8000007d043c81995d05800006f25b53a63cdaca7fff74461a106430bf8080032680263ed6a95127 0x800000000000000000027fffffffffffffffff708000000000000000073b7ffffffffffffffff6827ffffffffffffffbeb2180000000000000365cf27fffffffffffff4bcc7b80000000000004b374ca,
    unpack 0x8000000001358a5f0e117fffffffc0ce8eb129f080000003822828713e5b7ffffffa0c0894404ddf7ffffda684bbb7938cae80002a19a48862fa18ef7ffeaa39009e18382a2580048dae70138bd43a08 0x800000000000000000107ffffffffffffffffeed8000000000000000072380000000000000000e4f7ffffffffffffffc15628000000000000056bcf17ffffffffffff98d5a7780000000000040ac63cb,
    unpack 0x8000000004429f511d2f800000002c914dcbda0b7ffffff9ce65d3da8ef28000003dca321cb74a1a8000002c9cde24a777cd7fffe166e9cb464c517e800144c74148942ebc8f7ffb1b2a63eb7358283b 0x7fffffffffffffffffdb7ffffffffffffffffea1800000000000000021237fffffffffffffff7b9c7ffffffffffffff23bfc80000000000000b86d17800000000000055aeadf7fffffffffff0c20f969,
    unpack 0x7ffffffffb7052014b887fffffffc4345895ffa68000000758298a4b2c4d7fffffb89ec49cd7ddf97fffffc45f04c5dbfee88000241c517871c065bd7ffe7f08e0524efce89c8005d296e164ec52c3d6 0x800000000000000000128000000000000000021a7fffffffffffffffdff7800000000000000002df8000000000000013d4c27fffffffffffff4b77837ffffffffffff634df508000000000013180edbe,
    unpack 0x8000000001859af797e47ffffffff54e5c49016e7fffffff752aab091b3d8000000fbe78825bc74b7fffff6408bd5d215ae97fffff4dad9a48560f8480005ae37d3c990f608a7ffd10e37c51a9b24672 0x800000000000000000078000000000000000002e7ffffffffffffffffb1f800000000000000027517ffffffffffffffebe10800000000000001a3b337fffffffffffff5fb8617fffffffffffe0d1d651,
    unpack 0x7fffffffdc1fcc45d56d80000002b82b2a0e8aaf7ffffff91a96e22522e57ffffe9481bd7f50556e800011b03326135b3f0f80000d666f2503a471c47ff90839abab2bcca823802b37a362f423f5f44f 0x7ffffffffffffffffc0f8000000000000000136c8000000000000000e28b7ffffffffffffff1cf93800000000000002fc94f7ffffffffffffed43a1e8000000000004245d92c7ffffffffffe89d051bb,
    unpack 0x800000000a4ab84fcc5e7fffffff43d63bf3fc347ffffffec2c19c20fa65800000f8067041d916157ffff0c1aae7b1ade15080001e7e3b57c796bc598007e93fc2c0c37ab0e17faf781b967258b812d3 0x800000000000000000e27ffffffffffffffffd347fffffffffffffff9a54800000000000000654417fffffffffffffea1cfb7ffffffffffffe85ca438000000000000fc500e17fffffffffff8909b47f,
    unpack 0x80000000160286d58845800000006b0e1401902d7fffffe7ea5c2a1835ba8000011af24ca2b727f07ffffe8c1f5a41fcaa1b7fff8f37e6cd1232a12d8005482b51f52e0f19037fea5646875119b47f5c 0x7fffffffffffffffffdc800000000000000001f17ffffffffffffffffb16800000000000000104157fffffffffffffd5a8ec80000000000001c5b3fd8000000000001b2138677ffffffffffbe3f6d119,
    unpack 0x800000000659c4e3c0ce7fffffff1739304fcb0280000005f39331b2a699800000d115b5998b9ec67fffee075bd877673739800046dab77c14589d0880078aec04413415f1297fab58cd75140d78960e 0x800000000000000001797ffffffffffffffff6c67fffffffffffffff9815800000000000000abcdd7fffffffffffffb336867ffffffffffffe86e91f80000000000024f4675b7fffffffffff5eefa4ef,
    unpack 0x800000002c7873bc629f7ffffffcf49629a2f3058000000798385f61dec9800001a6bd48a7d79abb7fffe8d0cca9f6e462588000331d666b947b943c800557362e4c96279a777fd978c2c249eedece43 0x800000000000000003827ffffffffffffffff2897fffffffffffffff149e800000000000000d97c07fffffffffffffc231d08000000000000218afb27fffffffffffc3b907658000000000004c6683c2,
    unpack 0x7fffffffdee73d1a024b80000006f78e358f979b7fffffc4b714b07c70a47fffff01e0757856ff28800021dc46ce2a9862737fff3b7f550676f8aab87ffd213164cb2c1594fa8025f5903c5e37ce6f58 0x800000000000000004757fffffffffffffff8fa480000000000000020a2580000000000000288e117ffffffffffffd5be9bb800000000000016ef90f8000000000019853c5df7fffffffffee2b8a3f9f,
    unpack 0x800000000aacdef863af7fffffff46af88c24cbe80000001377a369eec64800000a63bd2fa2fed7a7ffff405d749177ad2ce80002db286867e603cb6800553724b2116cc685c7fc27e93df4947933974 0x800000000000000000de7ffffffffffffffffc587fffffffffffffffb251800000000000000554e17fffffffffffffe4d4b87fffffffffffffa454aa800000000000042a07b17fffffffffff95c52166,
    unpack 0x80000000084dfba201c57fffffff0438f30bb30880000004fd4229f7ea8c800000aeb25cb785f3e47ffff1a38fc4eddec9ed80003bea1bf20b3f4ed8800604c2899f2c9e2aaf7fb9b698a834d6ee62ac 0x8000000000000000012f7ffffffffffffffff8f57fffffffffffffffac97800000000000000639847fffffffffffffece9e47ffffffffffffef064e27ffffffffffffd06f77380000000000097d9bb89,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080c347287ef11801b459 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffb9a340afdac7fffffffafbaa8e02e1980000009f3b7f80877ec7fffffb03358bb3533c97ffffb8b2f62886a0d2380009ec8814a2ddd687d7ff807a342a0fd9335ad802ad3ecca7f70937333 0x8000000000000000001b800000000000000003ad7fffffffffffffffbb3d800000000000000167728000000000000015cdac7ffffffffffffe390f4880000000000006336723800000000000d023b680,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080ae39abf738c1814acd 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffbf59eaede547fffffffc036bf9cc14e800000089c3750498a167fffffb55b72ee82e54a7ffffc5ea6bb39df793080008c0f7feff9faba8f7ff8ca18404a6446aa518027575ffbbe900710b6 0x800000000000000000208000000000000000031a7fffffffffffffffc19580000000000000015f14800000000000001269247ffffffffffffe6b06518000000000000637d801800000000000aeacdb35,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080ae39abf738c1814acd 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000003ed6a12e1977ffffffccaa1e5c6821f8000001f874ffdc1cfd5800000c86b0d2ae192cf7fffe1f054a82f14c53d80011310b162926b2608800028b647727c8775667fc743495b037bf4f1c4 0x7ffffffffffffffffc288000000000000000477b7ffffffffffffffecd807fffffffffffffe7aafc80000000000001b7d1d77ffffffffffff91c4d7f7fffffffffff6bf735958000000000090b40b3ad,
    unpack 0x80000000006eab95e4817fffffffd0983203523b80000003c330144eccc97fffffde7e402259b64b7ffffef75aba680011b0800040bee679c790bf8c7ffa03ede3546165e0ae806bb6326c2984af98c1 0x7ffffffffffffffffffa8000000000000000007d7ffffffffffffffffc8d7fffffffffffffffe22d8000000000000002efc58000000000000003904e7ffffffffffffc53f3aa80000000000037710ad2,
    unpack 0x7fffffffffeee26b276b7fffffffe6a5cc2bca1d800000029760fb0298017fffffdfada131a0fcd77fffffe7f25f08ffc3fc80002e390aa195867aa77ffab9997cd4f4bb86cb8068759011f9e3fafe6c 0x7ffffffffffffffffffe800000000000000000327ffffffffffffffffe2e7ffffffffffffffff89e800000000000000138c3800000000000000168867ffffffffffffe0bb55f800000000000241d253d,
    unpack 0x7ffffffff8f3a044271b8000000039323817fbab80000002cfeece6321dc7fffff9ff1a22a30dbfb8000038067d2bab7491c800021fe5495045fd9b27ff98e3d2a1796d51c988077b1ac42fef8932701 0x800000000000000000337fffffffffffffffffc87fffffffffffffffe5558000000000000001359380000000000000043ab67fffffffffffff04286d80000000000007b71c6f80000000000077795438,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800a86be43dc2b40349f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7fffffffffd24aae10017ffffffff7c1f4a1b58b80000000abc053df76417ffffffd6bf2e65927d67fffff964453a74549eb8000095c80ad19f1569f7fff9ec5812b4ca645848001be46676070463116 0x7ffffffffffffffffffe800000000000000000497ffffffffffffffffcd58000000000000000042e8000000000000001b2457fffffffffffffe7047a7ffffffffffffffdc79280000000000010bb6da4,
    unpack 0x80000000003fe4955d5f7ffffffff4f932ebc00e8000000095e78ca61b0a7fffffff684f785c5f927fffff87b42daf80267680000942edec1905218e7fffa52a333fb6552cc08001a0512d17d05a4cfd 0x7ffffffffffffffffffe800000000000000000257fffffffffffffffff2f7ffffffffffffffff4c68000000000000000db80800000000000000113e17fffffffffffff241f2480000000000009a9f2c5,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800a86be43dc2b40349f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x80000000020b874594bb7fffffffb5c79251491d800000016e559547ebd88000001fce3b6cfcdcfe7ffffdcfa79c3750273480000b92ee3459362113800037043f5c75b42a987ffcaebca22c81a530c5 0x7fffffffffffffffffa4800000000000000002b9800000000000000008f87ffffffffffffffe12458000000000000016faac7fffffffffffffe53d4c7ffffffffffff2f09fb180000000000095829e11,
    unpack 0x7fffffffff9c219145348000000004b40b4f078b80000000c66cda2d8f777fffffeb2cdeda17817c8000006ccd34e953d9e380000a535b7e8ff518527fff3edf1e1ec0cbd56c8004503f18e9c85cc375 0x8000000000000000002e7ffffffffffffffffef67ffffffffffffffffb33800000000000000077837ffffffffffffffb8676800000000000002d74327ffffffffffffece589580000000000002868929,
    unpack 0x8000000004009c485ca47fffffffca145e86a146800000000edd3f1d585d800000240cb66623e21c7ffffdff3d1ca6c6ddd78000090010ca9e4e2a2f8000412420df292df7477ffce5f7d7f7c6515de6 0x7fffffffffffffffffd3800000000000000000b9800000000000000010027ffffffffffffffee19280000000000000034c808000000000000089302a7ffffffffffff7f9ec367ffffffffffff02b0628,
    unpack 0x800000000f3965cc40667ffffffeac75128df63e8000000919afa15dc93080000070cc10000302687ffff202e2d5e0e392618000aafd3b6c949a8c717ffb93dcc155efd53eb2800d251f52758360be4b 0x7fffffffffffffffff3880000000000000000b9e7fffffffffffffffe0357ffffffffffffffb78ad800000000000003af3cd800000000000006d547a7fffffffffffda730164800000000000b7020645,
    unpack 0x800000000d7488e6997f7ffffffed28f2f7e810a8000000819b7368c926380000064033e42bba0ae7ffff38da7d852661ec38000988292284a6cd4be7ffc0be6b2d223280827800bc63d21d7ca57b8f4 0x7fffffffffffffffff4c80000000000000000abe7fffffffffffffffdfaf7ffffffffffffffbf49a80000000000000365b18800000000000004f26de7fffffffffffdeaed09d800000000000a6a53085,
    unpack 0x7ffffffffbbf759214f17fffffffcd28d64a12cc80000008b6e3d697a22c7fffffa31c5ee2413f817ffffd352f9c7bee095f80008d065ac16ffe7c287ff86a31dd3dd86c3a2a8029e958ad47e81da315 0x80000000000000000050800000000000000001c67fffffffffffffffbff38000000000000001d268800000000000000c3d567ffffffffffffeb1760880000000000005086906800000000000a077f6b9,
    unpack 0x8000000057791af7c3727ffffffd9aa4fa4cff817fffffe8b5a00801649d80000283f2a54c70d7f17fffea0b668d22a79fdb800028b35d81c36beb438002f13b8ae7564046357fed5dfbec1725292742 0x7ffffffffffffffff82e80000000000000000dc3800000000000000355537fffffffffffffd5c67f800000000000000c0d71800000000000139fbd0a7fffffffffff528ff40b7ffffffffffa75a2afe2,
    unpack 0x8000000000e26e72d0b17fffffffecf2f187b79d800000007ffc35689d93800000066468dea3b34e7fffff3a9d7ec73eb9188000093d54a22516db1b7fffc3fb0741e6569b1b8000af71184edc848284 0x7ffffffffffffffffff58000000000000000006f800000000000000000417fffffffffffffffc20780000000000000024c57800000000000000f16ca7ffffffffffffde2185f800000000000082e6adb,
    unpack 0x8000000000e26e72d0b17fffffffecf2f187b79d800000007ffc35689d93800000066468dea3b34e7fffff3a9d7ec73eb9188000093d54a22516db1b7fffc3fb0741e6569b1b8000af71184edc848284 0x7ffffffffffffffffff58000000000000000006f800000000000000000417fffffffffffffffc20780000000000000024c57800000000000000f16ca7ffffffffffffde2185f800000000000082e6adb,
    unpack 0x7ffffffff1781da1f20d800000000cf085d67032800000085ac5100f29857fffff900d726f22ae498000011f7fdf542b77ad800022e44a84488c921f7ffe3d0c15a669e9f9f680076267c62b8107ca32 0x800000000000000000aa800000000000000006407fffffffffffffff6506800000000000000300eb800000000000003317657ffffffffffffc7596d180000000000004e0b14d800000000002183f6e84,
    unpack 0x800000000e848a2c386b7fffffffbaf26fa4dec77ffffffa4c6dbdd2badb8000006de554d5a13cb47ffffd7cd5db3367c9157ffff38542846ec7bfaa80011051b8e0d942e8117ffb0e42f729aced20d4 0x7fffffffffffffffff287ffffffffffffffffd5880000000000000008c317ffffffffffffffb66927fffffffffffffe8e017800000000000034344a07fffffffffffed7a89a17ffffffffffea63b4384,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080c347287ef11801b459 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x800000000362f3ef10867ffffffc7cd7e2fbeb9180000027136ad25844b5800000b3bd863a0c173a7fffdd1d4325e46c0e8780014e9aeed74378bd327ffff0a485202ef20d927fbe34e561a00501206d 0x7ffffffffffffffffcdf80000000000000005ed77ffffffffffffffdcf217fffffffffffffe895a680000000000001e3722f7ffffffffffff8668dd07fffffffffff6aa6a1418000000000092817792e,
    unpack 0x800000000eef7d27524a800000007ba234ecf5587ffffff325b24a73ac4980000017bd029a0d61178000061eea3aa95e79a37fffe9f59c7a4d26db4b7ff97a2d26a158dae6468088d80d783d528a1877 0x7fffffffffffffffffb37fffffffffffffffe7638000000000000001364e7ffffffffffffffeaab37fffffffffffff7d33b080000000000005cf69328000000000000783a1077ffffffffffc869d2b32,
    unpack 0x8000000084c9e5054ccf80000008bed310b0169e7fffff6a8c10da956e978000023a07847466a0988000190ed87ed282efcd7ffefda7d152854068297ffec4bc1019bb252afa8027461ae02a4442786f 0x800000000000000006807ffffffffffffffddf7f8000000000000012649d8000000000000040249e7ffffffffffff56c2ff080000000000044a252448000000000028092b5dd7fffffffffc5e4036b32],
  ![
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000842aa848f17de95b5d9d 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080a40eac0b5442eb2f3f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffff9a8f35d986a800000002052af46c7dd7fffffff860e237fd5d8800000018430d9006d4c7ffffffc4a92bd8bb3968000000682be527e51207ffffff8a82d7374aace80000004015cb96790ed 0x7ffffffffffffffffec080000000000000000ffd7fffffffffffffff26d6800000000000000c9eb87fffffffffffff54a68a800000000000078b12627fffffffffffba972d0b8000000000020b5c705a,
    unpack 0x8000000016d1b19294fe7fffffff3ed2437697c17fffffff14dbdec53ea38000006c47989ecf7ff17ffff76747e743fd712b800089d6a97a4bb19b907ffa840869e03b827b588018702fa7ffa8bf49f7 0x7fffffffffffffffff1480000000000000000665800000000000000002477ffffffffffffffd5cc18000000000000014ff6e8000000000000068e38b80000000000003864ce47ffffffffffdc6c5fddf,
    unpack 0x7fffffffdbb16ce0ac05800000054ca4efbad2bb7fffffd6a65aaded97b77fffff813973d1677fc9800015f3168459dd5b6d7ffef181a3cfc745dcec8009049f7624ce9f68957fd76dbf55e515ff71bd 0x7ffffffffffffffffa17800000000000000038627ffffffffffffffde3fe800000000000001730bd7fffffffffffff9a305e7fffffffffffefcc72da80000000000195c3efcc7ffffffffff2b673592a,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080f848ff8b83c796a3f0 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x800000000123ee999135800000003080cb70140c7ffffffaa116535d2788800000560ff8cd1e026f7ffffbcfcc779824e91880002a24bbb2be2d61167ffed866dd8d1b57b4ab8003fa0df1c6822ebf6e 0x80000000000000000004800000000000000000c47ffffffffffffffff23180000000000000004c5a80000000000000045c267fffffffffffff63533e8000000000000be0fa4c7fffffffffff67c31051,
    unpack 0x7fffffffffc1da818fae7fffffffbaad193274ab80000006da1e9194161f7fffffab54c687a99b087ffffe5bf9d7a04e3b5f80009b44b6143e1ec4c27ff59d6c8eda013889358041333114f5ef78f87c 0x7ffffffffffffffffff080000000000000000077800000000000000002557fffffffffffffff8752800000000000000592ac800000000000001eb88e7ffffffffffff74010b280000000000084e685b1,
    unpack 0x800000000c6afd4e4054800000005041453102d67fffffedee75b832b36580000116508bf1bf99bb7ffff9be8b4dbe4507497fff8facd4fcd247b14b800b810f5d1ef88880d07fab29fe7521fe36f0ee 0x7fffffffffffffffffbe800000000000000003b27ffffffffffffffff1157fffffffffffffffc71e7ffffffffffffff724b880000000000000d8c6cd80000000000009ae98487ffffffffffde2d59719,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080f7956c144418326f96 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000002c4dca79f4c7fffffff80d6f97e015380000005a299eaefe78480000016b0bba30e2e937ffff84c8306e8306d6e8000987a9b6af25a590b7ff983c606b0fa5a281280202b9321aba039bff8 0x7fffffffffffffffffdf8000000000000000000a800000000000000019867ffffffffffffffe05b180000000000000110d1f8000000000000051d7f77fffffffffffeeab152d800000000000b1847f29,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080f7956c144418326f96 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x80000000095ce2d36e8e7fffffff6c4e6e1b65a07ffffffe4f4c98cbcf94800000893e817a29da747ffff7ee49ce38938bca80004b8c8298f90c067f7ffe16d53607572fb18280069926389537973f16 0x8000000000000000000d7ffffffffffffffffabc8000000000000000a71b7ffffffffffffff6ced08000000000000029e4bd80000000000003305c127fffffffffffbec2f5328000000000014717c54c,
    unpack 0x7ffffffff7999914e2c47ffffffffcfd85982cd8800000091c6ae2d8098b7fffff3e82202de9b692800007871142f7fc3bf680001d897812817a7c8e7ff8f71641aff4b21505803c14dd046a203c8589 0x8000000000000000005b7ffffffffffffffffc637ffffffffffffffffff68000000000000001c71e7fffffffffffffece5148000000000000036e21f7ffffffffffff9f32c758000000000011f4ff707,
    unpack 0x8000000040582bb5dd437ffffffdacbc410974627ffffff41f9ba9c9d69e8000021f0b6db0128fe77fffe699f7c6611d8dd08000692f7067900204fa8005312a16490389df3b7fbd4a82f56a864b0b09 0x800000000000000000ce7fffffffffffffffe37f800000000000000172d87ffffffffffffffa061f7fffffffffffff6333388000000000000eae2be67fffffffffff8339413b7ffffffffffcf8b91e8a,
    unpack 0x7ffffffff65df3ac72868000000092df4e6fe4d57ffffff753f08f7aedd98000008438b671ed13ab7ffff82000fccf6c653f80007811654eff2a3a837ff8d95a856a89d92e2b806d0769f9e3b17bf107 0x7fffffffffffffffffe68000000000000000019c7fffffffffffffffe69f8000000000000001868f7fffffffffffffe8aa0e8000000000000164202c7fffffffffffeac8e8cb800000000001437b339f,
    unpack 0x7ffffffffdbdc5f501ec800000002280c1b694567ffffffdf63d5dab47b28000001f13a5d58ba7e17ffffe262a4fd1156b0080001c3872bd4563efe17ffe51ba9d45362654e68019a03c82b16c54f130 0x800000000000000000147fffffffffffffffff658000000000000000025b80000000000000001ee67ffffffffffffffc0cba800000000000004afe967ffffffffffffb2ed8e08000000000004b4b4b3d,
    unpack 0x8000000001e56ff254b17fffffffe699b5aaf26480000001489833c70b7e7fffffefb05157be6209800000c6f80bdc2af33d7ffff71cc4ae5bc2422980005a569b313f2931ea7ffd4f512a314750a978 0x7fffffffffffffffffdd8000000000000000010c7ffffffffffffffffad97fffffffffffffffe8ca800000000000000454607fffffffffffffadf8e480000000000004f461427fffffffffffb94a6eee,
    unpack 0x80000000060634acfb2c7fffffffb27bb2cb287b8000000261fa5937d0548000000c0f34a54b63707ffffc2c2899123d1f5980005ed2888df39e67f47ff93d2bbfa9381ca4ad806c4c999ecede6cb2b7 0x7ffffffffffffffffff58000000000000000009b7ffffffffffffffff52e8000000000000000c67c7ffffffffffffff5255e8000000000000045a75680000000000004584f2f7fffffffffff573c9163,
    unpack 0x7ffffffff4ec884caa3c80000000ac48fd0a28c77ffffff9db37d6910fc38000000fcd29cbcbef34800002c333f775f7c9c67fffbac7ab060972e2f18003cec1b0882e1cd40e7fdf01243bbe3eac3bd6 0x7fffffffffffffffffbe800000000000000004827fffffffffffffffd61b800000000000000007d9800000000000001d76e07ffffffffffffdd9c90d800000000000105616e180000000000081bae1b6,
    unpack 0x8000000001e526e5027a7fffffffe8c2fe99f157800000004a34b958d0e7800000144bf6219bda297ffffd0d80933f51dbe9800047b5449872b0d51c7ffa593c82910010e21a80654415a77840596e6b 0x800000000000000000097fffffffffffffffff7a800000000000000003e8800000000000000008f37ffffffffffffffd7074800000000000001bc5aa80000000000000ac1fe67fffffffffffd120b1df,
    unpack 0x8000000014940985f71d7ffffffeb2dffa06a5aa8000000aa11b50784d8e7ffffffc0a4f93ab13b57ffff9a8b69b18a7f35a800090cd14a592c7ec287ff70a1ad97b3915b851807a1c1f181984cd1681 0x800000000000000000d17fffffffffffffffe7e580000000000000011aef7ffffffffffffffbd8057fffffffffffffa4cee580000000000007d26f967fffffffffffb901a2ed7ffffffffffff1159553,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000801e11f089ff8f877776 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffe8b3139d75080000000077b766b1fef7fffffffe399d31dbf4e800000005aac1341876e7fffffff21d4cce0c5918000000186868d1399e27ffffffe47284770c9ab80000000f09bda1dbdf6 0x7fffffffffffffffffe9800000000000000000cc7fffffffffffffffec2a8000000000000001ee267fffffffffffffdf27e1800000000000019820177ffffffffffff0a31eac80000000000076a256cc,
    unpack 0x80000000041aaf860ae97fffffffdb7d71bbbc717ffffffff54e301cf792800000128f2db368c7a37ffffe7554d9de18264f800018fa89b2eb728e0f7fff00f676446ef1c524800472f3e8e59fbd9a7b 0x7fffffffffffffffffde800000000000000001577ffffffffffffffff9777fffffffffffffffd8698000000000000001f56580000000000000128c4080000000000000d31f6f7fffffffffff9ac474b0,
    unpack 0x7ffffffffb515127953680000000e6223615e1b97ffffff86cbf92dfddde7fffffee8bcc318d2f24800003d01915cba3f51c7fffcf61f8a500f8a8e98001a36eba4f534d9bb27ff89d4b42bf3b5d3302 0x7fffffffffffffffff6e800000000000000007867fffffffffffffff96a98000000000000005a1a77fffffffffffffd938b57ffffffffffffddff60780000000000044e1bf237ffffffffffd79936324,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080388f3d3663bdd3e424 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x800000000055f8ca28cc800000000b18cffdf5c57ffffffebdd3137fe6fc800000143798a6741ae67fffff0403fa45bf7193800009e7b92711118e0a7fffba85fe0afeaa077e8000ef47fb3e1b856c5b 0x7ffffffffffffffffff68000000000000000007c7ffffffffffffffffd527fffffffffffffffe1e88000000000000003f8d87fffffffffffffbc41d180000000000003c54fd27fffffffffffd5cbdad4,
    unpack 0x7fffffffffb31618ba1c7ffffffff1e14dc98f0a800000019ccdda15afe77fffffeaff18b64f03847fffffb4b978acd6f34f8000230397cdeeb43b477ffd9e39e4e11093d5dc800f0fb03a39eb1e0e46 0x7ffffffffffffffffffe7ffffffffffffffffff3800000000000000001d37fffffffffffffffe1cb80000000000000011b3f80000000000000083e107ffffffffffffdd49ab28000000000002571e54e,
    unpack 0x800000000324a05538da80000000053da04f6f837ffffffc36ea8047490f800000425990287cc0517ffffe4defaef98959447fffe87c1b8e36b404d080029b5874b4d7bc4da57fec7f5578ab2fbf89de 0x7fffffffffffffffffed800000000000000000558000000000000000082b7fffffffffffffff62538000000000000001595b80000000000000558c1d7ffffffffffffdca90727fffffffffffab8b4c04,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000803891f95709286e8f5b 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x80000000008f2f94d23e7fffffffe314742435ce800000015882b89551bc800000045e2b23c811f97ffffe3db8bed64640ea80002361b66dce6ced5d7ffe7cb5cd8332f88c51800785842c92a553033d 0x7ffffffffffffffffff58000000000000000002f8000000000000000049f7fffffffffffffff8aa38000000000000004a4d7800000000000000680e77ffffffffffffc6b12b880000000000028f4abdd,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000803891f95709286e8f5b 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x80000000024ee275cb4e7fffffffdccd889e9b347fffffff9bdf95177730800000203d80e2fbd3377ffffe1a847bfce73c56800011c1b0e2f55f1ad97fff8d070912d55790b880018d0385e3734f45c1 0x7fffffffffffffffffe77fffffffffffffffffaa800000000000000024c87ffffffffffffffda121800000000000000e08a580000000000000911c3f7ffffffffffff22f8b4b80000000000042c7073b,
    unpack 0x7ffffffffde3ed11e5d78000000001a9bfe3fd038000000212dd99fc94107fffffd2781ac2f9e2a5800001cb56acc9e347518000068eac134c8bd4a67ffe5cd4255f28788396800e0a2a5787af8db9ae 0x800000000000000000177ffffffffffffffffed98000000000000000039f800000000000000057617ffffffffffffffb4a468000000000000012cc977ffffffffffffe7bf08780000000000044ee2f6a,
    unpack 0x800000000e34da6d75cd7fffffff712627fa0cd07ffffffdaed5695241488000007c6e510d8d4d487ffffa014ad4083f717b800019b14a1fbc0c75ef8001305505856ae90fcf7ff0749a91de70ef4405 0x800000000000000000117ffffffffffffffff8e4800000000000000069ac7ffffffffffffffd9c5c7fffffffffffffe3f9fa8000000000000351a6d97fffffffffffe005073f7fffffffffff86514d7e,
    unpack 0x7fffffffff86aa1727168000000007dc626540797fffffff8626e16a3ebc800000074bb64be382dc7fffff90a62b353458a8800006a1fd76c55f2bb47fff9adec337ee489f6c800605e73afcbb55b1e4 0x7ffffffffffffffffffc7ffffffffffffffffff9800000000000000003187fffffffffffffffca608000000000000002260d7ffffffffffffff42c257fffffffffffffbfad1c8000000000000c24947f,
    unpack 0x80000000005a66e777c07ffffffffa6fec9ed560800000004befac681f587ffffffc2e271228263a8000002ebc239c1236497ffffde9481d4ccd220f8000153b941fc73672737fff5e2232d87d0c76a5 0x80000000000000000007800000000000000000087ffffffffffffffffafe8000000000000000593e7ffffffffffffffc2c51800000000000001b83337fffffffffffffc0e0ce7ffffffffffff858e4f8,
    unpack 0x800000000134280992447fffffffec1b61f3584480000000c93305d814327fffffff84065ce2b2f17fffff3c7c958f676aaa80001542f990505aabeb7ffe6e1d9f3d9cafb3408019692d642a1e7b0bfa 0x800000000000000000037fffffffffffffffffd28000000000000000005f800000000000000021a07ffffffffffffffca9f8800000000000002c4d3a7fffffffffffff2146727fffffffffffed04852f,
    unpack 0x7ffffffffe6d821ee8c28000000024ea01a559da7ffffffe3ff070769c2080000009e02603042034800000659ba3b93609a27ffff184d564b0cfa57c8000dce11e231203d34b7ff851326ec7f1a32758 0x800000000000000000027ffffffffffffffffffd7ffffffffffffffffc99800000000000000034048000000000000000d8247fffffffffffffb4d21f800000000000048b3d2d7ffffffffffff35af87a,
    unpack 0x80000000007d3cf0b9c27ffffffff98185523b26800000001f16244f603c80000004484a00c126077fffff51f14a12f77f81800010ca91350a80d57f7ffeac2a12cf3a3650588017ccc84285b0bd9db0 0x7ffffffffffffffffffe7ffffffffffffffffffb800000000000000001207ffffffffffffffff294800000000000000025e180000000000000023b528000000000000029cc447ffffffffffff4f3645c,
    unpack 0x8000000001ce29ad91e37fffffffc26ff4dfe68b80000002e948800aa82a7ffffff3a7be4e7c1d6f7ffffef974ab37ec332280001eeaa0720c7feb967ffdf296e19d8c43208c801c94832268c1aef47f 0x7fffffffffffffffffe98000000000000000007180000000000000000e237ffffffffffffffec9ca8000000000000006baff800000000000008a31657ffffffffffff30c87768000000000005d0010c1,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080055da9af11d1d8d71f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x80000000004be60c03ae7ffffffffce46bcb22307fffffffedd7ce3a055f8000000329a2e1de0c977fffffd5142808145c0f8000017fd92e300f64807ffff6605e74508067578000216c31f49a7f3bae 0x800000000000000000097fffffffffffffffff92800000000000000003527ffffffffffffffffd477ffffffffffffffe2393800000000000002656be7ffffffffffffe7cd148800000000000022b6c94,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080084ec016705494d0da 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x800000000023232b19dc7ffffffffb407c78750c8000000021374b91b8a0800000027652fabf5b357fffffaeb4f294e9a5c0800004d3d8180cc6984a7fffd3dec86942b285fd8000bfda0bfdc8bba461 0x7ffffffffffffffffffe80000000000000000010800000000000000000647fffffffffffffffeb3880000000000000011ae47ffffffffffffffd96c07fffffffffffff6ec78c80000000000006618f14,
    unpack 0x7fffffffffc2c8fc11e6800000000273f4abc37d7fffffffe9637d075e2280000000b7b31d390adc7ffffffb34d4558bed4980000018f7a35dd20d2d7fffffa3e13a572f4f89800000b6ec2bce49597b 0x800000000000000000067fffffffffffffffffae8000000000000000027e7ffffffffffffffffc2a7fffffffffffffff121e8000000000000012f13b7fffffffffffff018a678000000000000b639f11,
    unpack 0x800000000066e4a960dc7ffffffff990d550f203800000003343e974db7b800000004ec617ffd4f57fffffc3450e7fc8928c800005f5a27d37e7e3717fffb6dcf9eafa7fee728001700a5558e4d0a358 0x7fffffffffffffffffff800000000000000000137fffffffffffffffff09800000000000000005137fffffffffffffffc8a180000000000000087c977fffffffffffff88670b7ffffffffffffcd5fcf9,
    unpack 0x80000000004f0a801c9180000000165935bb99987ffffffea7d519e64ec18000000671273ea4335b80000047beadd51a17727ffff7e5299765cc59678000655583411c9df6e57ffdd8fb6e6c2fd0b01c 0x8000000000000000000b7fffffffffffffffffd27ffffffffffffffffc14800000000000000081337ffffffffffffff8d1e5800000000000001579618000000000000467a2577fffffffffffb370f1f4,
    unpack 0x7fffffffffb8a8f9d7bd7ffffffffcdd65c4e4eb8000000059f0c7aa8b667ffffffda695dcd0d8f77fffffe712ccb8d310a3800002dd3aba551e2bf37fffe0d199f9a9410a41800095dafa2471b14d61 0x7ffffffffffffffffff880000000000000000034800000000000000000827fffffffffffffffd6518000000000000002c47f7fffffffffffffe8e9817fffffffffffffb7056080000000000011645ee6,
    unpack 0x7fffffffffcbddf73da280000000027bb49326af7fffffffe3b6997315708000000134d934df284e7ffffff3ba808208f0d980000070465dab1e37327ffffca8115f88468f83800010fe13017fec158c 0x800000000000000000017fffffffffffffffffe38000000000000000011e7ffffffffffffffffa0d7fffffffffffffffd066800000000000000789257fffffffffffff74cb8380000000000007f94442,
    unpack 0x800000000057d6bece887ffffffffd873f72eb4f7fffffffe833a73d2f5a800000042f740b90fd9f7fffffb1a7f9cdece99e800003f85171fc90da887fffdb1b69d2dd406e198000cecbd30a64b4b9b2 0x800000000000000000007ffffffffffffffffff4800000000000000000a27fffffffffffffffffe57fffffffffffffff8a2180000000000000058dea8000000000000031bd707ffffffffffff56fc2ea,
    unpack 0x7fffffffff4b6fe67cdb80000000081a423634ac7fffffffe3f242b79d507ffffffd2cffb6ddb28080000043c715436d7cd57ffffc9e732cbbac622d80001c2c93fe3ff9c3ec7fff7f016337fbc7b682 0x800000000000000000018000000000000000003a7ffffffffffffffffbb080000000000000001af4800000000000000120097fffffffffffffe1cd1880000000000000bae9068000000000000ca367d6,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080055da9af11d1d8d71f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7fffffffff98bef101aa8000000001f96a43bd1c7ffffffff8e67a9484518000000015b3f658a21e7fffffffccdbdcc4a4a78000000056a74958bbd47fffffffa17799c7e6968000000031fb49c9d0aa 0x8000000000000000002a7ffffffffffffffffe76800000000000000004e1800000000000000077177ffffffffffffff583b380000000000000830e887ffffffffffffb4676c9800000000000229cdad5,
    unpack 0x800000000070fb9d28897ffffffff83249cef92b80000000394eca3c1ffb800000002703fc01fa937fffffeb285d87060d14800001430c4a4dd291257ffff27c43b25351fe04800044d3a2cb4a73a6fe 0x7ffffffffffffffffff8800000000000000000c77ffffffffffffffff72080000000000000002d708000000000000000abe47ffffffffffffff20828800000000000001a270d7ffffffffffffc630230,
    unpack 0x8000000002e509b3ddc98000000009b9adf465117ffffffe75fa77b2bcdc8000000a6835333707d880000015323f713e2c1f7ffffcd450a89e15799480001a799ecb268eef6e7fff8eb1d2148b2f5146 0x80000000000000000028800000000000000001c67fffffffffffffffd22d80000000000000026fae7fffffffffffffe7aaf4800000000000006e5bc580000000000007ad77f37fffffffffff4425c281,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080084ec016705494d0da 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7fffffffff81862000588000000009d879b9ba797fffffff75707943710c8000000624c14f0245d17fffffc5dfe46f00f177800001bd348d4aa6bd737ffff687f3c56ecdfcb180001a6f8d9db6d88af3 0x7ffffffffffffffffff2800000000000000000588000000000000000028b7fffffffffffffff9d728000000000000005b4bc7fffffffffffffc7efc48000000000000152791480000000000002ee745f,
    unpack 0x7fffffffffbd563a9d647ffffffffafec99311578000000087e0a3a5f7027ffffff9a0391625b72f800000210daaf08844258000020abcbef8b0e42c7fffcbd7fdb03cd0773280016db979cb11969b9d 0x800000000000000000027fffffffffffffffffd08000000000000000018a7ffffffffffffffffa097fffffffffffffffe657800000000000000a49a97ffffffffffffe9b81d180000000000017a868bb,
    unpack 0x80000000029cd7132f987fffffffed65118026637fffffff12a9f89c572a8000001633d2afcb03177fffff50fe53255bf2957ffffff5295514f136ba80003af2c933d8a43a3d7ffe1f042a28235c95b9 0x7ffffffffffffffffffa7fffffffffffffffff268000000000000000138f7fffffffffffffff3f447ffffffffffffffe6fbb800000000000009e94067ffffffffffff8e3abfc7fffffffffffebd0557b,
    unpack 0x7fffffffffb8a8f9d7bd7ffffffffcdd65c4e4eb8000000059f0c7aa8b667ffffffda695dcd0d8f77fffffe712ccb8d310a3800002dd3aba551e2bf37fffe0d199f9a9410a41800095dafa2471b14d61 0x7ffffffffffffffffff880000000000000000034800000000000000000827fffffffffffffffd6518000000000000002c47f7fffffffffffffe8e9817fffffffffffffb7056080000000000011645ee6,
    unpack 0x7fffffffffd9bff7d5248000000007259207505d7fffffff4c7115ab65f68000000a711f65b6fe4e7fffff960fbc89d997f58000030b9af62bd0f4c17ffff03e6a32c577864580002be6439075c20b36 0x7fffffffffffffffffdc8000000000000000004580000000000000000d697fffffffffffffff1c688000000000000007043a7fffffffffffffef08ec7fffffffffffff39c28080000000000006c7ef58,
    unpack 0x7fffffffff8f9186cb407ffffffffdc972c922fa800000008db3260669707ffffff8af08f419e2b780000005b985bbe840f2800005d93d3d9bdb5fb17fff9ad18b06df082a90800270de3e007e694bb0 0x8000000000000000000d7fffffffffffffffff628000000000000000028d80000000000000001eeb7ffffffffffffffddb2a800000000000000ec8d47fffffffffffff46621c800000000000131b2c06,
    unpack 0x800000000235b18f93017fffffffe2c347396e277fffffff9e7867232503800000157a75816b649b7fffff54c5fb882be1957ffffc08b40dcf06875c80007e4f73455ede49277ffc936cbf681839d8fa 0x800000000000000000127ffffffffffffffffc5380000000000000002fa57ffffffffffffffec7fc7ffffffffffffffc4d8180000000000000e723cd7ffffffffffff3cee28e8000000000002926164c,
    unpack 0x800000000045090e35587ffffffffba552fc82878000000036990e9b5f9c7ffffffd9bd78d9ede42800000187ef0ab68d36c7fffff1f86295c4db937800006afca260b4fb5a47fffde03e35ef3431e02 0x8000000000000000000d800000000000000000067ffffffffffffffff807800000000000000091b97ffffffffffffff983988000000000000033e4047fffffffffffff0abec47ffffffffffffd38859b,
    unpack 0x8000000000927b370aea7ffffffff1d5f100a7ef80000000bea6a74cede27ffffff9ed08c8d37c747ffffffffbc719bc2369800003c508e0b0de5caf7fffbb68a868e53201208002848a60f08b12eca3 0x800000000000000000077fffffffffffffffffa780000000000000000239800000000000000012007ffffffffffffffc9ff0800000000000003decc47ffffffffffffd6338cf800000000000086dd97a,
    unpack 0x80000000003b86ae72298000000013425344120f7ffffffe92de7674c4938000000dd71cb3d2ab867fffffc5df117cb5b3b37ffffde97c8ea251ab1180002f45ee6bcd26285d7ffe9c4c8ae6180ca301 0x800000000000000000117fffffffffffffffff527ffffffffffffffffef980000000000000007c0f7ffffffffffffffa66557ffffffffffffff006f4800000000000053e64e27fffffffffffbb91773a,
    unpack 0x80000000004609001cff7ffffffffa9d3a1e4f87800000003bceff2318997fffffff210df42d644e7fffffe3cc207f8cee8680000347e6aba88111047fffca31cc49e7e765b480022006379b5ebba39f 0x7ffffffffffffffffffb8000000000000000000f8000000000000000018d7fffffffffffffffe0fe8000000000000000f456800000000000000044587fffffffffffffc15d157ffffffffffffe15c7ec,
    unpack 0x7ffffffffda22ef8420f7fffffffe83d841ea54d8000000274354fe9a3b07fffffe8a72e25f8fd3d80000046aca8ce41b6a98000053f6b4f6c4236317fff9b714bc0c6b7c60880034c9800d92ccf11d1 0x7fffffffffffffffffa48000000000000000049b7ffffffffffffffff4fd7ffffffffffffffdea5d8000000000000021b41e7fffffffffffff702ebe7ffffffffffff51d07e7800000000000d3cfc76f,
    unpack 0x7fffffffffffc2093d2480000000000097e0609d7fffffffffff38c985fe80000000000123ae0d1a7ffffffffffe7f7e8ac2800000000001572081037fffffffffff3d64fb0a80000000000036e7fa58 0x7fffffffffffffffffc5800000000000000001897ffffffffffffffff67a800000000000000032217fffffffffffffff15d88000000000000003c5f07ffffffffffffff2405f800000000000002c1774,
    unpack 0x7fffffffff59666f80dd8000000002d24b49451c7ffffffff72400ddb4218000000018638337113e7fffffffcbb0f26d04978000000050e5449e08037fffffffaf26e3df745780000000274b261b3e2c 0x7ffffffffffffffffff9800000000000000003227fffffffffffffffbc8b8000000000000003c1f07fffffffffffffd6e83e800000000000016bf22c7ffffffffffff58d9952800000000000405c51cb,
    unpack 0x80000000011d914939047ffffffffb30ef6b97d8800000000efb6d6712187fffffffd704ad4e1d96800000005776c3cdb2127fffffff793965ddb78e80000000866c8ffe158e7fffffffbeb1950d29e8 0x7fffffffffffffffffc97ffffffffffffffffe75800000000000000053567ffffffffffffffa4eaa80000000000000436af97ffffffffffffd9691f180000000000011f0d6d57fffffffffff914a4f81,
    unpack 0x7ffffffffbcfd1b517f38000000016b6fcbcd7b37fffffffa55b0e2b891d800000012b55a1f34d0d7ffffffd0eaf3e33df70800000054ab7dff31b827ffffff9e8c43317b6b580000003614f6114dafe 0x7fffffffffffffffff60800000000000000000aa800000000000000019458000000000000000a0757fffffffffffffd2f784800000000000032c21fa7fffffffffffdb4a46d18000000000013c9f534b,
    unpack 0x7ffffffffe7f2f9d3fc0800000000874a750ca737fffffffdd48ee1872878000000074661b10b7887ffffffed83c0239b42480000002174e62e9094b7ffffffd957d214a7afd8000000157eafc75f98d 0x7fffffffffffffffffa77fffffffffffffffff7f800000000000000026657ffffffffffffffe97007fffffffffffffff66cd80000000000000b6d4377ffffffffffff4f912ec8000000000006adef919,
    unpack 0x7ffffffffcf086e1df4d800000000f5d46691d917fffffffc794cc28735680000000ae1e2b3206d07ffffffe6439834bd9f480000002b96962d54adc7ffffffd0a322d8d7500800000018de1bd61a55e 0x7fffffffffffffffffb47ffffffffffffffffda2800000000000000014aa800000000000000203407fffffffffffffc5815b8000000000000341cbc87fffffffffffdf569721800000000000fcec8476,
    unpack 0x80000000031d198340227fffffffef9b3093fd99800000003ee8da39441b7fffffff3815239200bc80000001e3ed6a76785e7ffffffcbbaa0c72d00e800000039cce96c11e757ffffffe12ece6cd1723 0x8000000000000000005c800000000000000005947fffffffffffffff9bcd80000000000000021ccb800000000000001475727ffffffffffffdbf54278000000000001bdc81cd7fffffffffff0f9a9cb9,
    unpack 0x7ffffffffc22fa141f318000000014cded4c6ffa7fffffffad78d0c49279800000010f9730beacf77ffffffd561c4ce9aca080000004c831fbe69ac17ffffffa80a020b8604b800000030c74573d0bbe 0x7fffffffffffffffff8b8000000000000000002d80000000000000001092800000000000000129517fffffffffffffd016bf800000000000031cce537fffffffffffdd27706b80000000000127412d64,
    unpack 0x7ffffffffe1edf7b302b8000000008ec8faca10b7fffffffe10fcf15ffed800000005b8e1018ddbf7fffffff2f12aa6f20188000000156795e8998707ffffffe96bff3ac4dd280000000b89c8b7bad72 0x800000000000000000017fffffffffffffffff0e7fffffffffffffffe5678000000000000003aa1c7fffffffffffffc3cfd580000000000002ae49b67fffffffffffe86ee6f0800000000000a68490da,
    unpack 0x7ffffffffb2ad670a8e8800000001a7c78961d1e7fffffff955efa8c07b08000000161f8c029cf7e7ffffffc81e97a208782800000064c43cb4aefc87ffffff8bcb610a341ea800000040936c4ff1e9a 0x7fffffffffffffffff1e8000000000000000012580000000000000002b507fffffffffffffffa7d97fffffffffffffd777758000000000000353962a7fffffffffffd76ac91a800000000001678808cb,
    unpack 0x8000000002976f43220c7ffffffff0e580a14ca2800000003ee16b8387e67fffffff2e3e5718a66e800000020e3360c250267ffffffc57c09bf569df800000042456161f9d497ffffffdbf3dd88f3b31 0x800000000000000000d48000000000000000075c7fffffffffffffff29d080000000000000095d967fffffffffffffc7484380000000000000271fe98000000000000ce355867fffffffffff5869c317,
    unpack 0x80000000020aed53de26800000002677279e583a7ffffffc2cc62523c567800000352df995ee87eb7ffffdda48c028203d3c8000101fd2949d19672e7fffb30f3e1c4e9160d08000ac3ee654ceef2afd 0x7fffffffffffffffffb8800000000000000002de7fffffffffffffffeac67fffffffffffffffe3a38000000000000013f4ac7ffffffffffffe1de2048000000000001cdcc3eb7ffffffffffee570080d,
    unpack 0x7ffffffff0ce757817328000000017321a51ea4b80000006052291be69447fffff99ad0ba444fbab800003fc729685e2fbca7fffe435598a59530e7480007f5aae8362a83e377ffee215ec30d08a89b1 0x7ffffffffffffffffe76800000000000000009dc80000000000000002ee47ffffffffffffff7e7c9800000000000006588127ffffffffffffe4ed3a27fffffffffffde5f87c3800000000003235eeb48,
    unpack 0x800000000784fde91bf67fffffffb76cedbc6aba80000000549b5d1b73088000001eca6dda3db1797ffffd32b55361511df380002e61cecf57c0bc357ffe23e61687e5153a1080085730440b44d3311c 0x7ffffffffffffffffff2800000000000000001297fffffffffffffffefde800000000000000085757ffffffffffffffa9999800000000000005529f980000000000000b54c5d7fffffffffff4e81d712,
    unpack 0x8000000000c5bc616cf17ffffffff19d4da5fabd8000000079b93504855a7fffffff4d71401985307fffffdfe4110d84e69c800002484032d35426607fffe6a533c26a9dce56800082486ac2eee91446 0x800000000000000000157fffffffffffffffffb77ffffffffffffffff86f80000000000000008e6f7ffffffffffffffb4494800000000000001ac5007fffffffffffff576d937ffffffffffffae72b3d,
    unpack 0x7ffffffffd95ac0baf6a8000000030f3fa7250757ffffffd806fa36c5e9680000019506c79da3c3d7fffff346d5ebd34fe03800004cf4c21817cafef7fffeccf4e891603f3bd8000253c4e8a8b02e9ee 0x7fffffffffffffffffc1800000000000000001c4800000000000000004547ffffffffffffffe8f9a800000000000001a2ab67ffffffffffffec94716800000000000093612237ffffffffffffb187199,
    unpack 0x8000000008b9740760117fffffffd2bf715cd6707ffffffe081f2a0c4a3f800000427390c02d94b27ffffc036f8354349188800026ca2e25ad5815847fff1ef3ae537627a613800251b96049607036da 0x8000000000000000000f7fffffffffffffffffd07ffffffffffffffff0338000000000000001be067fffffffffffffe82c25800000000000004a32cd8000000000000febca037ffffffffffe83d7b17d,
    unpack 0x7ffffffff2b23153687d800000008cae062222227ffffffda9a85234e7337fffffdc9bf28fe088b7800003a96ee918afb92e7fffd5568f5ac9051207800110c0f604325e500b7ffcfee3a4d5bdaa6f7f 0x7ffffffffffffffffff18000000000000000004180000000000000000b4c7ffffffffffffffe049c8000000000000029a3277ffffffffffffe38185180000000000000795e338000000000015db192d6,
    unpack 0x800000000779ed9a387f7fffffffb896cc291cec800000004550e3640e8a8000001f2017ba5d3a647ffffd33978ae78af13a80002e4282f5259bfef17ffe251d5720ebe020b68008512902d25347e0e5 0x7fffffffffffffffffea800000000000000001787fffffffffffffffef7f800000000000000068527ffffffffffffffc2b85800000000000004b2f1780000000000000cfa4407fffffffffff4edb15d8,
    unpack 0x8000000004c4c0a40456800000000ac5a65976ae7ffffffc29501a4199ad80000044ba5bc4a6954d7ffffce29db4f57c84ea800018da95110ae7000c7fff83989d105236957f80012610e7cc2913007d 0x800000000000000000018000000000000000007e7fffffffffffffffecf2800000000000000139f77ffffffffffffff92e9b7fffffffffffff50625680000000000015b7a9eb7ffffffffffec1d1af78,
    unpack 0x80000000079ac4c59d497fffffffb506a2a0592c80000000749a65e525058000001e1538695da8357ffffd31007585f1e8af80002ea1624eb7fb9b9b7ffe216ab59b1c73dcf88008638da8a6f6cb9bf0 0x80000000000000000002800000000000000000a67fffffffffffffffef698000000000000000c6b87ffffffffffffff7800d8000000000000066ec458000000000000091a30f7fffffffffff4dbb3962,
    unpack 0x7fffffffffa5eae5c940800000003c10ac9e4bda7ffffffbdd28910391e58000002d4dac35c418977ffffe9819f383bfadbb8000082d9528c539844e7fffe0332dd61f080f3480003dc8becc0023d7b3 0x800000000000000000257fffffffffffffffffab7ffffffffffffffff2278000000000000000b22380000000000000048a497ffffffffffffee4521c800000000000135695727fffffffffff568f9555,
    unpack 0x800000000a053bc005f57fffffff8fffb4d27954800000027c90ccc0d0af8000000d9702b66e3f797ffffdcc299dba24e01c80001ca652159bc7d1407fff3d093a5cc8075b8480023cc6430978c1ca15 0x800000000000000000347ffffffffffffffffee17ffffffffffffffff1e180000000000000024dc67fffffffffffffd4e5bf80000000000001d3cbba7ffffffffffffbc356ea7fffffffffff0cb7a526,
    unpack 0x7ffffffff7744a3b432680000000e7a8635b54517ffffff52a97b1eaa418800000446a6beb5977328000003012702e25ce097fffea4293ead01159dd8000c3590179d7ee65237ffd79da8430b23f2efa 0x8000000000000000007d800000000000000002e07fffffffffffffff8e9b8000000000000004243a8000000000000014e0777ffffffffffffb9fa0d88000000000003bd716a07ffffffffffeda84d201,
    unpack 0x80000000080016427d127fffffffd66a3d6b57737ffffffe298df65aebc080000039ddd256a56dd97ffffc7d1f79ea699be78000271f2f8e9b83fa487ffee11c8bebcb96f2378003ede758a6d423586f 0x80000000000000000010800000000000000000387fffffffffffffffe8af8000000000000001b34d7fffffffffffffeee6b08000000000000004c6a98000000000000efd6a2e7ffffffffffeadc095bf,
    unpack 0x7ffffffff9b7cfe90c25800000002b28ea77888480000000617503e2599e7fffffe4933f205c52c8800001b1703b55d429e67fffef253d6316c5a9188000696a6438ee2348847ffec4544e9104579b52 0x7fffffffffffffffffe1800000000000000000dd80000000000000000ae27ffffffffffffffe702a80000000000000160c467fffffffffffff8c3e4e7ffffffffffff7c861c7800000000000f3a23806,
    unpack 0x8000000005df6f6b875b7fffffffe672f564de177ffffffe243df09de78c80000032eb3fff50bafc7ffffcf15cecd97af221800022c4ea52c927d3887ffefa35471626c468a48003a9dfa3b6612f2ea2 0x80000000000000000001800000000000000000a67fffffffffffffffedd98000000000000000fff37ffffffffffffff8274e7fffffffffffffd5c8dc8000000000000c2f09037fffffffffff000619da,
    unpack 0x800000000cf548fe8c4f7fffffffac4244a2d7d77ffffffe64af3a9657e180000048202d3a2558ce7ffffb8c84e5f94c89ef80002fea5391c708c3417ffeaf4aac2ffa78750f800473fc970e229fbb82 0x800000000000000000397ffffffffffffffffe707fffffffffffffffeefa8000000000000002a4cc7fffffffffffffd7bf6f80000000000000f9c3078000000000000e4a3a277ffffffffffe1bbf7b48,
    unpack 0x7fffffffffd6e5bd628d800000000347f8bc6c607fffffffd8a85c6416b280000001523874c260357ffffff7726b600b9629800000295d56e16e4a967fffff76835b26e69973800000ed54a4ea30244a 0x800000000000000000078000000000000000000d7ffffffffffffffffb9c80000000000000003c5e7ffffffffffffffe73f97fffffffffffffffb9b0800000000000005a89cf7fffffffffffffa806b7,
    unpack 0x800000000053c36cda717ffffffffaf91255d3337fffffffec4508dc3e6580000005151f2f034eb57fffffb471edddf89e55800002c74d2d984260fb7fffedc5686ef84de6cc80003fafd23762328cc9 0x7ffffffffffffffffffe7fffffffffffffffffa9800000000000000007c97fffffffffffffffae09800000000000000084e78000000000000028f1097ffffffffffffd641f738000000000000c794ff4,
    unpack 0x7ffffffffffa66c915cc80000000058cb1579e807fffffff9032d9c1a7e1800000052bb2f6e9bd9c7fffffd56a60ffeafab6800000f9016e914d946d7ffffc40bf2ebd624a648000073e052131707b79 0x800000000000000000037fffffffffffffffff6f8000000000000000064a7ffffffffffffffff0707ffffffffffffffe3526800000000000001566aa800000000000000d27a17ffffffffffff7fa7055,
    unpack 0x7fffffffffe3abd640297ffffffffeb43130fef480000000111204671b3e8000000036b8ba1843727ffffff4cec38a31cc5a8000007bee332925443f7ffffcfa6422a3f3acec800009e205d293b667f2 0x7ffffffffffffffffff780000000000000000007800000000000000004127fffffffffffffffb9ba80000000000000024bf57ffffffffffffffeeeda7ffffffffffffefc864f8000000000000dcf068b,
    unpack 0x7fffffffffd721e5a98d800000000142badc004a7ffffffff7d399dd1a84800000002d5e77698e437fffffff349da25f624380000002b99a2194a0197ffffff9918361114e5e80000007e3e678b29019 0x800000000000000000047fffffffffffffffffe67fffffffffffffffffa4800000000000000013a97ffffffffffffffea10c8000000000000012bf0b7fffffffffffff23124880000000000008f76d8a,
    unpack 0x800000000042f5cfdc8a8000000003bbda5ede287fffffff89127dd72e22800000065f9187d6f3a77fffffc5e6b44bb967b280000174a024fde63afa7ffff9e378d093470b6380000cb2d34d4919176e 0x800000000000000000067fffffffffffffffff6f8000000000000000050b800000000000000006bb7ffffffffffffffd32bb800000000000001b6e8780000000000000584ae97fffffffffffed6b2084,
    unpack 0x7ffffffffee028e994748000000002a9c494e536800000007128d9007a247ffffff80679e575ef958000004ebf1ad6c2520e7ffffdf645844de23645800008c3d692cf440d817fffed3a1186aa2b3728 0x7ffffffffffffffffff5800000000000000001677ffffffffffffffff1d3800000000000000000528000000000000006f77f7fffffffffffffb199c77fffffffffffffc1f4fc8000000000002eee67fb,
    unpack 0x800000000049184d4bb88000000000832ae0828c7fffffffc3f9a4dbc2bc80000003a5ed5bbe56507fffffde36f859686b14800000d1f798d10121f37ffffcb9da173ff6fb288000067efd0a01a4d080 0x7ffffffffffffffffffe7fffffffffffffffff3d80000000000000000bc37fffffffffffffffb9b97ffffffffffffffeb1dd800000000000002400217fffffffffffff60aab97ffffffffffff5fe77f9,
    unpack 0x7fffffffffdb62b3e83580000000063a0bf3bf8d7fffffff90d65a04d7d38000000507714808c60d7fffffd65123c0153475800000fa10327798f3897ffffc089c95a4d0648680000863b193573a1945 0x7ffffffffffffffffffe7fffffffffffffffffb6800000000000000004db7fffffffffffffffe0367fffffffffffffffe19d80000000000000056577800000000000002c44fe7ffffffffffffc786f48,
    unpack 0x7fffffffffd1d97a29007ffffffffd38582d573c800000004cb8a72a310b7ffffffc3cf7a527dabd8000001f690bf6a2f9cc7fffff48741b00b4fe96800002c3cd0471ce32e77ffffa8f6091c105eb54 0x800000000000000000058000000000000000001d7ffffffffffffffffce38000000000000000125980000000000000002751800000000000000481e37ffffffffffffee6dfd5800000000000117459ba,
    unpack 0x80000000314fe718c4f47fffffff4d402486f2dc7ffffff5ff586ac43ccf800000c2b0fb002696797ffff8af38df0a893f0280002fd9e9fd0763a2647fff2d3250dbc5358c038001da9b7fe13e255f19 0x800000000000000008cc7fffffffffffffff9349800000000000000195b6800000000000002088697ffffffffffffd8f67a58000000000001184b0138000000000002561ac4c7ffffffffff706da1821,
    unpack 0x7ffffffffc75edf175068000000176226c619ae37ffffff1faf215f8b9d87fffffefb775079730718000068a4d0b0c6572877fffa7349d817b77773b80030e4ff0d57dad13bf7ff229152cc43229f63f 0x7fffffffffffffffffda7fffffffffffffffffa97fffffffffffffffaafe800000000000000a4aee7fffffffffffff881b8a7fffffffffffff26d8ff8000000000006637b8887ffffffffffb543b4584,
    unpack 0x8000000005967c2857a57fffffffff8504cfbe207ffffffdb948aba314d48000001389c1ba1a62d980000007c11b314453fb7ffffad6001c64f5037480003044e430b0f203af7fff29c1718e58cf67ec 0x800000000000000000747ffffffffffffffff8ff8000000000000000260e8000000000000001db857fffffffffffffcbb3ec8000000000000219feac7ffffffffffffe3a14da7fffffffffff0b090b66,
    unpack 0x7fffffffe26683852d348000000138c177bfbeff7ffffffebcf79b244a5d7fffff845bd9b6806cf580000793735c3739b2527fffbc7d53144fa622e380017479c419cf7c241c7ffc26f9de8e97dfd28a 0x8000000000000000002c800000000000000009767ffffffffffffffef8ab8000000000000009a9fb800000000000002e12397ffffffffffff7127e11800000000000584f8a8f800000000000dcffe6e9,
    unpack 0x800000002151dbbc0c107ffffffe00ec86b319328000000a63e07580f45d8000004410e439f00dae7ffff8c475e7815a9aa880004af187c97285b82a7ffe3c899d307ffc36598004fc1f47a72146cbaf 0x7ffffffffffffffffee6800000000000000001ea80000000000000012eef7fffffffffffffed321c8000000000000020540f8000000000000afe0f767fffffffffff5f959d5880000000000183c5095b,
    unpack 0x7ffffffffbb3b8a995a5800000017ce70974ac327ffffff200a0a20dd4637fffffedc4f19dd3949a800006944bd62d6a34777fffa763c03ea4a86c2c80030b71b57f792e92347ff234f743de65ee76b6 0x7fffffffffffffffffc8800000000000000001ff7fffffffffffffff933d800000000000000a87ea7fffffffffffff8f07c67ffffffffffffeabc71c80000000000069e5d1cf7ffffffffffb57367b47,
    unpack 0x7fffffffe9937b70dc95800000007a94d7f7d79480000004bfc37a1405fd7fffff80cd62b974be3e800005b5cdb4b46f913a7fffd54612fcc42122ab8000cdb93c9ed779e8e67ffe1850b8a08f22167d 0x7fffffffffffffffff5d800000000000000010f67fffffffffffffff41ae800000000000000080e3800000000000006f9a537ffffffffffff9b8b68a800000000000120553d7800000000002a6de77a6,
    unpack 0x7ffffffffe1913b86ffb800000016801d6d6ffcd7ffffff1eb8e42de25937ffffff3ebe8005a92d880000674924047fa441c7fffa6d79a3162b5df7f8003142990a4e617cf3f7ff210c643c12dbf7fa3 0x8000000000000000000e7ffffffffffffffffb007fffffffffffffffd414800000000000000a1cc97fffffffffffff78736d80000000000000211bd78000000000005f18e6dd7ffffffffffb48f00496,
    unpack 0x7ffffffff983411cf3f57fffffffbf59f2ffcda980000006f182197b1b2b7fffffaf14f225a11bb680000279c2ecf6dea9107ffff21a3ad172df2354800034b23b52459c5a4e7fff997b94a02a2e0a03 0x7ffffffffffffffffde980000000000000001b017fffffffffffffffae4b7ffffffffffffff7f08380000000000000772f037ffffffffffffea1587f7fffffffffffd89515b28000000000027cc733ed,
    unpack 0x7fffffffebe401802b1c8000000182e5cb7f09947ffffff5fc6b4f3adf257fffffeb0dd927e0b00080000470c4384bd23f247fffcd22ed4451bf5bc28001439ad06d9bbb13687ffc499a24b29c32ec72 0x800000000000000001507ffffffffffffffffc457fffffffffffffff0323800000000000001166387fffffffffffffbb5bb97ffffffffffff89d5f09800000000000858d5f0c7ffffffffffda8deb825,
    unpack 0x8000000004b30f0888887ffffffdb98e9f0c92cf8000001a1fa34eff61fa7fffff7f1ad4c6e715a47ffffef01c23fa47b05980002807cbfcff4b3c6b7ffebb0b7da6c4e4d6188004304c9f6e01dac866 0x7ffffffffffffffff898800000000000000031058000000000000001cee37fffffffffffffcbe2b4800000000000019c082080000000000006efade27ffffffffffee33e03d8800000000009e620b5d6,
    unpack 0x7fffffffee20d2a8a6738000000118736845fb067ffffffbf1e56107aca57fffffa69563e588613e800006e8f500adb510c47fffb9970a63237001ee8001da82aa2e7e93cd8f7ff97b279d877cd8b876 0x7fffffffffffffffffdf800000000000000000837fffffffffffffffa98d800000000000000615f27fffffffffffffee753d7ffffffffffffc23a035800000000000413aa3327fffffffffff6326f017,
    unpack 0x800000000e3e2a5f08127fffffff5ecb7d698aa280000001b49e25dfe6738000002ea683b1e5dd207ffffcc8adf3657ed79480001dc6144c8991c8407fff50e54e03723c3f7d80020bf797edc0462fc0 0x800000000000000000517ffffffffffffffffda280000000000000002c907ffffffffffffffeebea7fffffffffffffde632a8000000000000370edf87fffffffffffe22888ed7fffffffffff5e041514,
    unpack 0x7ffffffff2d20687c8bd80000000e756e58aa9887ffffffc7a46dcb51bb37fffffb30582b1545afd8000060e34e39ad4138d7fffc13a77ce29965f6b8001b0b096b4a719ab347ff9ec2ac81cd9afa33d 0x7fffffffffffffffffff800000000000000000007fffffffffffffffaf26800000000000000644f77fffffffffffffdf14757ffffffffffffd3f4a2580000000000039da9a8e7fffffffffff14611584,
    unpack 0x7fffffffe35d868906fb800000018b3bae82f0907ffffffa996686382e2f7fffff8cfe786c1b6563800008aba479e837c8657fffaa2c0893a61ffbb480022d8b8331423a27f37ff89c648ca73d11d6f3 0x7fffffffffffffffff298000000000000000075b7fffffffffffffff6f5280000000000000060a53800000000000001f57d77ffffffffffff8a89cbf8000000000005a668aac7ffffffffffff29bb078,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080b54f934038c23e486a 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffc295748f9238000000004bb7d0c1821800000042895890667807fffffaae47c679b0bec800000ad1fa5c8871a75800066643014caddfde47ff7f7142146df2ee51a8035fd8e34e859faa7ed 0x7ffffffffffffffffff28000000000000000009f7ffffffffffffffffdf67fffffffffffffffb19880000000000000087b587fffffffffffff92ab567fffffffffffffe2e8c580000000000073452714,
    unpack 0x8000000007c68da9b6107fffffffa43e36824e107ffffffa9260cf982993800000d253196f1f942d7ffff6b1542bdedbaab07fffe2f452bb639714938007d9f2de4230dfbe3c7fbd47ecf6c45802974e 0x7fffffffffffffffffdb800000000000000004cc7fffffffffffffffd2cc7fffffffffffffff7cde800000000000001e57177fffffffffffff24817a7ffffffffffffa90fdfa7ffffffffffffa1f0a0f,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080b54523f55f3c11d657 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000000d57ecf572b7fffffffaac1258a6ff68000000568a0009f47a57ffffff3f9b38665466c7ffffb0b565ac533cd75800078e573b935bdab097ffa6d5c8cb009668c6b801cc96f40dca6d094ee 0x7fffffffffffffffffe3800000000000000000f6800000000000000003f07fffffffffffffff2399800000000000000a82637ffffffffffffffa79637ffffffffffff8364c5a80000000000073fd30ea,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080b54523f55f3c11d657 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffff75bfd56f5be800000005035da4a943f80000003f85cda9475b07fffff628051d4d8d2a2800007b7988f5c14eee580000874bd175e6748627ffa29a1a026451fe61180355cd48120895e1366 0x800000000000000000267ffffffffffffffffcb1800000000000000012c98000000000000000d5d57ffffffffffffff1d8b17fffffffffffffd69715800000000000072ae99c80000000000065eda264,
    unpack 0x80000000223d89c7ac7c7ffffffe0445344bab5f80000001d413a05f767d8000016033b55920aa297fffe950126b7f3157e380008803654dc24574218003414668c689635a607fc7d1d4695f5db0add6 0x7fffffffffffffffff387ffffffffffffffff50c800000000000000106037ffffffffffffff7d9657fffffffffffffe0e55680000000000006a345a87fffffffffffaeca3d597fffffffffffe9a65d20,
    unpack 0x7ffffffffe97c022d51780000000005a29fba59380000001e780c30620e47fffffd8e80ec4af62ed8000008e110064adb09980002c5402410ce18aed7ffa87054a933e0b54c88068832f61f1bcd220f1 0x7ffffffffffffffffffe8000000000000000002d7ffffffffffffffffdfd7fffffffffffffffface8000000000000002692e7fffffffffffffd9443e80000000000000270e3c80000000000027449c44,
    unpack 0x800000000301dd176c5e7fffffffe3e49883b2b87ffffffe9eac319037fb80000038a7d96025c96c7ffffd3b6114cd1870a68000005f1b8f2cde99588001f543649983b78db77fe49c1e16d6f0d27534 0x7fffffffffffffffffff80000000000000000010800000000000000000547ffffffffffffffff8897ffffffffffffffe2e81800000000000003a1a1d7ffffffffffffe4f6c5f7fffffffffffce5e7a01,
    unpack 0x7ffffffffffb5fd17c6c7fffffffeb4343b07af2800000022d7e48f027587fffffe57e756f603c547fffff9c12714e94c76a800030c6e4f73c9df7d07ffad5a3673cb4e034798064098e67201decd304 0x800000000000000000017fffffffffffffffffef800000000000000000a27ffffffffffffffffb5a7fffffffffffffffcc4d8000000000000010c3807ffffffffffffe27b88b8000000000001b4279cb,
    unpack 0x7ffffffffc50307a7da1800000002f59a514a6ce80000001230cf2a11e607fffffbfa016945f5f9480000275be2d78a595c3800023917a4b4fc626a77ff9ebefc9c1583b94b7807155922ec1cc5d3944 0x800000000000000000027fffffffffffffffff4a8000000000000000050a800000000000000035777ffffffffffffffd85b77fffffffffffffbcb5e180000000000005d1d3f08000000000000b5cd851,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080280d0f37509baeaf05 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000000484e65beeb7fffffffec38f9ab32ad800000014f87001171277ffffffcfabbd27a99727ffffec9dd511cd1951480001c6970b41523874b7ffec39d9bc3186750cf8005fc1baf750bac3f68 0x800000000000000000037ffffffffffffffffff57ffffffffffffffffe20800000000000000022a37fffffffffffffff4a997ffffffffffffffba8227fffffffffffffc51e318000000000000ac4be6c,
    unpack 0x80000000004539fc70607fffffffef248986532d8000000137025a2a5ee57ffffff5c6bdc50ab2f17fffff62be29d623293780001b5d016d029ac3857ffe76a161eb6f8839b7800879211ac0a5f61774 0x800000000000000000027ffffffffffffffffffb7fffffffffffffffff5b800000000000000001fa8000000000000000380e800000000000000abd2d7ffffffffffffe4762ce800000000000144a41ef,
    unpack 0x8000000002ebb943a3de8000000018ecf96b649b7ffffffbf722c7ad1c80800000310f9b1fd01f227fffff77b315b14079d77fffe7494b4f33ad8a9d8001d71ab9a563a5194d7ff44a9f88dec2ed7d29 0x8000000000000000000f7fffffffffffffffff0a800000000000000006b480000000000000003e4a7ffffffffffffff5e8748000000000000073b7de800000000000028d13017fffffffffff6b4324ff,
    unpack 0x7ffffffffed4ecc16d567ffffffff3889a25650d800000023d33168bd0d27fffffe50f7872f2d44e80000002d90f04c7bba580001144bdd286d433ed7fff0661d3c4273304dc8005546912fb3edfb997 0x7ffffffffffffffffff4800000000000000000887ffffffffffffffffe087fffffffffffffffe1318000000000000002e0887fffffffffffffdde5e47fffffffffffffa829a48000000000002f19346a,
    unpack 0x80000000004a3394ee4d7fffffffef5e51790de4800000011cc02e42d23a7ffffffb6f33b6ae65cb7fffff1cf91e961e7760800018aa8ab847342ab57ffeb30eb585e135f7f58008f5428e076b883a2f 0x7fffffffffffffffffff80000000000000000005800000000000000000217ffffffffffffffff7ec800000000000000048b2800000000000000835b37ffffffffffffed06e338000000000000db6e780,
    unpack 0x80000000009b4d27ed6c800000000b00d9966fce7ffffffe7d8c7d43a768800000131a8c85143b7a7fffffd88bd61b2db6147ffff58eb3148587cc408000b2e256a0cbe138047ffb674a4cc2399f6d88 0x800000000000000000017fffffffffffffffffe08000000000000000007f800000000000000013127ffffffffffffffe5b3e8000000000000005e8d980000000000001a87fff7fffffffffffd737ec89,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080280d0f37509baeaf05 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x7ffffffffcddd8f9390e8000000017fb034881988000000124c24a5aa4057fffffd78876f8f0069e800001c58b0a9ff1e1638000041028b3d3ececce7ffea9abf73c3e7b1f7e800b21eb1e72a5c87af4 0x7ffffffffffffffffff9800000000000000000787ffffffffffffffffbae7ffffffffffffffff2b080000000000000057eed7fffffffffffff984281800000000000023c39348000000000003efe8378,
    unpack 0x8000000004d238921b797fffffff93c24f32d77a80000000c811f881c8c780000054d01c6e5da8047ffffa6f3faa8fcbb0b980001dd2a4b3b976f50d8000e99be9e7c80a56f07ff324462ed78bb5a055 0x7ffffffffffffffffffd8000000000000000027e7fffffffffffffffdcbe8000000000000000502c800000000000001037057fffffffffffff597bc47ffffffffffffb225f04800000000000411e57c4,
    unpack 0x7ffffffffed4ecc16d567ffffffff3889a25650d800000023d33168bd0d27fffffe50f7872f2d44e80000002d90f04c7bba580001144bdd286d433ed7fff0661d3c4273304dc8005546912fb3edfb997 0x7ffffffffffffffffff4800000000000000000887ffffffffffffffffe087fffffffffffffffe1318000000000000002e0887fffffffffffffdde5e47fffffffffffffa829a48000000000002f19346a,
    unpack 0x7ffffffffba0ac42f5d9800000003dbc52f1f60e80000000607f2a32dba47fffffcfb6b47f6345d2800001d9d3671c71427580001133c9b4699dde177ffdb494a4059266d2e480116e94d8a77c599076 0x8000000000000000000d7ffffffffffffffffe7b800000000000000006dc800000000000000096c47ffffffffffffff915be7fffffffffffffa139058000000000000a345d0e7fffffffffffef1f1fa1,
    unpack 0x8000000004c6c63ec6bf7fffffff454d8078392d80000004e117e91a06fd800000550db5f93bf8cd7ffff918279758a623bb80001b99c83b64398b608001f272494b72b112847feac12bf2c690b05a23 0x7fffffffffffffffff707ffffffffffffffffcfe80000000000000005d407ffffffffffffffd2820800000000000000283fe80000000000000de2dcf7fffffffffffead380bb800000000000e4373b5d,
    unpack 0x8000000005949f23feae7fffffffaa7ae4a424a380000000b625486daa0b8000003df7abcb9702017ffffb5d7504fa93e59f8000216f5b74b798fd3980005645f0e563d832cf7ff520f799827301a98b 0x7ffffffffffffffffff87ffffffffffffffffff0800000000000000006887fffffffffffffffb1657ffffffffffffffda5b58000000000000089d80a7ffffffffffff90741507fffffffffffd8e83004,
    unpack 0x7ffffffffe9796f865de7ffffffff21cb613a54580000002e892d3e227a57fffffcd2e4255a6f6e78000018104bc9400cbf080000c733452f7abdf2b7ffdfc3d32869a21399180195bbdecb92ce5b822 0x7ffffffffffffffffffd80000000000000000024800000000000000000387fffffffffffffffd81c80000000000000028fa37ffffffffffffffe90897ffffffffffffcbf542a8000000000004c70a086,
    unpack 0x7ffffffff9bedf9a9ab3800000007fc271c585ea7ffffffdd7025b0a31d27fffffb99e86275274f68000057041fc4459e3977fffe612ad690db972ab7ffe23939243118de0e9801f6a6f33bc646877f0 0x800000000000000000237fffffffffffffffffd97fffffffffffffffeca1800000000000000133c97ffffffffffffffc728e7fffffffffffff2c57a880000000000010d74d657fffffffffffc0a5e2f1,
    unpack 0x7ffffffffbeda1395f887fffffff8d038710238a8000000b20e2616d664a7fffffc11262c0c1303e7ffff998bdc3bf97bdf680009cb5fb4ebae875fc7ffa333908a874f46fa9801603a15dafa64fc391 0x7fffffffffffffffffdb800000000000000001698000000000000000023b7ffffffffffffffe89e3800000000000001a59717fffffffffffff7ace9d7ffffffffffff0b0cafe800000000001708813c0,
    unpack 0x800000000f7e036d99c180000000272bdf0b1d3e7fffffeefd61ea518cf2800000eaddcf13909e0c7ffffe642f583ef5db967fff90326fabba93c9c28005c09ecfe92122ac787fe6cf9a3c3afd937c4d 0x7fffffffffffffffffbe8000000000000000021b80000000000000000c627fffffffffffffff0e157ffffffffffffff28c188000000000000168f5a9800000000000056a2bb07ffffffffffdc08fe894,
    unpack 0x7ffffffffd11ee1149977ffffffff88d3c346a01800000043b595770693e7fffffb1426ed0b108f08000004dd3539fcc3297800067a1fd9cba0a41777ff81565d2ecea53a6eb8034bb7162bde5db0a16 0x7ffffffffffffffffff58000000000000000005f800000000000000000597fffffffffffffffb0228000000000000006ba347fffffffffffffbb2f6d7ffffffffffffe333e228000000000006dd2625d,
    unpack 0x80000000075ff35adf5e7fffffff4e62367a6ce280000005822e8ef141508000003da84847dd6f7d7ffff6c61e43fc25742f80007f0568f9f292fa507ffc6045a9ea47934662800ba767d25fb20bcc1c 0x7fffffffffffffffffd38000000000000000000880000000000000001e617ffffffffffffffe1882800000000000000737e48000000000000107f90c7fffffffffffea807e468000000000005f0be2f4,
    unpack 0x7ffffffffa7445df1f23800000001dd9e064f8ff80000003f598a81e81827fffff9e6d2ad8d5fd718000016b572e7c51e7e8800063d80861b77235a87ff7bc26843ef56f27dc8038743f417fc01867c8 0x7ffffffffffffffffff3800000000000000000ab7ffffffffffffffffabd7fffffffffffffffe071800000000000000931f87fffffffffffff4d6af280000000000003f1241c800000000000725fae03,
    unpack 0x80000000396f3a0da9107ffffffede330964cb917fffffe8c9cec7e3720b8000020d84d2905243ed7fffef69e7ce461c85547ffffaabe9d67c74417180046da07f513112cac77fe697df5d6929f36ebf 0x800000000000000000817fffffffffffffffe2c680000000000000014b1b7fffffffffffffff41697fffffffffffff3f81ad8000000000000b2a74e77fffffffffffe17426287ffffffffff9cb874c8b,
    unpack 0x80000000020309e4d6097fffffffd6daf404c1ce800000014f4006656b518000000d457d61542c117ffffddad93662e6d69980001e2f28c0f759dcd47fff22b4e3b9c413d3948002c1bd52a067035ddd 0x800000000000000000057fffffffffffffffffff7ffffffffffffffffe1580000000000000001f847ffffffffffffffdb5c3800000000000003036737ffffffffffffda8099c7ffffffffffff6e550b5,
    unpack 0x7fffffffff8fe07e03b37ffffffffa8447ece5db8000000102f3fc6c443d7ffffff3f19bdbfe41b87ffffff8cf9e74c0228d8000081f580633b453717fff9230e617e0e95cb2800235fb78e90cc2bad6 0x800000000000000000027fffffffffffffffffeb7ffffffffffffffffed4800000000000000025ed7ffffffffffffffec1c47ffffffffffffff782ed800000000000009b51ad8000000000000ab3b968,
    unpack 0x8000000001ed570a0b827fffffffd82a369db31c80000001261c298ef4948000000f8eb2e53b43567ffffdda02a857df530f80001cd2ffb4b1bc83387fff3226fa62fc5263bc8002879ac406c964a6ab 0x80000000000000000002800000000000000000167ffffffffffffffffe3080000000000000000f5d7ffffffffffffffeec028000000000000023d08e7ffffffffffffdbe95eb7ffffffffffffac71ca8,
    unpack 0x7fffffffff09d086b1a4800000003db4e5837f8e7ffffffc7ed91cad37698000000ea0d903442adf800001417a1976f054a27fffe63505593ff8a8098000d66ae1d16a9fd5497ffd1e4fa23e8094bee8 0x800000000000000000127fffffffffffffffff7b7ffffffffffffffffb4980000000000000009d1a7ffffffffffffffade5b7fffffffffffffc55f0e80000000000008bfd1827fffffffffffa0f6301e,
    unpack 0x800000000185c5d627fe7fffffffb6bdf6c876798000000401219fe390297fffffef8ed1be6712c77ffffe87ba897a15b51e80001e6854fbbf730e517fff01245e91d2bf5fd180036f4dbd65407504ed 0x7fffffffffffffffffee80000000000000000051800000000000000008077fffffffffffffff4bfa80000000000000041be5800000000000006177277ffffffffffff5593719800000000000627dcc84,
    unpack 0x800000000090a3104f3e8000000003410880c6417fffffff58356d5de213800000097c883053933e7fffffc5a84864c8ab747ffffcfb4a4c0dd330f88000530afa854f319c937ffdb9763a09efb04a87 0x7ffffffffffffffffffd8000000000000000000f8000000000000000008d7ffffffffffffffffb937fffffffffffffff3859800000000000000b35d380000000000000beeb307fffffffffffe353d714,
    unpack 0x7fffffffe02ba45d27ce80000000d1cc2336cf0e8000000d45271ace971b7ffffec50a8295e88c50800007043ef5ebd4677a800053dfe8529c7bc6117ff9d716136d033217a9801e6e96781be72ce805 0x800000000000000000b87ffffffffffffffff4798000000000000000175080000000000000041a457fffffffffffffed416e7ffffffffffffcf7c90c8000000000002130fb8380000000000229a49be9,
    unpack 0x8000000008558ae16f387fffffffc0041c9ea5ce7ffffff92ec689e033fc800000ccd8226e17e5417ffff7b0cf655f6128057fffdb393d27f2f1ad038007d050604a2dd1b4577fbebe2bebd396e790a9 0x7fffffffffffffffffd4800000000000000003967fffffffffffffffe93a7fffffffffffffff05e2800000000000001684357fffffffffffffbc40b27ffffffffffff9aeefe67fffffffffffb34204ee,
    unpack 0x7fffffffff1c873ae8ea80000000e5247bccd1647ffffff0c7f87405519980000059e9ed0695025a800003ed617dc480ce327fff992683c9ab424efe80039fda7146ad2775407ff2df015fb6194ce7d8 0x800000000000000000047fffffffffffffffff317ffffffffffffffffd3d8000000000000001460e7ffffffffffffff0312b7fffffffffffff4f75aa800000000000220cd47e7ffffffffffe38d0da79,
    unpack 0x80000000076173b991a37fffffff6b0b3b9ce79c7ffffffd470e380bd4cb800000ddacf3cc75c3587ffff4b4c9afdf3f42f37ffff24e71c7d5f662258007ec60a87bf95fbe0e7fba69ec5eba5fab9e47 0x7fffffffffffffffffdb800000000000000004e87fffffffffffffffc7b880000000000000000c6a8000000000000022abe47ffffffffffffe8eb7967ffffffffffffab5f0118000000000006667058d,
    unpack 0x800000002204b33a288a7fffffff1d4a914641c77ffffff1890554fb392380000171800f0b5923047ffff53d687566c0059f7fffd2136e1053b1354f80054a0b49d12d2e88b87fe3eba3726397a3757c 0x7fffffffffffffffff53800000000000000009767fffffffffffffffede47ffffffffffffffcf3a48000000000000008ed6c80000000000002a7c4f07fffffffffffe989a1d17ffffffffffd62a6e32c,
    unpack 0x7fffffffb1a516e77fe08000000357c8a8304e7c800000029bb8a3f165b67ffffe1512c2f70615118000152c70c1e71054747fffdd7ab5bb17e4f9027ffb7d23720233e2b3ae801e7960f383f2c0be78 0x800000000000000001558000000000000000124d7ffffffffffffffe3465800000000000000d75098000000000000076503d7fffffffffffefa121c88000000000009c75fbcc8000000000030984973d,
    unpack 0x8000000007ab031b90527fffffffc29f6de67f1e7ffffffbd37ddc39e31f800000938bce21eceef07ffff8dd10b98a9199eb7ffff6df83a2a5b04ba0800590bf9c37dfb932ee7fcd17dcf2d7d603a613 0x7fffffffffffffffffd98000000000000000031d7fffffffffffffffeda47fffffffffffffff5064800000000000000ccb61800000000000000907717ffffffffffffc33fe8c7fffffffffff88dd7658,
    unpack 0x800000000a68c0bd54977fffffff88fa3a60bd787ffffffc8378852bf128800000b10c6f249f18867ffff7200fd9e247fe5f7ffff8e72dafdaadfe6580066011c46b9b0be31e7fc5c91253e8a540fa1b 0x7fffffffffffffffffcf800000000000000004867fffffffffffffffe8537ffffffffffffffe99ca8000000000000015ceed8000000000000053298c7ffffffffffff10367797fffffffffffcfb28e95,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080c347287ef11801b459 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x800000000155c629bd667fffffff9dfddb8a77b5800000059b84148f9f4c7ffffffb92b6dac5b35e7ffffa628ab5340543b8800080a826754025081a7ffa323893e091b53092801da9d98db662645397 0x7fffffffffffffffffe2800000000000000000ee800000000000000005537fffffffffffffff0191800000000000000c47ae7ffffffffffffffc28637ffffffffffff69844c58000000000008268a10a,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080ae39abf738c1814acd 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000000e7f89726427fffffffad5a10eccfce80000005071ca0b008637ffffff78b6aa9a9a32c7ffffb3599a56229fc42800072d33a6f8e34b61f7ffab61d9fe9fb8f760c801b63e8a013685b10f2 0x7fffffffffffffffffe4800000000000000000e7800000000000000004617fffffffffffffff1c1b800000000000000b07597ffffffffffffff88f747ffffffffffff809f1578000000000007363b015,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080ae39abf738c1814acd 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000022ac335aba1d7ffffffe1e210dff9ab48000000078d220bc2dfc800001550285064c3a847fffead2cc44798ec06480007d59d6a1f3ec1dca800319a6d39b5004ab8d7fcac191b534ee5ca01f 0x7fffffffffffffffff5e7ffffffffffffffff4e08000000000000000ffec7ffffffffffffff7cede7fffffffffffffe1c41e80000000000006e54fe37fffffffffffabeb2d017fffffffffffcc9257b6,
    unpack 0x80000000013efbc6eefa7fffffffdd98f2f7b1c080000001dfe5b86584947ffffff91760db04fcf47ffffe67aa73ae318f94800038c8b9767752c5c77ffaee89f485f83a1b6680611bdb17e141db3c53 0x7ffffffffffffffffffe7ffffffffffffffffff8800000000000000001b67fffffffffffffffead17fffffffffffffffb8b9800000000000001d59fd7ffffffffffffe01fb6380000000000003c02ac9,
    unpack 0x80000000008df3448efe7fffffffeadff86fe7fd80000001827dcd55a2e27ffffff3389baf06576b7fffff4145a0023bb06380002b85ba2be7cf2c3c7ffb674a2eec1b3c26cf805efa9bbdb198306301 0x7fffffffffffffffffff80000000000000000000800000000000000000a67ffffffffffffffff5a67ffffffffffffffff8c8800000000000000e206f7ffffffffffffecdda8480000000000007827e8b,
    unpack 0x7ffffffffd2c5f02c5e27ffffffff6a0cd75678680000003a59db25a321c7fffffc1626550ea32a180000119976ac655e9cd80002ec550e4eda28e207ffa2deaccbb4c27f36b806be05a972e4db196a0 0x7ffffffffffffffffff3800000000000000000ce7ffffffffffffffffd257fffffffffffffff974f80000000000000086a387fffffffffffffcc510e7ffffffffffffbe87b84800000000000800b8681,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800a86be43dc2b40349f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x800000000036e6c94ab97ffffffff851e54ed21a800000004a33b9efcbd98000000203a6188e094e7fffff967887e8eda36f800006ea7602d8f828857fffbe0d79fb4b12dd15800122f876d17d04a127 0x7fffffffffffffffffff80000000000000000003800000000000000000797ffffffffffffffff2ba8000000000000000a02a8000000000000001cc767fffffffffffff4729b680000000000007827878,
    unpack 0x80000000005884412e237ffffffff95c7d43e1e3800000002eb3f587f20880000002ef6295ff54c97fffff933269d5faef1f800006a17fa547c1cc0f7fffc39fe2ccee7efa228001109fad17d4d56c7b 0x7fffffffffffffffffff7ffffffffffffffffffc800000000000000000877ffffffffffffffffa957fffffffffffffffdff780000000000000079cc57fffffffffffff9a106d7ffffffffffffe1ed61b,
    unpack 0x80000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800a86be43dc2b40349f 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x80000000037ff8f6c8447fffffffe119d3c1e43e7ffffffefbf4ab7c6f84800000202afae89874577ffffed4bb1ee8996b02800001e47373104e5efd80004efe8416371b8aed7ffd357ccb440429b5e7 0x800000000000000000077fffffffffffffffff3a800000000000000009ad7fffffffffffffffb1247ffffffffffffffe0948800000000000007c9f487ffffffffffff9d9399e7fffffffffffe0b008b8,
    unpack 0x7fffffffff9314146eda7fffffffff4aadbe69d080000000de2018e057c57ffffff34377a222e2737fffffeb369d8504279c80000b33171340d785df7fff692e36d67dec2b938003052cebab7b13f081 0x7ffffffffffffffffff8800000000000000000567fffffffffffffffffe47ffffffffffffffff63a7fffffffffffffff0da5800000000000000a7ba2800000000000007c63e37fffffffffffffa81d86,
    unpack 0x8000000002519ce579b87ffffffff65eb1e59b297ffffffeb99370fcf8758000001c95588f0273e27ffffeffca1b5f253a7480000073d0a0fa5f8d9080005172750135a2ba597ffd78181e71315dc339 0x800000000000000000077fffffffffffffffff6480000000000000000467800000000000000022eb7ffffffffffffffaa297800000000000003ecba8800000000000008b80e97fffffffffffb888ab5b,
    unpack 0x800000000d040b0ed8df7fffffff788c0696c1967ffffffe89b88b3071fe8000008df95023cac2bf7ffff61720b2c8aa8c58800065b02ef6b8825dd67ffd98575a6d06a8acd28006c023fd7f4453ef53 0x7fffffffffffffffffee7ffffffffffffffffdcf80000000000000002ab97fffffffffffffff0ef77ffffffffffffff005db800000000000018a96fc7ffffffffffff77651297fffffffffff0d9e9d86,
    unpack 0x800000000b915567b4997fffffff87912a52e3ea7ffffffeb7129da3fb098000007e15e19328eea97ffff72c7387f2f6878380005ad21473f10a5c937ffdd8d4c98be741fd8380060de7985b59763e8f 0x7fffffffffffffffffee7ffffffffffffffffe0b800000000000000027317fffffffffffffff1b157ffffffffffffff1e6ff80000000000001632fce7ffffffffffff83a98597fffffffffff2912423e,
    unpack 0x80000000004425e247217fffffffb452d95c66a7800000059b08ffa097107fffffe8cb3c333e7d497ffffb8a57bafe407fdc8000771bdb7ff614133c7ffa613e5cc52e68c48c801d461d14ed666a6052 0x7fffffffffffffffffdd8000000000000000013a800000000000000003cb7fffffffffffffff1f9a800000000000000974d180000000000000013e9e7ffffffffffff93f2b7f8000000000006b895521,
    unpack 0x800000001c6ef2efdefe80000000afe49f111b8c7fffffe247c2ea12df9c80000168a55d60fe88337ffff944bdce1355d8827fffda29ee7c53d52ce38002da915503db2b5b6a7ff31fd041eb89676530 0x800000000000000001c67fffffffffffffffe69c80000000000000005635800000000000000a3d307fffffffffffff4174ad80000000000003d03b2c80000000000049d61fb67ffffffffff8f5a9601c,
    unpack 0x8000000000b95ad392027ffffffff87d6e21ec467fffffffe952f6c63b5e80000007f1b74850ec0a7fffff7556956ada02448000056f0d4163bbfffd7fffdfc148708fb357828000591e3291f56ed841 0x800000000000000000007fffffffffffffffffe1800000000000000001c47ffffffffffffffff9ef7fffffffffffffff0f6e8000000000000013b3947fffffffffffff9ddc687ffffffffffff2462da0,
    unpack 0x8000000000b95ad392027ffffffff87d6e21ec467fffffffe952f6c63b5e80000007f1b74850ec0a7fffff7556956ada02448000056f0d4163bbfffd7fffdfc148708fb357828000591e3291f56ed841 0x800000000000000000007fffffffffffffffffe1800000000000000001c47ffffffffffffffff9ef7fffffffffffffff0f6e8000000000000013b3947fffffffffffff9ddc687ffffffffffff2462da0,
    unpack 0x7ffffffffedaa91e5be67fffffffac76b1b7c07580000006001c257ac8f27fffffd867fb1db8e3ef7ffffee855e69cd49f6e800021ed1e08717d69a87ffec563f70a06b200fa800483651aa2fdac2dfc 0x7fffffffffffffffffac8000000000000000025c800000000000000012c67ffffffffffffffd8a028000000000000016cbfa80000000000000545c547fffffffffffeaa184628000000000011b86f82f,
    unpack 0x80000000038de86685a8800000003226ccd385337ffffffa80e04262e1ac80000033d0af925b6b007fffffe879bfc21108157fffecdcd627e07e954f8000cf14dca3a12933a57ffcdefa7b92a04301bd 0x800000000000000000487ffffffffffffffffd1f7ffffffffffffffffd758000000000000001dd5f7fffffffffffffe685a2800000000000004000d68000000000000ec58fb37ffffffffffedd7db141,
    unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080c347287ef11801b459 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000,
    unpack 0x8000000022b2134ee82e7ffffffdccead68d649d8000000468d8a71e8c7780000177a438c163fb767fffe64b9fa70d83bd5f80009d20c5cf7f2361a980039085671899a1863d7fc200b98bab57f69505 0x7ffffffffffffffffec07ffffffffffffffff22880000000000000014f9d7ffffffffffffff6eb397fffffffffffffcd88fb80000000000007364b5b7fffffffffffb0d88e367fffffffffffecc865c8,
    unpack 0x7ffffffffbb241877bf180000000af513f41e55c7ffffffaf96de0b2e5c77fffffc03261520e153180000553707e48186a9c80000c3ab637d73bc0527ff968dbd311e8d2f565807c289f024873e3df47 0x800000000000000000a27fffffffffffffffff057fffffffffffffffb69c800000000000000461fb7fffffffffffffe93d4a7ffffffffffffec2b34080000000000023694d357ffffffffffebdfd666b,
    unpack 0x7fffffff929641841c35800000079baa694b7f227fffffd66b117947271a7ffffeb3ce2e369570fe800019f9787cc200b83e7fff9dc1b4c84b3df6837ffc16a436df604e871b8021f09ad0b249d972bc 0x80000000000000000933800000000000000026c67ffffffffffffff9366a8000000000000045125e800000000000000c0e407fffffffffffd913f0608000000000021bcb3f727ffffffffff9244a895e]]

def aoLut : ℕ := 0x620000000003140000559ec00b00000000005f00000000000160000000000be0000000000020443a7000013862000000021065d000002d9418a000069ee8c6000012e46002f800000000168000000000005f0000000002d0000055800009c2da5c0000438a8f60000188a046000005416002e000000000174000000170000000000b900001466c000000000000000000000000000000000000cf800000000000000000002cc000000000b90000000005d80000005d000019fb32ec0000470d400000000000000000000000028c0000000011c0000000006c0000000001a80000000000170000000000ba0000000000000000000000000005c0000000002e40000519b000000000000000067c00000000000000000001660000000005c8000000002ec00000000000000000000000000174000067eccbb000011c3500001460000000008e000000000360000000000d4000000000008f1d6500000499e40000000000000c90000000000000000000000192000011e000000000910000320601d0000000001bc0000aad2f280000244df97000012a44006480000000032c00000000000c90000000006580000498000190aaa540000428a0f20000182964400000501400000003a1b5040000200fc00000000000009f000000000000000000000013e00000740000000003d00002793b1b0000000000e400009c4de8200000f47346000008842004f80000000028a000000000009f000000000514000020000013c9c1100000a18987e00004ee6e42000004c12628000194a0b1c0000549dc00b10000000005f80000000000162000000000bf0000328000020c49a9000013a5ea0800002407ddc00002f1458e00006a6eec5000012841002fc00000000162000000000005f8000000002c4000054800009d2f250000041890ee0000178a24100000480f002e800000000184000000174000063264c300001426900000000000000000000000018c000000000d10000000004c8000000002d4000000000c30000000005c80000006100001a2b52e40000458c400000000000000000000000028400000000116000000000690000000001880000000000174000000000c20000000000000000000000000005d000018c9930c0000509a40000c6000000000688000000002640000000016a000000000618000000002e400000000000000000000000000184000068ad4b900001163100001420000000008b000000000348000000000c40000558000093202a40000521c400aa0000000005300000000000154000000000a60000126000060a46a8000013258200000123871d80000ae9355200002a0eca700001223d002980000000014a00000000000530000000002940000520000099aea4400003f078e200001609a3d000003c093d80000791f9dc0000389b4007a00000000039800000000000f40000000007300000f200001e2447600000e0531f8000122869d40000ae124ee00001d8ea7400000de39001cc000000000e400000000000398000000001c80000388000070ae1bc000037068da000014c9239000003405002e000000000174000000170000000000b900001466c000000000000000000000000000000000000cf800000000000000000002cc000000000b90000000005d80000005d000019fb32ec0000470d400000000000000000000000028c0000000011c0000000006c0000000001a8000000580000000002c40000551e800ac000000000568000000000015c000000000af000000000001fc3fa500001346100000001f055c800002c939620000696e4b4000012c45002b40000000016400000000000578000000002cc000055000009a2ca580000430a4f400001849c450000052150000000000000000000000000005a8000000002d80000002d40000000016c00000000000000000000000000000000000000000000000000000000000000000000000000000016c000000000b70000000b60000000005b8000000000000000000000000000000000000000000000000000000000000000031800000000000002205b8b00001146b000000000000000000000000088000000000448000000000b4000000000c80000000018b000000000c70000000c60000089326380000468d00000000000000000000000002280000000011a0000000006b0000000001a0000000000000000000026400000000000000b4573100000602f00000000000000000000000002d000000000170000000000ac00000000058000000001310000000009a800000099000002e164d400001a0cc0000000000000000000000000c0000000000680000000002f000000000198000000002e400000000186000000172000062e62c200001446a00000000000000000000000018b000000000d08000000004c4000000002d2000000000c20000000005d00000006180001a1b4ae80000460c8000000000000000000000000288000000001180000000006a0000000001900000005f00001929f2fc0000531cc00ad0000000005e0000000000015e000000000bd0000324000020041a600001365a9f000002005dcc00002d13d7e000069ae6be00001243e002f00000000015a000000000005e8000000002bc000053000009b2d248000040080e600001689e3e00000400b0000000000000000000000000005b0000000003000000002d800000000182000000000000000000000000000000000000000000000000000000000000000000000000000000182000000000b60000000c00000000005b00000000000000000000000000000000000000000000000000000028c00000000142000000146000022860a2000013c6500000000000000000000000008a000000000500000000000c0000000000d0000000000a20000000004f80000005080000a03427c0000448b80000000000000000000000002780000000011200000000065000000000170000000001b0000000000d20000000d800001ac5e6a00000ca6300000000000000000000000006b000000000340000000000bc000000000ce0000000006a000000000330000000348000068339980000320b0000000000000000000000000194000000000c8000000000630000000001600000000000170000000000ba0000000000000000000000000005c0000000002e40000519b000000000000000067c00000000000000000001660000000005c8000000002ec00000000000000000000000000174000067eccbb000011c3500001460000000008e000000000360000000000d400000000000000000000000000000005a8000000002d80000002d40000000016c00000000000000000000000000000000000000000000000000000000000000000000000000000016c000000000b70000000b60000000005b8000000000000000000000000000000000000000000000000000580000000002c40000551e800ae0000000005780000000000158000000000ad000000000001fc3fa500001346100000001f055c800002c939620000696e4b4000012c45002bc0000000016600000000000568000000002c8000055000009a2ca580000430a4f400001849c4500000521500000000000000018c00000000000000000000000000000000008816e2c0000451ac0000440000000002240000000005a00000000064000000000c5800000000638000000000000000000000000003180000224c98e000011a3400001140000000008d000000000358000000000d0000000000000000000013200000000000000000000000000000000002d15cc40000180bc0000168000000000b8000000000560000000002c000000000988000000004d40000000000000000000000000026400000b85935000006833000006000000000034000000000178000000000cc00000000172000000000c30000000000000000000000000005c800018b98b080000511a80000c58000000006840000000026200000000169000000000610000000002e8000000000000000000000000001860000686d2ba00001183200001440000000008c000000000350000000000c800000000000000000000000000000005b0000000003040000002d800000000180000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000b60000000c10000000005b00000000000000000000000000000000000000000000000000005f00001929f2fc0000531cc00af0000000005e8000000000015a000000000bc0000324000020041a600001365a9f000002005dcc00002d13d7e000069ae6be00001243e002f40000000015e000000000005e0000000002b4000053000009b2d248000040080e600001689e3e00000400b0000146000000000a100000000000000000000000000051800008a1828800004f19400004500000000028000000000060000000000680000000005100000000027c000000000000000000000000001420000280d09f00001122e000013c00000000089000000000328000000000b8000000000d80000000006900000000000000000000000000036000006b179a800003298c0000358000000001a00000000005e0000000006700000000035000000000198000000000000000000000000000d200001a0ce6600000c82c00000ca00000000064000000000318000000000b0000000000008f1d6500000499e40000000000000c90000000000000000000000192000011e000000000910000320601d0000000001bc0000aad2f280000244df97000012a44006480000000032c00000000000c90000000006580000498000190aaa540000428a0f200001829644000005014000000000000031800000000000002205b8b00001146b000000000000000000000000088000000000448000000000b4000000000c80000000018b000000000c70000000c60000089326380000468d00000000000000000000000002280000000011a0000000006b0000000001a000000000000000000000018c00000000000000000000000000000000008816e2c0000451ac0000440000000002240000000005a00000000064000000000c5800000000638000000000000000000000000003180000224c98e000011a3400001140000000008d000000000358000000000d000004080000000020c0000c11e0007f00000000040000000000000fe00000000080000000000001f0377e00000fa5f00000001b035b800002a1290600005fadc87000030a43002000000000010c00000000000400000000002180000c1000007d2a61400004209cf0000017c9443000004e1310800000000090000091c88001f000000000100000000000003e000000000200000000000006c2f1e000003a1c0000000170146800000c86048000047a342a000025126000800000000005200000000000100000000000a4000091800001d0cca00000138964400000703126000004a11d380000911eea40000541d801a5000000000d30000000000034a000000001a6000012200005fa3ca400003325d1e800011e849c40000ac537520000290e3ab000012640006980000000035400000000000d30000000006a80000540000199ac24c00004108cec00001769a4000000460e0067c0000000034400000033e00002245da10000140680000000000000000000000000890000000004f0000000000b8000000000ca000000001a1000000000d18000000d1000009e32e8c0000450c00000000000000000000000002800000000011400000000068000000000180000000000033e000000001a2000000000000000000000000000cf8000089176840000501a00000448000000002780000000005c00000000065000000000d080000000068c000000000000000000000000003440000278cba300001143000001400000000008a000000000340000000000c000004e00001909e27400004c9c0009a0000000004d800000000001340000000009b000032000001f43b990000130579e000001d045c000002b9313a0000666e09c00001203c0026c00000000134000000000004d80000000026800004c80000982ba4000003e874e0000015c983c000003a083100000609d97800002c14c00610000000002d000000000000c20000000005a00000c0000017c385d00000ae529d800001c0397000002b120bc0000174b85b00000aa3800168000000000b2000000000002d00000000016400002c00000572b15400002a064a60000148903800000320400000003a1b5040000200fc00000000000009f000000000000000000000013e00000740000000003d00002793b1b0000000000e400009c4de8200000f47346000008842004f80000000028a000000000009f000000000514000020000013c9c1100000a18987e00004ee6e42000004c12000000000000026400000000000000b4573100000602f00000000000000000000000002d000000000170000000000ac00000000058000000001310000000009a800000099000002e164d400001a0cc0000000000000000000000000c0000000000680000000002f00000000019800000000000000000000013200000000000000000000000000000000002d15cc40000180bc0000168000000000b8000000000560000000002c000000000988000000004d40000000000000000000000000026400000b85935000006833000006000000000034000000000178000000000cc000010800000000090000091c88001f000000000100000000000003e000000000200000000000006c2f1e000003a1c0000000170146800000c86048000047a342a000025126000800000000005200000000000100000000000a4000091800001d0cca00000138964400000703126000004a110600000000003c000087434000a00000000005800000000000140000000000b00000000000018050900000100700000000200c1400000200c1e00004260a160000229120002c0000000002a00000000000058000000000540000870000008024500000098461a000001c0712000002210ba000006f1cddc00003b1d40172000000000b9800000000002e40000000017300000de00005ba347100002e05c1c800011a829b40000a9d26ee00001c4db7b00000f23f005cc000000002f400000000000b98000000005e800003b0000170a99e40000bc088ea0000172923f00000440d00598000000002d40000002cc0000190596900000d067000000000000000000000000064000000000328000000000b0000000000c600000000169000000000b60000000b5000006531db00000358bc0000000000000000000000001a0000000000d60000000006700000000017800000000002cc0000000016a000000000000000000000000000b30000064165a400003419c0000320000000001940000000005800000000063000000000b48000000005b0000000000000000000000000002d40000194c76c00000d62f00000d00000000006b000000000338000000000bc00002d80001559c1780000aed7000590000000002d000000000000b20000000005a00002aa0000150335800000ae569c00000190254c000029120bc0000562a66200002c03b00168000000000c2000000000002d0000000001840000ae80000572958000002f872b80000158903b00000380728000014b9b944000026924004e000000000278000000000009c0000000004f00002960000128314d0000098489b800001801d2400002411ca2000053692500000096370013c0000000009c0000000000027800000000138000026800004c2412c0000250609200001208e37000003003628000194a0b1c0000549dc00b10000000005f80000000000162000000000bf0000328000020c49a9000013a5ea0800002407ddc00002f1458e00006a6eec5000012841002fc00000000162000000000005f8000000002c4000054800009d2f250000041890ee0000178a24100000480f002e400000000186000000172000062e62c200001446a00000000000000000000000018b000000000d08000000004c4000000002d2000000000c20000000005d00000006180001a1b4ae80000460c8000000000000000000000000288000000001180000000006a0000000001900000000000172000000000c30000000000000000000000000005c800018b98b080000511a80000c58000000006840000000026200000000169000000000610000000002e8000000000000000000000000001860000686d2ba00001183200001440000000008c000000000350000000000c80000d380000911eea40000541d801a5000000000d30000000000034a000000001a6000012200005fa3ca400003325d1e800011e849c40000ac537520000290e3ab000012640006980000000035400000000000d30000000006a80000540000199ac24c00004108cec00001769a4000000460eba000006f1cddc00003b1d40172000000000b9800000000002e40000000017300000de00005ba347100002e05c1c800011a829b40000a9d26ee00001c4db7b00000f23f005cc000000002f400000000000b98000000005e800003b0000170a99e40000bc088ea0000172923f00000440d630000197a33140000539d000b40000000005f00000000000168000000000be000032e000021c55ab00001385ba3000002a0b5ec0000311418a00006aef6c4000000000002f800000000160000000000005f0000000002c0000053800009c31000000040884e8000016ca00000000420c002ec00000000172000000176000063a6aba000013e6600000000000000000000000018e000000000d18000000004d4000000002d8000000000ba0000000005c00000005c80001a3b62e000000000000000000000000000000000027c00000000000000000000660000000000000000000000176000000000b90000000000000000000000000005d800018e9aae800004f9980000c700000000068c0000000026a0000000016c0000000005d0000000002e000000000000000000000000000172000068ed8b8000000000000013e000000000000000000003300000000000000004b8000095222500000489bc0096000000000490000000000012c00000000092000012a000061650930000120552200001288a1e40000b012d28000024cf200000011e3a002480000000000000000000000490000000000000000488000090b023c000000000de0000154963a0000000002300000442110400001e8e400450000000001f0000000000008a0000000003e0000088000010e4c40000007838210000126890fc00001d8dc8200001007e00000007436000f800000000000000000000001f00000000000000001e800003c1d8e80000000007200000e06e36000000000002e800000000184000000174000063264c300001426900000000000000000000000018c000000000d10000000004c8000000002d4000000000c30000000005c80000006100001a2b52e40000458c400000000000000000000000028400000000116000000000690000000001880000005f00001929f2fc0000531cc00ad0000000005e0000000000015e000000000bd0000324000020041a600001365a9f000002005dcc00002d13d7e000069ae6be00001243e002f00000000015a000000000005e8000000002bc000053000009b2d248000040080e600001689e3e00000400b0000000000000000000000000005b0000000003040000002d800000000180000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000b60000000c10000000005b00000000000000000000000000000000000000000000000000000067c0000000034400000033e00002245da10000140680000000000000000000000000890000000004f0000000000b8000000000ca000000001a1000000000d18000000d1000009e32e8c0000450c0000000000000000000000000280000000001140000000006800000000018000000000598000000002d40000002cc0000190596900000d067000000000000000000000000064000000000328000000000b0000000000c600000000169000000000b60000000b5000006531db00000358bc0000000000000000000000001a0000000000d600000000067000000000178000000002ec00000000172000000176000063a6aba000013e6600000000000000000000000018e000000000d18000000004d4000000002d8000000000ba0000000005c00000005c80001a3b62e000000000000000000000000000000000027c00000000000000000000660000000000000000005a0000196a2ac40000529c800b20000000005680000000000166000000000af000032c000021853aa000013459a280000290ade80000309396200006aaf4b0000000000002b40000000015800000000000578000000002b8000052800009a3080000003f87ce400001649c00000003e0a0000000000000000000000000005b8000000002d80000002dc0000000016c00000000000000000000000000000000000000000000000000000000000000000000000000000016c000000000b50000000b60000000005a8000000000000000000000000000000000000000000000000000002380000000011600000011c0000234688c00001126400000000000000000000000008d000000000450000000000d0000000000d60000000008c00000000000000000045800008a358000000440b40000000000000000000000002240000000011000000000064000000000168000000000d40000000006200000006a00000d06632000005c2c000000000000000000000000034000000000180000000000cc0000000005e00000000032000000000000000000188000030178000000168ac0000000000000000000000000b80000000005a0000000002c0000000001580000000000174000000000c20000000000000000000000000005d000018c9930c0000509a40000c6000000000688000000002640000000016a000000000618000000002e400000000000000000000000000184000068ad4b900001163100001420000000008b000000000348000000000c400000000000000000000000000000005b0000000003000000002d800000000182000000000000000000000000000000000000000000000000000000000000000000000000000000182000000000b60000000c00000000005b00000000000000000000000000000000000000000000000000005f00001929f2fc0000531cc00af0000000005e8000000000015a000000000bc0000324000020041a600001365a9f000002005dcc00002d13d7e000069ae6be00001243e002f40000000015e000000000005e0000000002b4000053000009b2d248000040080e600001689e3e00000400b000033e000000001a2000000000000000000000000000cf8000089176840000501a00000448000000002780000000005c00000000065000000000d080000000068c000000000000000000000000003440000278cba300001143000001400000000008a000000000340000000000c0000000002cc0000000016a000000000000000000000000000b30000064165a400003419c0000320000000001940000000005800000000063000000000b48000000005b0000000000000000000000000002d40000194c76c00000d62f00000d00000000006b000000000338000000000bc00000000176000000000b90000000000000000000000000005d800018e9aae800004f9980000c700000000068c0000000026a0000000016c0000000005d0000000002e000000000000000000000000000172000068ed8b8000000000000013e000000000000000000003300000000000000000000000000000000000000000005b8000000002d80000002dc0000000016c00000000000000000000000000000000000000000000000000000000000000000000000000000016c000000000b50000000b60000000005a80000000000000000000000000000000000000000000000000005a0000196a2ac40000529c800b30000000005780000000000164000000000ad000032c000021853aa000013459a280000290ade80000309396200006aaf4b0000000000002bc0000000015c00000000000568000000002b0000052800009a3080000003f87ce400001649c00000003e0a000011c0000000008b00000000000000000000000000047000008d1a230000044990000046800000000228000000000680000000006b00000000046000000000000000000000000000000000000001160000228d60000001102d000011200000000088000000000320000000000b40000000006a000000000310000000000000000000000000001a8000034198c80000170b000001a0000000000c0000000000660000000002f000000000190000000000000000000000000000000000000006200000c05e00000005a2b000005c0000000002d000000000160000000000ac0000558000093202a40000521c400aa0000000005300000000000154000000000a60000126000060a46a8000013258200000123871d80000ae9355200002a0eca700001223d002980000000014a00000000000530000000002940000520000099aea4400003f078e200001609a3d000003c090028c00000000142000000146000022860a2000013c6500000000000000000000000008a000000000500000000000c0000000000d0000000000a20000000004f80000005080000a03427c0000448b800000000000000000000000027800000000112000000000650000000001700000000000146000000000a100000000000000000000000000051800008a1828800004f19400004500000000028000000000060000000000680000000005100000000027c000000000000000000000000001420000280d09f00001122e000013c00000000089000000000328000000000b800004e00001909e27400004c9c0009a0000000004d800000000001340000000009b000032000001f43b990000130579e000001d045c000002b9313a0000666e09c00001203c0026c00000000134000000000004d80000000026800004c80000982ba4000003e874e0000015c983c000003a082d80001559c1780000aed7000590000000002d000000000000b20000000005a00002aa0000150335800000ae569c00000190254c000029120bc0000562a66200002c03b00168000000000c2000000000002d0000000001840000ae80000572958000002f872b80000158903b0000038074b8000095222500000489bc0096000000000490000000000012c00000000092000012a000061650930000120552200001288a1e40000b012d28000024cf200000011e3a002480000000000000000000000490000000000000000488000090b023c000000000de0000154963a000000000002380000000011600000011c0000234688c00001126400000000000000000000000008d000000000450000000000d0000000000d60000000008c00000000000000000045800008a358000000440b40000000000000000000000002240000000011000000000064000000000168000000000011c0000000008b00000000000000000000000000047000008d1a230000044990000046800000000228000000000680000000006b00000000046000000000000000000000000000000000000001160000228d60000001102d000011200000000088000000000320000000000b40000438000085a1a0c00003f1b80086000000000400000000000010c00000000080000010a00002104e8200000fa54a1800002709de000002f92906000020af08100000000000200000000000fe00000000000400000000001fc00003f000007d2f80000003e06cdc000015094000000036061500000281309000000f06800290000000001000000000000052000000000200000050000009c4a23000003a191300000250888800000e06048000008c4421000000000000800000000003e000000000001000000000007c00000f000001d0e00000000d85c3400000643000000002e023d80000791f9dc0000389b4007a00000000039800000000000f40000000007300000f200001e2447600000e0531f8000122869d40000ae124ee00001d8ea7400000de39001cc000000000e400000000000398000000001c80000388000070ae1bc000037068da000014c9239000003405001b0000000000d20000000d800001ac5e6a00000ca6300000000000000000000000006b000000000340000000000bc000000000ce0000000006a000000000330000000348000068339980000320b0000000000000000000000000194000000000c80000000006300000000016000000000000d80000000006900000000000000000000000000036000006b179a800003298c0000358000000001a00000000005e0000000006700000000035000000000198000000000000000000000000000d200001a0ce6600000c82c00000ca00000000064000000000318000000000b000003100000609d97800002c14c00610000000002d000000000000c20000000005a00000c0000017c385d00000ae529d800001c0397000002b120bc0000174b85b00000aa3800168000000000b2000000000002d00000000016400002c00000572b15400002a064a60000148903800000320428000014b9b944000026924004e000000000278000000000009c0000000004f00002960000128314d0000098489b800001801d2400002411ca2000053692500000096370013c0000000009c0000000000027800000000138000026800004c2412c0000250609200001208e370000030032300000442110400001e8e400450000000001f0000000000008a0000000003e0000088000010e4c40000007838210000126890fc00001d8dc8200001007e00000007436000f800000000000000000000001f00000000000000001e800003c1d8e80000000007200000e06e36000000000000d40000000006200000006a00000d06632000005c2c000000000000000000000000034000000000180000000000cc0000000005e00000000032000000000000000000188000030178000000168ac0000000000000000000000000b80000000005a0000000002c000000000158000000000006a000000000310000000000000000000000000001a8000034198c80000170b000001a0000000000c0000000000660000000002f000000000190000000000000000000000000000000000000006200000c05e00000005a2b000005c0000000002d000000000160000000000ac00001500000281309000000f06800290000000001000000000000052000000000200000050000009c4a23000003a191300000250888800000e06048000008c4421000000000000800000000003e000000000001000000000007c00000f000001d0e00000000d85c3400000643000000002e020b00000140903c0000048140015000000000058000000000002a0000000000b0000028000004c220e0000010040900000110803400000380c1e00000381a0c0000000000002c0000000001400000000000058000000000280000048000008038000000030080a00000100600000000401
-- END ERI DATA

-- ============================================================================
-- 2. Pure-Nat Fast ERI Evaluator (`FastERI`) & Exact Soundness Bridge
-- ============================================================================

namespace FastERI
open FastTM

def fastKAll (sa sb sc sd : Shell) (i j k l : Prim) (rho : ℚ) : NatTM :=
  let b1 := Bank.pairKBox sa sb i j
  let b2 := Bank.pairKBox sc sd k l
  let rpi := (IntInterval.rat rho).mul Bank.piInvBox
  let okSq := decide (0 ≤ rpi.lo)
  let fac := (IntInterval.rat 2).mul rpi.sqrt
  let box := (b1.mul b2).mul fac
  ofTM { TM.fixed box with ok := okSq }

theorem fastKAll_matches (s : SubInt) (sa sb sc sd : Shell) (i j k l : Prim) (rho : ℚ) :
    Matches s (fastKAll sa sb sc sd i j k l rho)
      (F.const (Atom.pairK sa sb i j * Atom.pairK sc sd k l * Atom.factorK rho)) := by
  have h1 := FastTM.pairKBox_eq sa sb i j
  have h2 := FastTM.pairKBox_eq sc sd k l
  have hpi := FastTM.piInvBox_eq
  have heq : fastKAll sa sb sc sd i j k l rho =
      ofTM ((F.const (Atom.pairK sa sb i j * Atom.pairK sc sd k l * Atom.factorK rho)).tm s) := by
    unfold fastKAll F.const Atom.factorK
    change ofTM { TM.fixed (((Bank.pairKBox sa sb i j).mul (Bank.pairKBox sc sd k l)).mul
        ((IntInterval.rat 2).mul ((IntInterval.rat rho).mul Bank.piInvBox).sqrt)) with
        ok := decide (0 ≤ ((IntInterval.rat rho).mul Bank.piInvBox).lo) } =
      ofTM { TM.fixed (((Atom.pairK sa sb i j).i.mul (Atom.pairK sc sd k l).i).mul
        ((IntInterval.rat 2).mul ((IntInterval.rat rho).mul K.pi.inv.i).sqrt)) with
        ok := ((Atom.pairK sa sb i j).ok && (Atom.pairK sc sd k l).ok) &&
          (true && ((true && K.pi.inv.ok) && decide (0 ≤ ((IntInterval.rat rho).mul K.pi.inv.i).lo))) }
    rw [h1.1, h1.2, h2.1, h2.2, hpi.1, hpi.2]
    simp only [Bool.true_and]
  rw [heq]
  exact ofTM_matches s _

private def qmul (a b : ℚ) : ℚ := if a == 0 || b == 0 then 0 else a * b
private def qadd (a b : ℚ) : ℚ := if a == 0 then b else if b == 0 then a else a + b

private theorem qmul_eq (a b : ℚ) : qmul a b = a * b := by
  unfold qmul; split_ifs with h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> simp
  · rfl

private theorem qadd_eq (a b : ℚ) : qadd a b = a + b := by
  unfold qadd; split_ifs with h1 h2
  · simp only [beq_iff_eq] at h1; subst h1; simp
  · simp only [beq_iff_eq] at h2; subst h2; simp
  · rfl

private def polyRAddS (a b : Atom.PolyR) : Atom.PolyR :=
  if a.isZero then b else if b.isZero then a else
  ⟨qadd a.r0 b.r0, qadd a.r1 b.r1, qadd a.r2 b.r2, qadd a.r3 b.r3, qadd a.r4 b.r4⟩

private theorem polyRAddS_eq (a b : Atom.PolyR) : polyRAddS a b = a.add b := by
  unfold polyRAddS; split_ifs with h1 h2
  · have : a = Atom.PolyR.zero := by simpa [Atom.PolyR.isZero] using h1
    subst this; cases b; simp [Atom.PolyR.add, Atom.PolyR.zero]
  · have : b = Atom.PolyR.zero := by simpa [Atom.PolyR.isZero] using h2
    subst this; cases a; simp [Atom.PolyR.add, Atom.PolyR.zero]
  · simp only [Atom.PolyR.add, qadd_eq]

private def polyRMulS (a b : Atom.PolyR) : Atom.PolyR :=
  if a.isZero || b.isZero then Atom.PolyR.zero else
  ⟨qmul a.r0 b.r0,
   qadd (qmul a.r0 b.r1) (qmul a.r1 b.r0),
   qadd (qadd (qmul a.r0 b.r2) (qmul a.r1 b.r1)) (qmul a.r2 b.r0),
   qadd (qadd (qadd (qmul a.r0 b.r3) (qmul a.r1 b.r2)) (qmul a.r2 b.r1)) (qmul a.r3 b.r0),
   qadd (qadd (qadd (qadd (qmul a.r0 b.r4) (qmul a.r1 b.r3)) (qmul a.r2 b.r2)) (qmul a.r3 b.r1)) (qmul a.r4 b.r0)⟩

private theorem polyRMulS_eq (a b : Atom.PolyR) : polyRMulS a b = a.mul b := by
  unfold polyRMulS; split_ifs with h
  · simp only [Bool.or_eq_true, Atom.PolyR.isZero, beq_iff_eq] at h
    rcases h with rfl | rfl <;> simp [Atom.PolyR.mul, Atom.PolyR.zero]
  · simp only [Atom.PolyR.mul, qmul_eq, qadd_eq]

private def polyUAddS (a b : Atom.PolyU) : Atom.PolyU :=
  ⟨polyRAddS a.c0 b.c0, polyRAddS a.c1 b.c1, polyRAddS a.c2 b.c2, polyRAddS a.c3 b.c3, polyRAddS a.c4 b.c4⟩

private theorem polyUAddS_eq (a b : Atom.PolyU) : polyUAddS a b = a.add b := by
  simp only [polyUAddS, Atom.PolyU.add, polyRAddS_eq]

private def polyUMulS (a b : Atom.PolyU) : Atom.PolyU :=
  if a == Atom.PolyU.one then b else if b == Atom.PolyU.one then a else
  if a == Atom.PolyU.zero || b == Atom.PolyU.zero then Atom.PolyU.zero else
  ⟨polyRMulS a.c0 b.c0,
   polyRAddS (polyRMulS a.c0 b.c1) (polyRMulS a.c1 b.c0),
   polyRAddS (polyRAddS (polyRMulS a.c0 b.c2) (polyRMulS a.c1 b.c1)) (polyRMulS a.c2 b.c0),
   polyRAddS (polyRAddS (polyRAddS (polyRMulS a.c0 b.c3) (polyRMulS a.c1 b.c2)) (polyRMulS a.c2 b.c1)) (polyRMulS a.c3 b.c0),
   polyRAddS (polyRAddS (polyRAddS (polyRAddS (polyRMulS a.c0 b.c4) (polyRMulS a.c1 b.c3)) (polyRMulS a.c2 b.c2)) (polyRMulS a.c3 b.c1)) (polyRMulS a.c4 b.c0)⟩

private theorem polyUMulS_eq (a b : Atom.PolyU) : polyUMulS a b = a.mul b := by
  unfold polyUMulS; split_ifs with h1 h2 h3
  · have : a = Atom.PolyU.one := by simpa using h1
    subst this; rcases b with ⟨⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩⟩
    simp [Atom.PolyU.mul, Atom.PolyU.one, Atom.PolyR.ofRat, Atom.PolyR.zero, Atom.PolyR.mul, Atom.PolyR.add]
  · have : b = Atom.PolyU.one := by simpa using h2
    subst this; rcases a with ⟨⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩⟩
    simp [Atom.PolyU.mul, Atom.PolyU.one, Atom.PolyR.ofRat, Atom.PolyR.zero, Atom.PolyR.mul, Atom.PolyR.add]
  · simp only [Bool.or_eq_true, beq_iff_eq] at h3
    rcases h3 with rfl | rfl <;>
      simp [Atom.PolyU.mul, Atom.PolyU.zero, Atom.PolyR.zero, Atom.PolyR.mul, Atom.PolyR.add]
  · simp only [Atom.PolyU.mul, polyRAddS_eq, polyRMulS_eq]

private def wickZeroS (n1 n2 : ℕ) (s11 s22 s12 : Atom.PolyU) : Atom.PolyU :=
  match n1, n2 with
  | 0, 0 => Atom.PolyU.one
  | 2, 0 => s11
  | 0, 2 => s22
  | 1, 1 => s12
  | 2, 2 => polyUAddS (polyUMulS s11 s22) (polyUMulS (Atom.PolyU.ofLinU 2 0) (polyUMulS s12 s12))
  | _, _ => Atom.PolyU.zero

private theorem wickZeroS_eq (n1 n2 : ℕ) (s11 s22 s12 : Atom.PolyU) :
    wickZeroS n1 n2 s11 s22 s12 = Atom.wickZero n1 n2 s11 s22 s12 := by
  unfold wickZeroS Atom.wickZero
  split <;> simp only [polyUAddS_eq, polyUMulS_eq]

private def wickLegsS (legs : List (Bool × Atom.PolyU)) (s11 s22 s12 : Atom.PolyU) : Atom.PolyU :=
  let cov (b1 b2 : Bool) : Atom.PolyU :=
    if b1 = false ∧ b2 = false then s11
    else if b1 = true ∧ b2 = true then s22
    else s12
  match legs with
  | [] => Atom.PolyU.one
  | [(_, m0)] => m0
  | [(b0, m0), (b1, m1)] => polyUAddS (polyUMulS m0 m1) (cov b0 b1)
  | [(b0, m0), (b1, m1), (b2, m2)] =>
    let p0 := polyUMulS (polyUMulS m0 m1) m2
    let p1 := polyUMulS m0 (cov b1 b2)
    let p2 := polyUMulS m1 (cov b0 b2)
    let p3 := polyUMulS m2 (cov b0 b1)
    polyUAddS (polyUAddS (polyUAddS p0 p1) p2) p3
  | [(b0, m0), (b1, m1), (b2, m2), (b3, m3)] =>
    let p0 := polyUMulS (polyUMulS m0 m1) (polyUMulS m2 m3)
    let q1 := polyUAddS (polyUMulS (polyUMulS m0 m1) (cov b2 b3))
      (polyUAddS (polyUMulS (polyUMulS m2 m3) (cov b0 b1)) (polyUMulS (cov b0 b1) (cov b2 b3)))
    let q2 := polyUAddS (polyUMulS (polyUMulS m0 m2) (cov b1 b3))
      (polyUAddS (polyUMulS (polyUMulS m1 m3) (cov b0 b2)) (polyUMulS (cov b0 b2) (cov b1 b3)))
    let q3 := polyUAddS (polyUMulS (polyUMulS m0 m3) (cov b1 b2))
      (polyUAddS (polyUMulS (polyUMulS m1 m2) (cov b0 b3)) (polyUMulS (cov b0 b3) (cov b1 b2)))
    polyUAddS (polyUAddS (polyUAddS p0 q1) q2) q3
  | _ => Atom.PolyU.zero

private theorem wickLegsS_eq (legs : List (Bool × Atom.PolyU)) (s11 s22 s12 : Atom.PolyU) :
    wickLegsS legs s11 s22 s12 = Atom.wickLegs legs s11 s22 s12 := by
  unfold wickLegsS Atom.wickLegs
  match legs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp only [polyUAddS_eq, polyUMulS_eq]

private def fastEriPoly (xa xb xc xd : ℕ) (p q pa pb qc qd pq : ℚ) : Atom.PolyU :=
  let rho := p * q / (p + q)
  let rp := rho / p; let rq := rho / q
  let wp := rp * pq; let wq := -(rq * pq)
  let s11 := Atom.PolyU.ofLinU (1 / (2 * p)) (-(rp / (2 * p)))
  let s22 := Atom.PolyU.ofLinU (1 / (2 * q)) (-(rq / (2 * q)))
  let s12 := Atom.PolyU.ofLinU 0 (rho / (2 * p * q))
  let nx1 := (if xa = 1 then 1 else 0) + (if xb = 1 then 1 else 0)
  let nx2 := (if xc = 1 then 1 else 0) + (if xd = 1 then 1 else 0)
  let ny1 := (if xa = 2 then 1 else 0) + (if xb = 2 then 1 else 0)
  let ny2 := (if xc = 2 then 1 else 0) + (if xd = 2 then 1 else 0)
  let px := wickZeroS nx1 nx2 s11 s22 s12
  let py := wickZeroS ny1 ny2 s11 s22 s12
  let lz0 : List (Bool × Atom.PolyU) := if xa = 3 then [(false, Atom.PolyU.ofLinUR pa wp)] else []
  let lz1 : List (Bool × Atom.PolyU) := if xb = 3 then lz0 ++ [(false, Atom.PolyU.ofLinUR pb wp)] else lz0
  let lz2 : List (Bool × Atom.PolyU) := if xc = 3 then lz1 ++ [(true, Atom.PolyU.ofLinUR qc wq)] else lz1
  let lz : List (Bool × Atom.PolyU) := if xd = 3 then lz2 ++ [(true, Atom.PolyU.ofLinUR qd wq)] else lz2
  let pz := wickLegsS lz s11 s22 s12
  polyUMulS (polyUMulS px py) pz

private theorem fastEriPoly_eq (xa xb xc xd : ℕ) (p q pa pb qc qd pq : ℚ) :
    fastEriPoly xa xb xc xd p q pa pb qc qd pq = Atom.eriPoly xa xb xc xd p q pa pb qc qd pq := by
  simp only [fastEriPoly, Atom.eriPoly, wickZeroS_eq, wickLegsS_eq, polyUMulS_eq]

def fastEvalR (r1 r2 r3 r4 : NatTM) (p : Atom.PolyR) : NatTM :=
  let t0 := if p.r0 = 0 then scalar 0 else scalar p.r0
  let t1 := if p.r1 = 0 then t0 else fastAdd t0 (fastMul (scalar p.r1) r1)
  let t2 := if p.r2 = 0 then t1 else fastAdd t1 (fastMul (scalar p.r2) r2)
  let t3 := if p.r3 = 0 then t2 else fastAdd t2 (fastMul (scalar p.r3) r3)
  if p.r4 = 0 then t3 else fastAdd t3 (fastMul (scalar p.r4) r4)

private theorem matches_ite {s : SubInt} (c : Prop) [Decidable c]
    {p1 p2 : NatTM} {f1 f2 : F} (h1 : Matches s p1 f1) (h2 : Matches s p2 f2) :
    Matches s (if c then p1 else p2) (if c then f1 else f2) := by
  by_cases hc : c <;> simp only [hc, ite_true, ite_false]
  · exact h1
  · exact h2

theorem fastEvalR_matches {s : SubInt} {r1 r2 r3 r4 : NatTM}
    (h1 : Matches s r1 F.Rvar) (h2 : Matches s r2 F.R2)
    (h3 : Matches s r3 (F.R2 * F.Rvar)) (h4 : Matches s r4 (F.R2 * F.R2))
    (p : Atom.PolyR) :
    Matches s (fastEvalR r1 r2 r3 r4 p) p.evalF := by
  unfold fastEvalR Atom.PolyR.evalF
  have ht0 := matches_ite (p.r0 = 0) (scalar_matches s 0) (scalar_matches s p.r0)
  have ht1 := matches_ite (p.r1 = 0) ht0 (add_matches ht0 (mul_matches (scalar_matches s p.r1) h1))
  have ht2 := matches_ite (p.r2 = 0) ht1 (add_matches ht1 (mul_matches (scalar_matches s p.r2) h2))
  have ht3 := matches_ite (p.r3 = 0) ht2 (add_matches ht2 (mul_matches (scalar_matches s p.r3) h3))
  exact matches_ite (p.r4 = 0) ht3 (add_matches ht3 (mul_matches (scalar_matches s p.r4) h4))

def fastEvalBoys (s : SubInt) (r1 r2 r3 r4 : NatTM) (P : Atom.PolyU) (cT : ℚ) : NatTM :=
  let t0 := if P.c0.isZero then scalar 0
    else fastMul (fastEvalR r1 r2 r3 r4 P.c0) (fastAuxCTM s (some 0) cT)
  let t1 := if P.c1.isZero then t0
    else fastAdd t0 (fastMul (fastEvalR r1 r2 r3 r4 P.c1) (fastAuxCTM s (some 1) cT))
  let t2 := if P.c2.isZero then t1
    else fastAdd t1 (fastMul (fastEvalR r1 r2 r3 r4 P.c2) (fastAuxCTM s (some 2) cT))
  let t3 := if P.c3.isZero then t2
    else fastAdd t2 (fastMul (fastEvalR r1 r2 r3 r4 P.c3) (fastAuxCTM s (some 3) cT))
  if P.c4.isZero then t3
  else fastAdd t3 (fastMul (fastEvalR r1 r2 r3 r4 P.c4) (fastAuxCTM s (some 4) cT))

theorem fastEvalBoys_matches {s : SubInt} {r1 r2 r3 r4 : NatTM}
    (h1 : Matches s r1 F.Rvar) (h2 : Matches s r2 F.R2)
    (h3 : Matches s r3 (F.R2 * F.Rvar)) (h4 : Matches s r4 (F.R2 * F.R2))
    (P : Atom.PolyU) (cT : ℚ) :
    Matches s (fastEvalBoys s r1 r2 r3 r4 P cT) (P.evalBoys cT) := by
  unfold fastEvalBoys Atom.PolyU.evalBoys
  have ht0 := matches_ite (P.c0.isZero = true) (scalar_matches s 0)
    (mul_matches (fastEvalR_matches h1 h2 h3 h4 P.c0) (fastAuxCTM_matches s (some 0) cT))
  have ht1 := matches_ite (P.c1.isZero = true) ht0
    (add_matches ht0 (mul_matches (fastEvalR_matches h1 h2 h3 h4 P.c1) (fastAuxCTM_matches s (some 1) cT)))
  have ht2 := matches_ite (P.c2.isZero = true) ht1
    (add_matches ht1 (mul_matches (fastEvalR_matches h1 h2 h3 h4 P.c2) (fastAuxCTM_matches s (some 2) cT)))
  have ht3 := matches_ite (P.c3.isZero = true) ht2
    (add_matches ht2 (mul_matches (fastEvalR_matches h1 h2 h3 h4 P.c3) (fastAuxCTM_matches s (some 3) cT)))
  exact matches_ite (P.c4.isZero = true) ht3
    (add_matches ht3 (mul_matches (fastEvalR_matches h1 h2 h3 h4 P.c4) (fastAuxCTM_matches s (some 4) cT)))

/-- Force AO indices before forming a kernel reduction key. -/
def canonicalAO {α : Type} (a : AO) (f : AO → α) :=
  CCBeH2Integrals.Packed.Series.bindNat a.val fun i => f (Fin.ofNat 10 i)

private theorem canonicalAO_eq {α : Type} (a : AO) (f : AO → α) : canonicalAO a f = f a := by
  rw [canonicalAO, CCBeH2Integrals.Packed.Series.bindNat_eq,
    show Fin.ofNat 10 a.val = a from Fin.ext (Nat.mod_eq_of_lt a.isLt)]

/-- On each site the 2s and 2p radial exponents coincide. Only the exponent
and the site use this key. Angular factors and contractions use the full AO. -/
def radial : AO → AO := ![0, 1, 1, 1, 1, 5, 6, 6, 6, 6]

private theorem radial_site : ∀ a, Atom.site (radial a) = Atom.site a := by decide +kernel
private theorem radial_exp : ∀ a i, Atom.exponent (Atom.shell (radial a)) i =
    Atom.exponent (Atom.shell a) i := by decide +kernel

def fastPrimERI (s : SubInt) (r1 r2 r3 r4 : NatTM) (a b c d u v w z : AO) (i j k l : Prim) : NatTM :=
  let sa := Atom.shell a; let sb := Atom.shell b; let sc := Atom.shell c; let sd := Atom.shell d
  let xa := Atom.axis a; let xb := Atom.axis b; let xc := Atom.axis c; let xd := Atom.axis d
  let za := Atom.site u; let zb := Atom.site v; let zc := Atom.site w; let zd := Atom.site z
  let al := Atom.exponent (Atom.shell u) i; let be := Atom.exponent (Atom.shell v) j
  let ga := Atom.exponent (Atom.shell w) k; let de := Atom.exponent (Atom.shell z) l
  let p := al + be; let q := ga + de
  let mu1 := al * be / p; let mu2 := ga * de / q
  let zp := (al * za + be * zb) / p; let zq := (ga * zc + de * zd) / q
  let cExp := mu1 * (za - zb) ^ 2 + mu2 * (zc - zd) ^ 2
  let rho := p * q / (p + q)
  let cT := rho * (zq - zp) ^ 2
  match fastEriPoly xa xb xc xd p q (zp - za) (zp - zb) (zq - zc) (zq - zd) (zq - zp) with
  | ⟨c0, c1, c2, c3, c4⟩ =>
    fastMul (fastMul (fastKAll sa sb sc sd i j k l rho) (fastAuxCTM s none cExp))
      (fastEvalBoys s r1 r2 r3 r4 ⟨c0, c1, c2, c3, c4⟩ cT)

def fastTwo (s : SubInt) (a b c d : AO) : NatTM :=
  canonicalAO a fun a => canonicalAO b fun b => canonicalAO c fun c => canonicalAO d fun d =>
  canonicalAO (radial a) fun u => canonicalAO (radial b) fun v =>
  canonicalAO (radial c) fun w => canonicalAO (radial d) fun z =>
  forceNatTM (ofTM (N2TM.rTM s)) fun r1 =>
  forceNatTM (fastMul r1 r1) fun r2 =>
  forceNatTM (fastMul r2 r1) fun r3 =>
  forceNatTM (fastMul r2 r2) fun r4 =>
  collect fun i => collect fun j => collect fun k => collect fun l =>
    fastPrimERI s r1 r2 r3 r4 a b c d u v w z i j k l

theorem fastTwo_matches (s : SubInt) (a b c d : AO) :
    Matches s (fastTwo s a b c d) (Atom.two a b c d) := by
  unfold fastTwo Atom.two
  simp only [canonicalAO_eq, forceNatTM_eq]
  have h1 : Matches s (ofTM (N2TM.rTM s)) F.Rvar := ofTM_matches s F.Rvar
  have h2 := mul_matches h1 h1
  have h3 := mul_matches h2 h1
  have h4 := mul_matches h2 h2
  refine collect_matches fun i => collect_matches fun j =>
    collect_matches fun k => collect_matches fun l => ?_
  unfold fastPrimERI Atom.primERI
  dsimp only
  simp only [radial_exp, radial_site, fastEriPoly_eq]
  generalize Atom.eriPoly (Atom.axis a) (Atom.axis b) (Atom.axis c) (Atom.axis d)
    (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j)
    (Atom.exponent (Atom.shell c) k + Atom.exponent (Atom.shell d) l)
    ((Atom.exponent (Atom.shell a) i * Atom.site a + Atom.exponent (Atom.shell b) j * Atom.site b) /
      (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j) - Atom.site a)
    ((Atom.exponent (Atom.shell a) i * Atom.site a + Atom.exponent (Atom.shell b) j * Atom.site b) /
      (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j) - Atom.site b)
    ((Atom.exponent (Atom.shell c) k * Atom.site c + Atom.exponent (Atom.shell d) l * Atom.site d) /
      (Atom.exponent (Atom.shell c) k + Atom.exponent (Atom.shell d) l) - Atom.site c)
    ((Atom.exponent (Atom.shell c) k * Atom.site c + Atom.exponent (Atom.shell d) l * Atom.site d) /
      (Atom.exponent (Atom.shell c) k + Atom.exponent (Atom.shell d) l) - Atom.site d)
    ((Atom.exponent (Atom.shell c) k * Atom.site c + Atom.exponent (Atom.shell d) l * Atom.site d) /
      (Atom.exponent (Atom.shell c) k + Atom.exponent (Atom.shell d) l) -
     (Atom.exponent (Atom.shell a) i * Atom.site a + Atom.exponent (Atom.shell b) j * Atom.site b) /
      (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j)) = P
  cases P with
  | mk c0 c1 c2 c3 c4 =>
    exact mul_matches
      (mul_matches (fastKAll_matches s _ _ _ _ i j k l _) (fastAuxCTM_matches s none _))
      (fastEvalBoys_matches h1 h2 h3 h4 ⟨c0, c1, c2, c3, c4⟩ _)

def aoEriCheck (s : SubInt) (idx : Fin 199) : Bool :=
  let ((a, b), (c, d)) := aoRep idx
  checkTol epsAO (aoEriEnv s idx) ((Atom.two a b c d).tm s)

def aoEriFastCheck (s : SubInt) (idx : Fin 199) : Bool :=
  let ((a, b), (c, d)) := aoRep idx
  checkTol epsAO (aoEriEnv s idx) (toTM (fastTwo s a b c d))

theorem aoEriFastCheck_sound (s : SubInt) (idx : Fin 199)
    (h : aoEriFastCheck s idx = true) : aoEriCheck s idx = true := by
  have hok : (fastTwo s (aoRep idx).1.1 (aoRep idx).1.2 (aoRep idx).2.1 (aoRep idx).2.2).ok = true := by
    simp only [aoEriFastCheck, checkTol, N2TM.forceTM_eq, PolyEnv.residual, TM.tighten, TM.sub,
      TM.add, toTM, Bool.and_eq_true_iff] at h
    exact h.1.1.1.1
  unfold aoEriCheck
  dsimp only
  rw [← fastTwo_matches s (aoRep idx).1.1 (aoRep idx).1.2 (aoRep idx).2.1 (aoRep idx).2.2 hok]
  exact h

def checkBatch (s : SubInt) (idxs : List (Fin 199)) : Bool :=
  idxs.all (aoEriFastCheck s)

theorem checkBatch_sound {s : SubInt} {idxs : List (Fin 199)}
    (h : checkBatch s idxs = true) {idx : Fin 199} (hmem : idx ∈ idxs) :
    aoEriCheck s idx = true := by
  rw [checkBatch, List.all_eq_true] at h
  exact aoEriFastCheck_sound s idx (h idx hmem)

/-- The 24 constant 1-center AO ERI representative indices (all 4 orbitals on N1). -/
def oneCenterIdxs : List (Fin 199) :=
  [0, 1, 5, 9, 11, 22, 26, 30, 32, 42, 44, 53, 57, 123, 126, 128, 135, 142, 171, 173, 175, 180,
   183, 195]

/-- Reduce both charts in the same kernel check to share the R-independent terms. -/
def checkBoth (idxs : List (Fin 199)) : Bool :=
  idxs.all fun i => aoEriFastCheck 0 i && aoEriFastCheck 1 i

theorem checkBoth_sound {idxs : List (Fin 199)}
    (h : checkBoth idxs = true) (s : SubInt) {idx : Fin 199} (hmem : idx ∈ idxs) :
    aoEriCheck s idx = true := by
  rw [checkBoth, List.all_eq_true] at h
  have hh := Bool.and_eq_true_iff.mp (h idx hmem)
  apply aoEriFastCheck_sound
  fin_cases s
  · exact hh.1
  · exact hh.2

end FastERI

end
end W4_CoupledCluster.CCN2ERIData
