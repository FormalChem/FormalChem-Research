import PerdewSunSchurPSD.M2RationalCertificate
import PerdewSunSchurPSD.SchurPSDDuality

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
noncomputable section

namespace PerdewSunSchurPSD

def f_M2 (r : ℝ) : ℝ :=
  (m2Atoms.map fun (p : ℚ × ℚ) => (p.2 : ℝ) * Real.sinc ((p.1 : ℝ) * r)).sum

theorem m2_atoms_positive : ∀ p ∈ m2Atoms, 0 < p.1 ∧ 0 < p.2 := by decide +kernel

private theorem atom_tail (p : ℚ × ℚ) (hp : 0 < p.1 ∧ 0 < p.2) {r : ℝ} (hr : 0 < r) :
    r * ((p.2 : ℝ) * Real.sinc ((p.1 : ℝ) * r)) ≤ ((p.2 / p.1 : ℚ) : ℝ) := by
  have hk : (0 : ℝ) < p.1 := by exact_mod_cast hp.1
  have hw : (0 : ℝ) < p.2 := by exact_mod_cast hp.2
  rw [Real.sinc_of_ne_zero (mul_pos hk hr).ne', Rat.cast_div]
  calc
    _ = ((p.2 : ℝ) / p.1) * Real.sin ((p.1 : ℝ) * r) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (div_pos hw hk).le (Real.sin_le_one _)

private theorem tail_sum (l : List (ℚ × ℚ)) (hl : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2)
    {r : ℝ} (hr : 0 < r) :
    r * (l.map fun p => (p.2 : ℝ) * Real.sinc ((p.1 : ℝ) * r)).sum ≤
    (((l.map fun p => p.2 / p.1).sum : ℚ) : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, mul_add]
    exact add_le_add (atom_tail p (hl p (by simp)) hr) (ih fun q hq => hl q (by simp [hq]))

theorem m2_tail_zero {r : ℝ} (hr : 6 ≤ r) :
    1 / (2 * r) + f_M2 r - (m2Alpha : ℝ) ≤ 0 := by
  have hr' : 0 < r := by linarith
  have h := tail_sum m2Atoms m2_atoms_positive hr'
  change r * f_M2 r ≤ _ at h
  have hc : 1/2 + (m2Atoms.map fun p => p.2 / p.1).sum ≤ 6 * m2Alpha := by decide +kernel
  have hc' : (1:ℝ)/2 + (((m2Atoms.map fun p => p.2 / p.1).sum : ℚ) : ℝ) ≤ 6 * (m2Alpha : ℝ) := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hc
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hα : (0:ℝ) ≤ (m2Alpha : ℝ) := by norm_num [m2Alpha]
  have hmul := mul_le_mul_of_nonneg_right hr hα
  have hdiv : r * (1/(2*r)) = 1/2 := by field_simp
  exact nonpos_of_mul_nonpos_right (by nlinarith [h, hc', hmul, hdiv] :
    r * (1/(2*r) + f_M2 r - (m2Alpha : ℝ)) ≤ 0) hr'

theorem m2_tail_integrand_zero {r : ℝ} (hr : 6 ≤ r) :
    r ^ 2 * max 0 (1 / (2 * r) + f_M2 r - (m2Alpha : ℝ)) = 0 := by
  rw [max_eq_left (m2_tail_zero hr), mul_zero]

theorem m2_partition :
    m2Cells.length = 91 ∧ m2Cells.head?.map Prod.fst = some 0 ∧
    m2Cells.getLast?.map (fun c => c.2.1) = some 6 ∧
    m2Cells.IsChain (fun c d => c.2.1 = d.1) ∧
    (∀ c ∈ m2Cells, c.1 < c.2.1) := by decide +kernel

theorem m2_cell_upper_sum : (m2Cells.map fun c => c.2.2).sum = 27566142717 := by decide +kernel

def m2SinePolynomial (r : ℝ) : ℝ :=
  1/2 - (m2Alpha : ℝ) * r +
    (m2Atoms.map fun p => ((p.2 : ℝ) / p.1) * Real.sin ((p.1 : ℝ) * r)).sum

private theorem m2_rescale_sum (l : List (ℚ × ℚ)) (hl : ∀ p ∈ l, 0 < p.1)
    {r : ℝ} (hr : 0 < r) :
    r * (l.map fun p => (p.2 : ℝ) * Real.sinc ((p.1 : ℝ) * r)).sum =
    (l.map fun p => ((p.2 : ℝ) / p.1) * Real.sin ((p.1 : ℝ) * r)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hk : 0 < (p.1 : ℝ) := by exact_mod_cast hl p (by simp)
    simp only [List.map_cons, List.sum_cons, mul_add, ih (fun q hq => hl q (by simp [hq]))]
    rw [Real.sinc_of_ne_zero (mul_pos hk hr).ne']
    field_simp

def m2Radial (r : ℝ) := r ^ 2 * max 0 (1/(2*r) + f_M2 r - (m2Alpha : ℝ))

theorem m2_radial_eq {r : ℝ} (hr : 0 < r) : m2Radial r = r * max 0 (m2SinePolynomial r) := by
  rw [m2Radial, sq, mul_assoc, mul_max_of_nonneg _ _ hr.le, mul_zero]
  congr 2
  rw [mul_sub, mul_add, f_M2, m2_rescale_sum _ (fun p hp => (m2_atoms_positive p hp).1) hr]
  have hd : r * (1/(2*r)) = 1/2 := by field_simp
  rw [hd, m2SinePolynomial]
  ring

theorem m2_radial_integral_eq :
    ∫ r in Set.Ioi (0:ℝ), m2Radial r = ∫ r in (0:ℝ)..6, r * max 0 (m2SinePolynomial r) := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  calc
    _ = ∫ r in Set.Ioc (0:ℝ) 6, m2Radial r := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      intro r hr
      exact m2_tail_integrand_zero (le_of_not_ge fun h => hr.2 ⟨hr.1, h⟩)
    _ = _ := setIntegral_congr_fun measurableSet_Ioc fun r hr => m2_radial_eq hr.1

def m2Constant : ℝ := (m2Alpha : ℝ) + 4 * Real.pi * ∫ r in Set.Ioi (0:ℝ), m2Radial r

private theorem m2_constant_lt_of_area
    (harea : (∫ r in (0:ℝ)..6, r * max 0 (m2SinePolynomial r)) ≤ 27566142717 / 10^12) :
    m2Constant < 1038715 / 1000000 := by
  rw [m2Constant, m2_radial_integral_eq]
  have h := mul_le_mul_of_nonneg_left harea (show 0 ≤ 4 * Real.pi by positivity)
  norm_num [m2Alpha] at *
  linarith [Real.pi_lt_d20]

theorem m2_constant_le_of_area
    (harea : (∫ r in (0:ℝ)..6, r * max 0 (m2SinePolynomial r)) ≤ 27566142717 / 10^12) :
    m2Constant ≤ 1038715 / 1000000 :=
  (m2_constant_lt_of_area harea).le

def diracConstant : ℝ := 3/4 * (6 / Real.pi) ^ (1/3:ℝ)

theorem m2_fx_lt_of_constant (h : m2Constant ≤ 1038715/1000000) :
    m2Constant / diracConstant < 11163/10000 := by
  have hr : 0 < (6 / Real.pi) ^ (1/3:ℝ) := by positivity
  have hd : 0 < diracConstant := by unfold diracConstant; positivity
  apply (div_lt_iff₀ hd).2
  have hc : ((6 / Real.pi) ^ (1/3:ℝ)) ^ (3:ℕ) = 6 / Real.pi := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := 6 / Real.pi) (by positivity) (by decide : 3 ≠ 0)
  have hπ : (3.14159265358979323847:ℝ) * (6 / Real.pi) ≥ 6 := by
    have he := mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (show 0 ≤ 6/Real.pi by positivity)
    convert he using 1
    field_simp
  have hcube : (1038715/1000000:ℝ)^3 < (11163/10000*diracConstant)^3 := by
    unfold diracConstant
    rw [mul_pow, mul_pow, hc]
    linarith only [hπ]
  exact h.trans_lt (lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube)

/-- Integral of a monomial times a power of (1-t), with exact rational arithmetic. -/
private def betaMoment (i : ℕ) : ℕ → ℚ
  | 0 => 1 / (i + 1)
  | j+1 => betaMoment i j - betaMoment (i+1) j
termination_by j => j

private theorem betaMoment_eq (i j : ℕ) :
    ∫ t in (0:ℝ)..1, t^i * (1-t)^j = (betaMoment i j : ℝ) := by
  induction j generalizing i with
  | zero => norm_num [betaMoment, integral_pow]
  | succ j ih =>
    have e (t : ℝ) : t^i * (1-t)^(j+1) = t^i*(1-t)^j - t^(i+1)*(1-t)^j := by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub, ih, ih, betaMoment, Rat.cast_sub]
    all_goals apply Continuous.intervalIntegrable; fun_prop

def bernstein8 (i : Fin 9) (t : ℝ) : ℝ := (Nat.choose 8 i : ℝ) * t^i.val * (1-t)^(8-i.val)

theorem bernstein8_nonneg (i : Fin 9) {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ bernstein8 i t := by
  unfold bernstein8
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1 _)) (pow_nonneg (sub_nonneg.mpr ht.2) _)

theorem bernstein8_weighted_moment (i : Fin 9) (a h : ℝ) :
    ∫ t in (0:ℝ)..1, (a+h*t) * bernstein8 i t = (a+h*(i.val+1)/10)/9 := by
  have e (t : ℝ) : (a+h*t) * bernstein8 i t =
      (a*(Nat.choose 8 i : ℝ)) * (t^i.val * (1-t)^(8-i.val)) +
      (h*(Nat.choose 8 i : ℝ)) * (t^(i.val+1) * (1-t)^(8-i.val)) := by unfold bernstein8; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, betaMoment_eq, betaMoment_eq]
  · have u : ∀ j : Fin 9, (Nat.choose 8 j : ℚ) * betaMoment j (8-j.val) = 1/9 := by decide +kernel
    have v : ∀ j : Fin 9, (Nat.choose 8 j : ℚ) * betaMoment (j.val+1) (8-j.val) = (j.val+1)/90 := by decide +kernel
    have u' := congrArg (fun q : ℚ => (q:ℝ)) (u i)
    have v' := congrArg (fun q : ℚ => (q:ℝ)) (v i)
    push_cast at u' v'
    linear_combination a * u' + h * v'
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Lagrange's bound for the midpoint Taylor expansion, for either orientation of the interval. -/
theorem sin_taylor_enclosure (n : ℕ) (m x : ℝ) :
    |Real.sin x - ∑ j ∈ Finset.range (n+1),
      ((j.factorial : ℝ)⁻¹ * (x-m)^j) * iteratedDeriv j Real.sin m| ≤
      |x-m|^(n+1) / (n+1).factorial := by
  rcases eq_or_ne m x with rfl | h
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) h
    Real.contDiff_sin.contDiffOn
  rw [taylor_within_apply] at hz
  simp_rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
    Real.contDiff_sin.contDiffAt Set.left_mem_uIcc, smul_eq_mul] at hz
  rw [hz, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  gcongr
  exact mul_le_of_le_one_left (by positivity) (Real.abs_iteratedDeriv_sin_le_one (n+1) z)

private theorem sinPoly_error (z : ℚ) :
    |Real.sin (z:ℝ) - (sinPoly z : ℝ)| ≤ |(z:ℝ)|^30 / (30:ℕ).factorial := by
  have h := sin_taylor_enclosure 29 0 (z:ℝ)
  convert h using 2
  · unfold sinPoly
    push_cast
    norm_num [Finset.sum_range_succ, iteratedDeriv_succ, Nat.factorial, Nat.reduceAdd]
    ring
  · simp

private theorem piApprox_error : |Real.pi - (piApprox : ℝ)| ≤ 1 / 10^20 := by
  norm_num [piApprox, abs_le]
  constructor <;> linarith [Real.pi_lt_d20, Real.pi_gt_d20]

private theorem sample_sound (x : ℚ) (cosine : Bool) (s : TrigSample) :
    |(if cosine then Real.cos (x:ℝ) else Real.sin (x:ℝ)) - (s.value:ℝ)| ≤
    (sampleError x cosine s : ℝ) := by
  let d : ℝ := (sampleShift cosine s.turns : ℝ)
  have angle : (if cosine then Real.cos (x:ℝ) else Real.sin (x:ℝ)) =
      Real.sin ((x:ℝ) + d * Real.pi) := by
    cases cosine <;> dsimp [d, sampleShift] <;> push_cast
    · rw [show (x:ℝ) + (0 - 2 * (s.turns:ℝ)) * Real.pi = x - (s.turns:ℝ)*(2*Real.pi) by ring,
        Real.sin_sub_int_mul_two_pi]
    · rw [show (x:ℝ) + (1/2 - 2 * (s.turns:ℝ)) * Real.pi =
        (x + Real.pi/2) - (s.turns:ℝ)*(2*Real.pi) by ring, Real.sin_sub_int_mul_two_pi,
        Real.sin_add_pi_div_two]
  rw [angle]
  have h := Real.abs_sin_sub_sin_le ((x:ℝ) + d*Real.pi) (s.z:ℝ)
  have ht := sinPoly_error s.z
  have e : |((x:ℝ) + d*Real.pi) - (s.z:ℝ)| ≤
      |(x:ℝ) + d*(piApprox:ℝ) - (s.z:ℝ)| + |d| / 10^20 := by
    calc
      _ = |((x:ℝ) + d*(piApprox:ℝ) - (s.z:ℝ)) + d*(Real.pi - (piApprox:ℝ))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_mul, div_eq_mul_inv]; gcongr; simpa only [one_div] using piApprox_error)
  have ht' := abs_sub_le (Real.sin ((x:ℝ) + d*Real.pi)) (Real.sin (s.z:ℝ)) (sinPoly s.z:ℝ)
  have ht'' := abs_sub_le (Real.sin ((x:ℝ) + d*Real.pi)) (sinPoly s.z:ℝ) (s.value:ℝ)
  unfold sampleError
  push_cast
  change _ ≤ |(x:ℝ) + d*(piApprox:ℝ) - (s.z:ℝ)| + |d|/10^20 +
    |(s.z:ℝ)|^30 / (30:ℕ).factorial + |(sinPoly s.z:ℝ) - s.value|
  linarith only [h, e, ht, ht', ht'']

private theorem bernstein8_sum (t : ℝ) : ∑ i : Fin 9, bernstein8 i t = 1 := by
  simp [Fin.sum_univ_succ, bernstein8, Nat.choose]; ring

private theorem centeredPower (j : Fin 9) (t : ℝ) :
    (t-1/2)^j.val = ∑ i : Fin 9, (basisCoeff i j : ℝ)*bernstein8 i t := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ, bernstein8, basisCoeff, Nat.choose, Matrix.cons_val_succ] <;> ring

private theorem positivePartEnvelope (v : Fin 9 → ℝ) (ε t q : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hq : q ≤ (∑ j : Fin 9, v j * (t-1/2)^j.val) + ε) :
    max 0 q ≤ ∑ i : Fin 9, max 0 ((∑ j : Fin 9, v j * (basisCoeff i j : ℝ)) + ε) * bernstein8 i t := by
  have hsum := bernstein8_sum t
  apply max_le
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_left _ _) (bernstein8_nonneg i ht)
  apply hq.trans
  calc
    _ = ∑ i : Fin 9, ((∑ j : Fin 9, v j * (basisCoeff i j : ℝ)) + ε)*bernstein8 i t := by
      simp_rw [centeredPower _ t, Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.mul_sum, hsum, mul_one]
      simp only [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_right _ _) (bernstein8_nonneg i ht)

private theorem phaseDerivative_exact (j : Fin 9) (x : ℝ) :
    iteratedDeriv j.val Real.sin x = phaseDerivative j (Real.sin x) (Real.cos x) := by
  fin_cases j <;> norm_num [phaseDerivative, iteratedDeriv_succ]

private theorem atom_model {k w h a s c : ℚ} (hk : 0 < k) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hs : |Real.sin ((k*(a+h/2):ℚ):ℝ) - (s:ℝ)| ≤ (trigTol:ℝ))
    (hc : |Real.cos ((k*(a+h/2):ℚ):ℝ) - (c:ℝ)| ≤ (trigTol:ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ((w:ℝ)/k) * Real.sin ((k:ℝ) * (a + h*t)) ≤
      (∑ j : Fin 9, (atomCoeff k w h s c j : ℝ) * (t-1/2)^j.val) + (atomError k w h : ℝ) := by
  let mid : ℝ := (k*(a+h/2):ℚ)
  let z : ℝ := (k:ℝ) * (a + h*t)
  let b : ℝ := (k:ℝ)*h/2
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hW : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  have hH : 0 ≤ (h:ℝ) := by exact_mod_cast hh
  have hC : 0 ≤ (w:ℝ)/k := div_nonneg hW hK.le
  have hm : z-mid = (k:ℝ)*h*(t-1/2) := by dsimp [z, mid]; push_cast; ring
  have hb : |z-mid| ≤ b := by
    rw [hm, abs_mul, abs_of_nonneg (mul_nonneg hK.le hH)]
    dsimp [b]
    have ht' : |t-1/2| ≤ (1/2:ℝ) := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith only [mul_le_mul_of_nonneg_left ht' (mul_nonneg hK.le hH)]
  let P (j : Fin 9) : ℝ := ((z-mid)^j.val / j.val.factorial) * iteratedDeriv j.val Real.sin mid
  let Q (j : Fin 9) : ℝ := ((z-mid)^j.val / j.val.factorial) * (phaseDerivative j s c : ℚ)
  let E (j : Fin 9) : ℝ := b^j.val / j.val.factorial * (trigTol : ℝ)
  have hD (j : Fin 9) :
      |iteratedDeriv j.val Real.sin mid - (phaseDerivative j s c : ℚ)| ≤ (trigTol:ℝ) := by
    rw [phaseDerivative_exact]
    fin_cases j <;> dsimp [phaseDerivative] <;> push_cast <;>
      first | exact hs | exact hc | simpa only [neg_sub_neg, abs_sub_comm] using hs |
        simpa only [neg_sub_neg, abs_sub_comm] using hc
  have hp (j : Fin 9) : P j ≤ Q j + E j := by
    have hr : |P j - Q j| ≤ E j := by
      dsimp [P,Q,E]
      rw [← mul_sub, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      gcongr
      exact hD j
    linarith [le_abs_self (P j - Q j)]
  have ha := sin_taylor_enclosure 8 mid z
  rw [← Fin.sum_univ_eq_sum_range] at ha
  have hPP : (∑ j : Fin 9, ((j.val.factorial:ℝ)⁻¹ * (z-mid)^j.val) * iteratedDeriv j.val Real.sin mid) = ∑ j, P j :=
    Finset.sum_congr rfl fun j _ => by dsimp [P]; ring
  rw [hPP] at ha
  have herr : Real.sin z ≤ (∑ j, Q j) + (b^9 / ((Nat.factorial 9):ℝ) + ∑ j, E j) := by
    have h₁ := (le_abs_self (Real.sin z - ∑ j, P j)).trans ha
    have h₂ := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin 9) _ => hp j
    rw [Finset.sum_add_distrib] at h₂
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) hb 9
    norm_num [Nat.factorial] at h₁ ⊢
    linarith
  have hQ (j : Fin 9) : ((w:ℝ)/k) * Q j = (atomCoeff k w h s c j : ℝ) * (t-1/2)^j.val := by
    dsimp [Q, atomCoeff]
    push_cast
    rw [hm, mul_pow (↑k * ↑h : ℝ)]
    ring
  have heq : ((w:ℝ)/k) * (b^9 / ((Nat.factorial 9):ℝ) + ∑ j, E j) = (atomError k w h : ℝ) := by
    dsimp [atomError,b,E]
    push_cast
    rfl
  have hfinal := mul_le_mul_of_nonneg_left herr hC
  rwa [mul_add, Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hQ j), heq] at hfinal

private def CellModel.eval (p : CellModel) (t : ℝ) :=
  (∑ j : Fin 9, (p.coeff j : ℝ) * (t-1/2)^j.val) + (p.error : ℝ)

private theorem CellModel.eval_add (p q : CellModel) (t : ℝ) :
    (p.add q).eval t = p.eval t + q.eval t := by
  simp only [CellModel.eval, CellModel.add, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem baseModel_eval (a h : ℚ) (t : ℝ) :
    (baseModel a h).eval t = 1/2 - (m2Alpha : ℝ)*((a:ℝ)+h*t) := by
  simp [CellModel.eval, baseModel, Fin.sum_univ_succ]
  ring

private theorem fullModel_sound (a h : ℚ) (hh : 0 ≤ h) (l : List (ℚ × ℚ))
    (hp : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2) (hs : ∀ p ∈ l, goodSamples a h p)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    1/2 - (m2Alpha:ℝ)*((a:ℝ)+h*t) +
        (l.map fun p => ((p.2:ℝ)/p.1) * Real.sin ((p.1:ℝ)*((a:ℝ)+h*t))).sum ≤
      (fullModel a h l).eval t := by
  induction l with
  | nil => simp [fullModel, baseModel_eval]
  | cons p l ih =>
    have hpt := hp p (by simp)
    have hst := hs p (by simp)
    let x := p.1*(a+h/2)
    have good (b : Bool) (hb : sampleError x b (makeSample x b) ≤ trigTol) :
        |(if b then Real.cos (x:ℝ) else Real.sin (x:ℝ)) - ((makeSample x b).value:ℝ)| ≤
          (trigTol:ℝ) := (sample_sound x b _).trans ((Rat.cast_le (K := ℝ)).2 hb)
    have ha := atom_model hpt.1 hpt.2.le hh (good false hst.1) (good true hst.2) ht
    specialize ih (fun q hq => hp q (by simp [hq])) (fun q hq => hs q (by simp [hq]))
    simp only [fullModel, List.foldr_cons, CellModel.eval_add, List.map_cons, List.sum_cons]
    change _ ≤ (atomModel a h p).eval t + (fullModel a h l).eval t
    change _ ≤ (atomModel a h p).eval t at ha
    linarith only [ha, ih]

private theorem continuous_m2SinePolynomial : Continuous m2SinePolynomial := by
  apply Continuous.add (f := fun r : ℝ => 1/2 - (m2Alpha : ℝ) * r)
    (g := fun r => (m2Atoms.map fun p => ((p.2 : ℝ) / p.1) * Real.sin ((p.1 : ℝ) * r)).sum)
  · fun_prop
  · apply continuous_list_sum
    intro p _
    fun_prop

private theorem cellUpper_sound (a h : ℚ) (ha : 0 ≤ a) (hh : 0 < h)
    (hs : ∀ p ∈ m2Atoms, goodSamples a h p) :
    (∫ r in (a:ℝ)..((a+h:ℚ):ℝ), r*max 0 (m2SinePolynomial r)) ≤
      ((fullModel a h m2Atoms).cellUpper a h : ℝ) := by
  let p := fullModel a h m2Atoms
  let v (i : Fin 9) := (p.upperCoeff i : ℝ)
  have he (t : ℝ) (ht : t ∈ Set.Icc 0 1) : max 0 (m2SinePolynomial (a+h*t)) ≤
      ∑ i : Fin 9, v i * bernstein8 i t := by
    have hp := fullModel_sound a h hh.le m2Atoms m2_atoms_positive hs t ht
    apply (positivePartEnvelope (fun j => (p.coeff j : ℝ)) (p.error:ℝ) t _ ht hp).trans_eq
    simp [v, CellModel.upperCoeff]
  have hH : 0 < (h:ℝ) := by exact_mod_cast hh
  have hA : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  let f (r : ℝ) := r*max 0 (m2SinePolynomial r)
  have hf : Continuous f := continuous_id.mul ((continuous_const (y := (0:ℝ))).max continuous_m2SinePolynomial)
  have hc (i : Fin 9) : Continuous (fun t : ℝ => v i * ((a+h*t)*bernstein8 i t)) := by
    unfold bernstein8
    fun_prop
  have hm := intervalIntegral.integral_mono_on (a:=0) (b:=1) (by norm_num)
    ((hf.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable (μ:=volume) ..)
    ((continuous_finsetSum _ (fun (i : Fin 9) _ => hc i)).intervalIntegrable (μ:=volume) ..)
    (fun t ht => by
      change (a+h*t)*max 0 (m2SinePolynomial (a+h*t)) ≤ ∑ i : Fin 9, v i * ((a+h*t)*bernstein8 i t)
      calc
        _ ≤ (a+h*t) * ∑ i : Fin 9, v i * bernstein8 i t :=
          mul_le_mul_of_nonneg_left (he t ht) (add_nonneg hA (mul_nonneg hH.le ht.1))
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
  simp_rw [intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, bernstein8_weighted_moment] at hm
  have hscale := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1) f (h:ℝ) (a:ℝ)
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hscale
  have hm' := mul_le_mul_of_nonneg_left hm hH.le
  change (h:ℝ) * (∫ t in (0:ℝ)..1, f (a+h*t)) ≤ _ at hm'
  rw [hscale] at hm'
  simpa only [p, v, f, CellModel.cellUpper, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using hm'

private theorem cellOK_sound (c : ℚ × ℚ × ℕ) (hc : cellOK c) :
    (∫ r in (c.1:ℝ)..(c.2.1:ℝ), r*max 0 (m2SinePolynomial r)) ≤
      (c.2.2:ℝ) / 10^12 := by
  obtain ⟨ha, hh, hs, hb⟩ := hc
  have h := (cellUpper_sound c.1 (c.2.1-c.1) ha hh hs).trans ((Rat.cast_le (K := ℝ)).2 hb)
  simpa [areaScale] using h

private theorem sumCells_sound (a b : ℚ) (l : List (ℚ × ℚ × ℕ))
    (hp : partitionOK a b l = true) (hc : ∀ c ∈ l, cellOK c) :
    (∫ r in (a:ℝ)..(b:ℝ), r*max 0 (m2SinePolynomial r)) ≤
      (((l.map fun c => c.2.2).sum : ℕ) : ℝ) / 10^12 := by
  have hcont : Continuous (fun r : ℝ => r*max 0 (m2SinePolynomial r)) :=
    continuous_id.mul ((continuous_const (y := (0:ℝ))).max continuous_m2SinePolynomial)
  induction l generalizing a with
  | nil =>
    simp [partitionOK] at hp
    simp [hp]
  | cons c l ih =>
    simp only [partitionOK, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hp⟩ := hp
    have h := cellOK_sound c (hc c (by simp))
    specialize ih c.2.1 hp (fun d hd => hc d (by simp [hd]))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ:=volume) (c.1:ℝ) (c.2.1:ℝ)) (hcont.intervalIntegrable ..)]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add h ih


theorem m2_integral_le :
    (∫ r in (0:ℝ)..6, r*max 0 (m2SinePolynomial r)) ≤ 27566142717 / 10^12 := by
  have hp : partitionOK 0 6 m2Cells = true := by decide +kernel
  have h := sumCells_sound 0 6 m2Cells hp m2_all_cells_checked
  rw [m2_cell_upper_sum] at h
  norm_num at h ⊢
  exact h

theorem m2_ueg_constant_lt_1038715 : m2Constant < 1038715 / 1000000 :=
  m2_constant_lt_of_area m2_integral_le

theorem m2_ueg_constant_le_1038715 : m2Constant ≤ 1038715 / 1000000 :=
  m2_ueg_constant_lt_1038715.le

theorem m2_ueg_constant_lt_1039 : m2Constant < 1039/1000 :=
  m2_ueg_constant_le_1038715.trans_lt (by norm_num)

theorem m2_ueg_fx_lt_11163 : m2Constant / diracConstant < 11163 / 10000 :=
  m2_fx_lt_of_constant m2_ueg_constant_le_1038715

theorem m2_ueg_fx_lt_1174 : m2Constant / diracConstant < 1174 / 1000 :=
  m2_ueg_fx_lt_11163.trans (by norm_num)

theorem m2_radial_integrable : IntegrableOn m2Radial (Set.Ioi 0) := by
  have hC : Continuous (fun r : ℝ => r * max 0 (m2SinePolynomial r)) :=
    continuous_id.mul ((continuous_const (y := (0:ℝ))).max continuous_m2SinePolynomial)
  have h : IntegrableOn m2Radial (Set.Ioc 0 6) := (integrableOn_congr_fun (s := Set.Ioc (0:ℝ) 6)
    (fun r hr => m2_radial_eq hr.1) measurableSet_Ioc).2 ((hC.intervalIntegrable ..).1)
  apply h.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro r hr
  exact m2_tail_integrand_zero (le_of_not_ge fun h => hr.2 ⟨hr.1, h⟩)

private theorem continuous_f_M2 : Continuous f_M2 := by
  apply continuous_list_sum
  intro p _
  fun_prop

private theorem list_sinc_bound (l : List (ℚ × ℚ)) (r : ℝ) :
    |(l.map fun p => (p.2:ℝ)*Real.sinc ((p.1:ℝ)*r)).sum| ≤ (l.map fun p => |(p.2:ℝ)|).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

/-- Pushforward of unit-sphere surface area to the frequency sphere of radius k. -/
def sphereMeasure (k : ℝ) : Measure Space :=
  (volume : Measure Space).toSphere.map (fun u : UnitSphere => k • (u : Space))

instance (k : ℝ) : IsFiniteMeasure (sphereMeasure k) := by
  unfold sphereMeasure
  infer_instance

theorem sinc_sphere_average_psd (k : ℝ) (x y : Space) :
    Real.sinc (k * ‖x-y‖) = (1 / (4 * Real.pi)) *
      ∫ ξ, Real.cos (inner ℝ ξ (x-y)) ∂(sphereMeasure k) := by
  rw [sphereMeasure, integral_map (by fun_prop) (by fun_prop)]
  exact sinc_eq_sphere_avg k x y

theorem sphereMeasure_real_univ (k : ℝ) : (sphereMeasure k).real Set.univ = 4 * Real.pi := by
  have h := sinc_sphere_average_psd k (0 : Space) 0
  simp only [sub_self, norm_zero, mul_zero, Real.sinc_zero, inner_zero_right, Real.cos_zero,
    integral_const, smul_eq_mul, mul_one] at h
  field_simp at h
  linarith

theorem f_M2_zero : f_M2 0 = (m2Atoms.map fun p => (p.2 : ℝ)).sum := by
  simp [f_M2]

theorem f_M2_scaled_psd {N : ℕ} (γ : FiniteRankRDM N) {s : ℝ} (hs : 0 < s) :
    0 ≤ ∫ x, ∫ y, scaledKernel s f_M2 x y * exchangeHole γ x y := by
  let l := m2Atoms.map fun p => (s*(p.1:ℝ), s*(p.2:ℝ))
  have hw : ∀ p ∈ l, 0 ≤ p.2 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact mul_nonneg hs.le (by exact_mod_cast (m2_atoms_positive q hq).2.le)
  have he (x y : Space) : scaledKernel s f_M2 x y =
      (l.map fun p => p.2*Real.sinc (p.1*‖x-y‖)).sum := by
    dsimp only [scaledKernel, f_M2, l, List.map_map, Function.comp_def]
    generalize m2Atoms = atoms
    induction atoms with
    | nil => simp
    | cons p atoms ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]
      rw [show s * (p.1:ℝ) * ‖x-y‖ = (p.1:ℝ)*(s*‖x-y‖) by ring]
      ring
  simp_rw [he]
  exact sinc_sum_psd γ l hw

private theorem m2_exchange_le {N : ℕ} (γ : FiniteRankRDM N) {ρmax : ℝ} (hr : 0 < ρmax)
    (hρ : ∀ x, density γ x ≤ ρmax) :
    exchangeMagnitude γ ≤ m2Constant * ρmax^(1/3:ℝ) * ∫ x, density γ x := by
  let s := ρmax^(1/3:ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hi : DualIntegrable γ (fun _ => (m2Alpha:ℝ)*s) (scaledKernel s f_M2) :=
    scaled_dual_integrable γ hs hρ f_M2 continuous_f_M2 _ (list_sinc_bound m2Atoms) m2_radial_integrable
  exact schur_psd_bounded_density_bound γ hr hρ (by norm_num [m2Alpha]) f_M2
    m2_radial_integrable hi (f_M2_scaled_psd γ hs)

theorem m2_bounded_density_exchange_bound {N : ℕ} (γ : FiniteRankRDM N) {ρmax : ℝ}
    (hr : 0 < ρmax) (hb : ∀ x, density γ x ≤ ρmax) :
    exchangeMagnitude γ ≤ (1038715/1000000) * ρmax^(1/3:ℝ) * ∫ x, density γ x :=
  (m2_exchange_le γ hr hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right m2_ueg_constant_le_1038715 (Real.rpow_nonneg hr.le _))
    (integral_nonneg (density_nonneg γ)))

theorem m2_bounded_density_exchange_bound_1039 {N : ℕ} (γ : FiniteRankRDM N) {ρmax : ℝ}
    (hr : 0 < ρmax) (hb : ∀ x, density γ x ≤ ρmax) :
    exchangeMagnitude γ ≤ (1039/1000) * ρmax^(1/3:ℝ) * ∫ x, density γ x :=
  (m2_bounded_density_exchange_bound γ hr hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hr.le _))
    (integral_nonneg (density_nonneg γ)))

private theorem m2_uniform_domain_cost {N : ℕ} (γ : FiniteRankRDM N) {ρ₀ : ℝ}
    (hr : 0 < ρ₀) (hu : ∀ x, density γ x = 0 ∨ density γ x = ρ₀) :
    exchangeMagnitude γ ≤ m2Constant * ∫ x, density γ x ^ (4/3:ℝ) := by
  rw [← uniform_density_moment γ hr hu, ← mul_assoc]
  exact m2_exchange_le γ hr (fun x => (hu x).elim (fun h => h.trans_le hr.le) (·.le))

theorem m2_uniform_domain_exchange_bound {N : ℕ} (γ : FiniteRankRDM N) {ρ₀ : ℝ}
    (hr : 0 < ρ₀) (hu : ∀ x, density γ x = 0 ∨ density γ x = ρ₀) :
    exchangeMagnitude γ ≤ (1038715/1000000) * ∫ x, density γ x ^ (4/3:ℝ) :=
  (m2_uniform_domain_cost γ hr hu).trans (mul_le_mul_of_nonneg_right
    m2_ueg_constant_le_1038715 (integral_nonneg fun x => Real.rpow_nonneg (density_nonneg γ x) _))

theorem m2_uniform_domain_exchange_lt_1039 {N : ℕ} (γ : FiniteRankRDM N) {ρ₀ : ℝ}
    (hr : 0 < ρ₀) (hu : ∀ x, density γ x = 0 ∨ density γ x = ρ₀)
    (hm : 0 < ∫ x, density γ x) :
    exchangeMagnitude γ < (1039/1000) * ∫ x, density γ x ^ (4/3:ℝ) := by
  have hp := mul_pos (Real.rpow_pos_of_pos hr (1/3:ℝ)) hm
  rw [uniform_density_moment γ hr hu] at hp
  exact (m2_uniform_domain_cost γ hr hu).trans_lt (mul_lt_mul_of_pos_right m2_ueg_constant_lt_1039 hp)

theorem m2_uniform_domain_exchange_dirac {N : ℕ} (γ : FiniteRankRDM N) {ρ₀ : ℝ}
    (hr : 0 < ρ₀) (hu : ∀ x, density γ x = 0 ∨ density γ x = ρ₀) :
    exchangeMagnitude γ ≤ (11163/10000) * diracConstant * ∫ x, density γ x ^ (4/3:ℝ) := by
  have hd : 0 < diracConstant := by unfold diracConstant; positivity
  exact (m2_uniform_domain_cost γ hr hu).trans (mul_le_mul_of_nonneg_right
    ((div_lt_iff₀ hd).mp m2_ueg_fx_lt_11163).le
    (integral_nonneg fun x => Real.rpow_nonneg (density_nonneg γ x) _))

end PerdewSunSchurPSD
