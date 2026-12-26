module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJKernelIV.Part1

@[expose] public section



/-
Integer interval arithmetic, matrix enclosures and scaled exponential integrals.
Adapted with changes from OpenAI, openai/math #090 (Apache-2.0),
Triangular/Certificate/{WaveIntervals,MatrixInterval,InverseEnclosure}.lean.
Changes include the precision, the Taylor evaluation and the operator norm proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open MeasureTheory Set Filter
open scoped Topology

namespace LJKernelIV


lemma mem_cisBox {a : RI} {x : ℝ} (hx : a.Mem x) (q : ℤ)
    (hq : |x - 2 * q * Real.pi| ≤ 4) :
    (cisBox a q).Mem (Complex.exp (Complex.I * x)) := by
  let y := x - 2 * q * Real.pi
  let z := CI.mk (RI.point 0) (reduced a q)
  have hz : z.Mem ((y:ℂ) * Complex.I) := by
    have hr := RI.mem_sub hx (RI.mem_mul (RI.mem_point (2*q)) mem_piBox)
    constructor
    · simp [z, RI.point, RI.Mem]
    · simpa [z, reduced, y] using hr
  have hn : ‖(y:ℂ) * Complex.I / ((32:ℕ):ℂ)‖ ≤ 1/8 := by
    simp only [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one,
      Complex.norm_natCast, y]
    norm_num
    linarith
  have h := (CI.mem_taylor (CI.mem_divNat hz (by decide : 0 < (32:ℕ))) 26).2
  have tail := Complex.exp_bound' (n := 27) (x := (y:ℂ) * Complex.I / ((32:ℕ):ℂ))
    (by exact (div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)).trans (by norm_num))
  have he := CI.mem_widen (r := 1) h (tail.trans (by
    calc
      _ ≤ (1/8:ℝ)^27 / (Nat.factorial 27 : ℝ) * 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hn 27) (Nat.cast_nonneg _)) (by norm_num)
      _ ≤ _ := by norm_num [scale]))
  have hs := CI.mem_square he 5
  rw [← Complex.exp_nat_mul] at hs
  have hy : ((↑(2^5:ℕ):ℂ) * ((y:ℂ) * Complex.I / ((32:ℕ):ℂ))) =
      Complex.I * x - (q:ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [y]
    push_cast
    ring
  rw [hy, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one] at hs
  exact hs

lemma mem_cosBox {a : RI} {x : ℝ} (hx : a.Mem x) (q : ℤ)
    (hq : |x - 2 * q * Real.pi| ≤ 4) : (cosBox a q).Mem (Real.cos x) := by
  simpa only [cosBox, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using (mem_cisBox hx q hq).1

lemma mem_sinBox {a : RI} {x : ℝ} (hx : a.Mem x) (q : ℤ)
    (hq : |x - 2 * q * Real.pi| ≤ 4) : (sinBox a q).Mem (Real.sin x) := by
  simpa only [sinBox, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] using (mem_cisBox hx q hq).2

/- Scaled Laplace integrals. -/
noncomputable def integrand (n : ℕ) (x u : ℝ) := Real.exp (-x*u) / (1+u)^n

noncomputable def scaledExpInt (n : ℕ) (x : ℝ) :=
  ∫ u in Ioi (0:ℝ), Real.exp (-x*u) / (1+u)^n

lemma integrand_bounds (n : ℕ) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ integrand n x u ∧ integrand n x u ≤ Real.exp (-x*u) := by
  unfold integrand
  exact ⟨by positivity, div_le_self (Real.exp_pos _).le (one_le_pow₀ (by linarith))⟩

lemma integrand_integrable (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (integrand n x) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).mono'
    (Measurable.aestronglyMeasurable (by unfold integrand; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨ha, hb⟩ := integrand_bounds n x (mem_Ioi.mp hu).le
  rwa [Real.norm_eq_abs, abs_of_nonneg ha]

lemma scaledExpInt_nonneg (n : ℕ) (x : ℝ) : 0 ≤ scaledExpInt n x :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hu => (integrand_bounds n x (mem_Ioi.mp hu).le).1)

lemma scaledExpInt_antitone (n : ℕ) : AntitoneOn (scaledExpInt n) (Ioi 0) := by
  intro x hx y hy h
  refine setIntegral_mono_on (integrand_integrable n hy) (integrand_integrable n hx)
    measurableSet_Ioi ?_
  intro u hu
  have hu' := mem_Ioi.mp hu
  gcongr

lemma scaledExpInt_zero_order {x : ℝ} (hx : 0 < x) : scaledExpInt 0 x = 1 / x := by
  simp only [scaledExpInt, pow_zero, div_one, integral_exp_mul_Ioi (neg_neg_of_pos hx),
    mul_zero, Real.exp_zero, neg_div_neg_eq]

lemma scaledExpInt_le (n : ℕ) {x : ℝ} (hx : 0 < x) : scaledExpInt n x ≤ 1 / x := by
  rw [← scaledExpInt_zero_order hx]
  refine setIntegral_mono_on (integrand_integrable n hx) (integrand_integrable 0 hx)
    measurableSet_Ioi (fun u hu => ?_)
  simpa only [integrand, pow_zero, div_one] using (integrand_bounds n x (mem_Ioi.mp hu).le).2

lemma shift_Ioi (g : ℝ → ℝ) :
    (∫ u in Ioi (0:ℝ), g (1+u)) = ∫ t in Ioi (1:ℝ), g t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi (1:ℝ)).indicator g) 1]
  congr 1
  funext u
  simp [Set.indicator]

lemma scaledExpInt_eq_integral (n : ℕ) (x : ℝ) :
    Real.exp (-x) * scaledExpInt n x = ∫ t in Ioi (1:ℝ), Real.exp (-x*t) / t^n := by
  rw [scaledExpInt, ← integral_const_mul, ← shift_Ioi]
  congr 1
  funext u
  rw [mul_add, mul_one, Real.exp_add, mul_div_assoc]

lemma scaledExpInt_zero {n : ℕ} (hn : 2 ≤ n) : scaledExpInt n 0 = 1 / ((n:ℝ) - 1) := by
  have h := scaledExpInt_eq_integral n 0
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h
  rw [h]
  have hn' : -(n:ℝ) < -1 := by exact_mod_cast (show -(n:ℤ) < -1 by omega)
  refine Eq.trans ?_ ((integral_Ioi_rpow_of_lt hn' zero_lt_one).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Real.rpow_neg (by linarith [mem_Ioi.mp ht] : 0 ≤ t), Real.rpow_natCast, one_div]
  · rw [Real.one_rpow, show -(n:ℝ) + 1 = -((n:ℝ) - 1) by ring, neg_div_neg_eq]

lemma scaledExpInt_doubling (n : ℕ) {y : ℝ} (hy : 0 < y) :
    scaledExpInt n y = (∫ u in (0:ℝ)..1, Real.exp (-y*u) / (1+u)^n) +
      (2:ℝ)^(1 - (n:ℤ)) * Real.exp (-y) * scaledExpInt n (2*y) := by
  have hi := integrand_integrable n hy
  refine (intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi zero_le_one))).symm.trans (congrArg ((∫ u in (0:ℝ)..1, integrand n y u) + ·) ?_)
  rw [← shift_Ioi (integrand n y)]
  have h := integral_comp_mul_left_Ioi' (fun v => integrand n y (1+v)) 0 (by norm_num : (0:ℝ) < 2)
  rw [mul_zero, smul_eq_mul] at h
  rw [← h, scaledExpInt, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext u
  unfold integrand
  rw [show -y * (1+2*u) = -y + -(2*y)*u by ring, Real.exp_add,
    show (1:ℝ) + (1+2*u) = 2 * (1+u) by ring, mul_pow,
    zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, zpow_natCast]
  ring

lemma integrand_deriv (n : ℕ) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (integrand n x) (-x * integrand n x u - (n:ℝ) * integrand (n+1) x u) u := by
  have ht : 0 < 1 + u := by linarith
  unfold integrand
  convert (((hasDerivAt_id' u).const_mul (-x)).exp.div
    (((hasDerivAt_id' u).const_add 1).pow n) (by simp only [Pi.pow_apply]; positivity)) using 1
  simp only [Pi.pow_apply]
  cases n with
  | zero => simp [mul_comm]
  | succ n =>
    rw [Nat.succ_sub_one]
    simp only [pow_succ, Nat.cast_succ]
    field_simp

lemma scaledExpInt_ibp (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x * scaledExpInt n x + (n:ℝ) * scaledExpInt (n+1) x = 1 := by
  have h₁ := (integrand_integrable n hx).const_mul (-x)
  have h₂ := (integrand_integrable (n+1) hx).const_mul (n:ℝ)
  have hlim : Tendsto (integrand n x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hx) tendsto_id))
    · filter_upwards [Ici_mem_atTop (0:ℝ)] with u hu using (integrand_bounds n x hu).1
    · filter_upwards [Ici_mem_atTop (0:ℝ)] with u hu using (integrand_bounds n x hu).2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hu => integrand_deriv n x hu) (h₁.sub h₂) hlim
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul] at h
  simp only [integrand, mul_zero, Real.exp_zero, add_zero, one_pow, div_one] at h
  unfold scaledExpInt
  linarith

lemma scaledExpInt_antitone_zero {n : ℕ} (hn : 2 ≤ n) :
    AntitoneOn (scaledExpInt n) (Ici 0) := by
  intro x hx y hy hxy
  rcases (mem_Ici.mp hx).eq_or_lt with hx' | hx'
  · subst x
    rcases hxy.eq_or_lt with rfl | hy'
    · exact le_rfl
    have hi : IntegrableOn (integrand n 0) (Ioi 0) := by
      by_contra h
      have hz : scaledExpInt n 0 = 0 := integral_undef h
      rw [scaledExpInt_zero hn] at hz
      exact (by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                exact div_pos zero_lt_one (by linarith : (0:ℝ) < n - 1) : 0 < 1 / ((n:ℝ)-1)).ne' hz
    refine setIntegral_mono_on (integrand_integrable n hy') hi measurableSet_Ioi ?_
    intro u hu
    have hu' := mem_Ioi.mp hu
    gcongr
  · exact scaledExpInt_antitone n hx' (hx'.trans_le hxy) hxy

lemma unscaled_integrable (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x*t) / t^n) (Ioi 1) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 1).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := mem_Ioi.mp ht
  have ht0 : 0 < t := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_le_self (Real.exp_pos _).le (one_le_pow₀ ht'.le)

lemma hasDerivAt_unscaled_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.exp (-y) * scaledExpInt (n+1) y)
      (-(Real.exp (-x) * scaledExpInt n x)) x := by
  simp_rw [scaledExpInt_eq_integral, ← integral_neg]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1:ℝ)))
    (F := fun y t : ℝ => Real.exp (-y*t) / t^(n+1))
    (F' := fun y t : ℝ => -(Real.exp (-y*t) / t^n))
    (Ioi_mem_nhds (show x/2 < x by linarith))
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop))
    (unscaled_integrable (n+1) hx)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (bound := fun t => Real.exp (-(x/2)*t) / t^n)
  refine (h ?_ (unscaled_integrable n (by positivity)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have ht' : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    have hy' := mem_Ioi.mp hy
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y _
    have ht' : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    convert ((((hasDerivAt_id' y).neg.mul_const t).exp).div_const (t^(n+1))) using 1
    simp only [Pi.neg_apply, pow_succ]
    field_simp

lemma hasDerivAt_unscaled {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.exp (-y) * scaledExpInt n y)
      (-(Real.exp (-x) * scaledExpInt (n-1) x)) x := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hasDerivAt_unscaled_succ (n-1) hx

lemma hasDerivAt_unscaled_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.exp (-y) * scaledExpInt 1 y) (-Real.exp (-x) / x) x := by
  simpa only [scaledExpInt_zero_order hx, mul_one_div, neg_div] using hasDerivAt_unscaled_succ 0 hx

/- The nested form of integration by parts is used for computation.
Expanding it gives adjacent partial sums with an explicit remainder. -/
noncomputable def asymSum (n K : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range K, (-1:ℝ)^j * n.ascFactorial j / x^(j+1)

lemma scaledExpInt_remainder (n K : ℕ) {x : ℝ} (hx : 0 < x) :
    scaledExpInt n x = asymSum n K x +
      (-1:ℝ)^K * n.ascFactorial K / x^K * scaledExpInt (n+K) x := by
  induction K with
  | zero => simp [asymSum]
  | succ K ih =>
    rw [ih, asymSum, asymSum, Finset.sum_range_succ, Nat.ascFactorial_succ]
    push_cast
    rw [pow_succ, pow_succ, ← Nat.add_assoc]
    have h := scaledExpInt_ibp (n+K) hx
    push_cast at h
    field_simp
    linear_combination ((-1:ℝ)^K * n.ascFactorial K) * h

lemma scaledExpInt_bracket (n K : ℕ) {x : ℝ} (hx : 0 < x) :
    scaledExpInt n x ∈ uIcc (asymSum n K x) (asymSum n (K+1) x) := by
  have h₁ := scaledExpInt_nonneg (n+K) x
  have h₂ := scaledExpInt_le (n+K) hx
  let c := (-1:ℝ)^K * n.ascFactorial K / x^K
  have hs : asymSum n (K+1) x = asymSum n K x + c * (1 / x) := by
    unfold asymSum c
    rw [Finset.sum_range_succ, pow_succ]
    ring
  rw [hs, scaledExpInt_remainder n K hx, mem_uIcc]
  rcases le_total 0 c with h | h
  · left
    exact ⟨le_add_of_nonneg_right (mul_nonneg h h₁), add_le_add_right
      (mul_le_mul_of_nonneg_left h₂ h) _⟩
  · right
    exact ⟨add_le_add_right (mul_le_mul_of_nonpos_left h₂ h) _,
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h h₁)⟩

lemma scaledExpInt_error (n K : ℕ) {x : ℝ} (hx : 0 < x) :
    |scaledExpInt n x - asymSum n K x| ≤ (n.ascFactorial K:ℝ) / x^(K+1) := by
  rw [scaledExpInt_remainder n K hx, add_sub_cancel_left, abs_mul, abs_div, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by positivity : 0 < x^K), abs_of_nonneg (scaledExpInt_nonneg _ _), pow_succ]
  exact (mul_le_mul_of_nonneg_left (scaledExpInt_le (n+K) hx)
    (by positivity : 0 ≤ (n.ascFactorial K:ℝ) / x^K)).trans_eq (by ring)

lemma scaledExpInt_six_error {x : ℝ} (hx : 100 ≤ x) :
    |scaledExpInt 6 x - asymSum 6 94 x| ≤ 778 / 10^39 := by
  refine (scaledExpInt_error 6 94 (by linarith : 0 < x)).trans ?_
  calc
    _ ≤ ((6:ℕ).ascFactorial 94:ℝ) / 100^(94+1) := by gcongr
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by decide +kernel :
        (6:ℕ).ascFactorial 94 * 10^39 ≤ 778 * 100^(94+1))

def asymBox (a : RI) (n : ℕ) : ℕ → RI
  | 0 => ⟨0, a.invPos.hi⟩
  | k+1 =>
    ((RI.point 1).sub ((RI.point n).mul (asymBox a (n+1) k))).mul a.invPos

lemma mem_asymBox {a : RI} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.lo) (n K : ℕ) :
    (asymBox a n K).Mem (scaledExpInt n x) := by
  have h := RI.pos_of_lo_pos hx ha
  have hi := RI.mem_invPos hx ha
  induction K generalizing n with
  | zero =>
    constructor
    · simpa only [asymBox, Int.cast_zero] using mul_nonneg scale_pos.le (scaledExpInt_nonneg n x)
    · exact (mul_le_mul_of_nonneg_left (by simpa only [one_div] using scaledExpInt_le n h)
        scale_pos.le).trans hi.2
  | succ k ih =>
    have he : scaledExpInt n x = (1 - n * scaledExpInt (n+1) x) * x⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff h.ne']
      linarith [scaledExpInt_ibp n h]
    rw [he]
    simpa only [asymBox, Int.cast_one, Int.cast_natCast] using
      RI.mem_mul (RI.mem_sub (RI.mem_point 1) (RI.mem_mul (RI.mem_point n) (ih (n+1)))) hi

/- Midpoint Taylor quadrature for order one. In a cell with centre m,
put t = 2N(m-u), z = y/(2N), d = 2N(1+m). We integrate
exp(-ym) exp(zt)/(d-t) on [-1,1]. The recurrence is exact polynomial
division through the selected degree. Its last coefficient and the
exponential tail give an a posteriori uniform bound on the residual. -/
def momentBox (k : ℕ) (b : RI) : RI :=
  if k % 2 = 0 then (b.add b).divNat (k+1) else RI.point 0

def midState (d : ℕ) (z : RI) : ℕ → RI × RI × RI
  | 0 =>
    let b := RI.rat 1 d
    (RI.point 1, b, momentBox 0 b)
  | k+1 =>
    let p := midState d z k
    let e := (p.1.mul z).divNat (k+1)
    let b := (e.add p.2.1).divNat d
    (e, b, p.2.2.add (momentBox (k+1) b))

def midBox (d : ℕ) (z : RI) : RI :=
  let p := midState d z 81
  p.2.2.widen (2 * (1 + p.2.1.abs.hi))

def cellBox (N i : ℕ) (a : RI) : RI :=
  let z := a.divNat (2*N)
  ((expBox z.neg 6).pow (2*i+1)).mul (midBox (2*N + (2*i+1)) z)

def baseQuad (N : ℕ) (a : RI) : RI := RI.rangeSum (fun i => cellBox N i a) N

noncomputable def midCoeff (d : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => 1 / d
  | k+1 => (z^(k+1) / ((k+1).factorial:ℝ) + midCoeff d z k) / d

noncomputable def midPoly (d : ℕ) (z : ℝ) (k : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (k+1), midCoeff d z j * t^j

lemma mem_momentBox {b : RI} {x : ℝ} (hx : b.Mem x) (k : ℕ) :
    (momentBox k b).Mem (∫ t in (-1:ℝ)..1, x * t^k) := by
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, pow_succ,
    neg_one_pow_eq_ite, momentBox]
  simp only [Nat.even_iff]
  split_ifs with h
  · convert RI.mem_divNat (RI.mem_add hx hx) (Nat.succ_pos k) using 1
    push_cast
    ring
  · simpa using RI.mem_point 0

lemma mem_midState {a : RI} {z : ℝ} (hz : a.Mem z) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (midState d a k).1.Mem (z^k / k.factorial) ∧
    (midState d a k).2.1.Mem (midCoeff d z k) ∧
    (midState d a k).2.2.Mem (∫ t in (-1:ℝ)..1, midPoly d z k t) := by
  suffices h : (midState d a k).1.Mem (z^k / k.factorial) ∧
      (midState d a k).2.1.Mem (midCoeff d z k) ∧
      (midState d a k).2.2.Mem (∑ j ∈ Finset.range (k+1),
        ∫ t in (-1:ℝ)..1, midCoeff d z j * t^j) by
    unfold midPoly
    rw [intervalIntegral.integral_finsetSum (f := fun j t => midCoeff d z j * t^j)
      (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact h
  induction k with
  | zero =>
    have hb : (RI.rat 1 d).Mem (midCoeff d z 0) := by
      simpa only [midCoeff, Int.cast_one] using RI.mem_rat 1 d hd
    refine ⟨by simpa [midState] using RI.mem_point 1, hb, ?_⟩
    rw [Finset.sum_range_one]
    exact mem_momentBox hb 0
  | succ k ih =>
    have he : ((midState d a k).1.mul a |>.divNat (k+1)).Mem
        (z^(k+1) / (Nat.factorial (k+1):ℝ)) := by
      convert RI.mem_divNat (RI.mem_mul ih.1 hz) (Nat.succ_pos k) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    have hb : (midState d a (k+1)).2.1.Mem (midCoeff d z (k+1)) :=
      RI.mem_divNat (RI.mem_add he ih.2.1) hd
    rw [Finset.sum_range_succ]
    exact ⟨he, hb, RI.mem_add ih.2.2 (mem_momentBox hb _)⟩

lemma midPoly_residual {d : ℕ} (hd : 0 < d) (z t : ℝ) (k : ℕ) :
    ((d:ℝ)-t) * midPoly d z k t =
      (∑ j ∈ Finset.range (k+1), (z*t)^j / j.factorial) - midCoeff d z k * t^(k+1) := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  induction k with
  | zero =>
    simp [midPoly, midCoeff]
    field_simp
  | succ k ih =>
    have he : midPoly d z (k+1) t = midPoly d z k t + midCoeff d z (k+1) * t^(k+1) :=
      Finset.sum_range_succ _ _
    rw [he, mul_add, ih, Finset.sum_range_succ _ (k+1), midCoeff, mul_pow, pow_succ t (k+1)]
    field_simp
    ring

lemma midPoly_error {d : ℕ} (hd : 2 ≤ d) {z t : ℝ} (hz : |z| ≤ 8) (ht : |t| ≤ 1) :
    |Real.exp (z*t) / ((d:ℝ)-t) - midPoly d z 81 t| ≤
      1 / (scale:ℝ) + |midCoeff d z 81| := by
  have hdt : 1 ≤ (d:ℝ) - t := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith [(abs_le.mp ht).2]
  have hdt' : 0 < (d:ℝ)-t := by linarith
  have hzt : |z*t| ≤ 8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hz
  have he := exp_tail (m := 82) hzt (by norm_num)
  have hb : (8:ℝ)^82 / (Nat.factorial 82 : ℝ) * 2 ≤ 1 / (scale:ℝ) := by norm_num [scale]
  rw [div_sub' hdt'.ne', midPoly_residual (by omega : 0 < d), sub_sub_eq_add_sub,
    add_sub_right_comm, abs_div, abs_of_pos hdt']
  refine (div_le_self (abs_nonneg _) hdt).trans ((abs_add_le _ _).trans (add_le_add
    (he.trans hb) ?_))
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

lemma mem_midBox {a : RI} {z : ℝ} (ha : a.Mem z) {d : ℕ} (hd : 2 ≤ d)
    (hz : |z| ≤ 8) :
    (midBox d a).Mem (∫ t in (-1:ℝ)..1, Real.exp (z*t) / ((d:ℝ)-t)) := by
  have hs := mem_midState ha (show 0 < d by omega) 81
  apply RI.mem_widen hs.2.2
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hg : IntervalIntegrable (fun t => Real.exp (z*t) / ((d:ℝ)-t)) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (g := fun t : ℝ => (d:ℝ) - t) (by fun_prop) (by fun_prop)
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    exact ne_of_gt (by linarith [ht.2])
  have hp : IntervalIntegrable (midPoly d z 81) volume (-1) 1 :=
    Continuous.intervalIntegrable (by unfold midPoly; fun_prop) _ _
  rw [← intervalIntegral.integral_sub hg hp, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / (scale:ℝ) +
    |midCoeff d z 81|) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    rw [Real.norm_eq_abs]
    exact midPoly_error hd hz (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  · push_cast
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 1 - -1)]
    rw [mul_div_assoc, add_div]
    linarith [RI.abs_bound hs.2.1]

lemma quad_cell_identity (y : ℝ) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (∫ u in (i:ℝ)/N..((i+1:ℕ):ℝ)/N, integrand 1 y u) =
    Real.exp (-(y / ((2*N:ℕ):ℝ))) ^ (2*i+1) *
      ∫ t in (-1:ℝ)..1, Real.exp (y / ((2*N:ℕ):ℝ) * t) / (((2*N+(2*i+1):ℕ):ℝ)-t) := by
  let m := (2 * (i:ℝ)+1) / (2*N)
  have hc : m + 1 / (-(2*(N:ℝ))) = (i:ℝ) / N := by
    dsimp [m]; field_simp; ring
  have hd : m + (-1) / (-(2*(N:ℝ))) = ((i+1:ℕ):ℝ) / N := by
    dsimp [m]; push_cast; field_simp; ring
  have h := intervalIntegral.inv_smul_integral_comp_add_div
    (a := 1) (b := -1) (integrand 1 y) (-(2*(N:ℝ))) m
  rw [hc, hd, smul_eq_mul, intervalIntegral.integral_symm, inv_neg, neg_mul_neg] at h
  rw [← h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  unfold integrand
  rw [pow_one, ← Real.exp_nat_mul, ← mul_div_assoc (Real.exp _), ← Real.exp_add]
  push_cast
  have he : -y * (m + t / -(2 * (N:ℝ))) =
      (2 * (i:ℝ) + 1) * -(y / (2*N)) + y / (2*N) * t := by
    dsimp [m]
    ring
  rw [he]
  dsimp only [m]
  rw [← div_eq_inv_mul, ← div_mul_eq_div_div]
  congr 1
  field_simp
  ring

lemma mem_cellBox {a : RI} {y : ℝ} (ha : a.Mem y) {N : ℕ} (hN : 0 < N)
    (hy : |y / ((2*N:ℕ):ℝ)| ≤ 8) (i : ℕ) :
    (cellBox N i a).Mem (∫ u in (i:ℝ)/N..((i+1:ℕ):ℝ)/N, integrand 1 y u) := by
  rw [quad_cell_identity y hN i]
  have hz := RI.mem_divNat ha (by positivity : 0 < 2*N)
  have he := mem_expBox (RI.mem_neg hz) 6 (by rw [abs_neg]; norm_num only [show (2:ℝ)^6 / 8 = 8 by norm_num]; exact hy)
  exact RI.mem_mul (RI.mem_pow he _) (mem_midBox hz (by omega) hy)

/-- Composite midpoint quadrature on [0,1]. The enclosure includes
both the integrated Taylor remainder and all integer rounding errors. -/
lemma mem_baseQuad {a : RI} {y : ℝ} (ha : a.Mem y) {N : ℕ} (hN : 0 < N)
    (hy : |y| ≤ 16 * N) :
    (baseQuad N a).Mem (∫ u in (0:ℝ)..1, integrand 1 y u) := by
  have hz : |y / ((2*N:ℕ):ℝ)| ≤ 8 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < ((2*N:ℕ):ℝ)), div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hi (i : ℕ) (_ : i < N) :
      IntervalIntegrable (integrand 1 y) volume ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N) := by
    apply ContinuousOn.intervalIntegrable
    unfold integrand
    apply ContinuousOn.div (f := fun u : ℝ => Real.exp (-y*u)) (g := fun u : ℝ => (1+u)^1) (by fun_prop) (by fun_prop)
    intro t ht
    have ht' : 0 ≤ t := (le_min (by positivity) (by positivity)).trans ht.1
    exact ne_of_gt (by positivity)
  have h := RI.mem_rangeSum (mem_cellBox ha hN hz) N
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)/N) hi,
    Nat.cast_zero, zero_div, div_self (by positivity : (N:ℝ) ≠ 0)] at h
  exact h

noncomputable def shortIntegral (n : ℕ) (y : ℝ) :=
  ∫ u in (0:ℝ)..1, integrand n y u

lemma shortIntegral_recurrence (n : ℕ) {y : ℝ} (hy : 0 < y) :
    shortIntegral (n+2) y =
      (1 - Real.exp (-y) / 2^(n+1) - y * shortIntegral (n+1) y) / ((n+1:ℕ):ℝ) := by
  have split (k : ℕ) : shortIntegral (k+1) y =
      scaledExpInt (k+1) y - (Real.exp (-y) / 2^k) * scaledExpInt (k+1) (2*y) := by
    rw [scaledExpInt_doubling _ hy, Nat.cast_succ, show (1:ℤ) - ((k:ℤ)+1) = -k by ring,
      zpow_neg, zpow_natCast, div_eq_inv_mul]
    exact (add_sub_cancel_right _ _).symm
  rw [split (n+1), split n, eq_div_iff (by positivity), pow_succ]
  have h₁ := scaledExpInt_ibp (n+1) hy
  have h₂ := scaledExpInt_ibp (n+1) (show 0 < 2*y by positivity)
  linear_combination h₁ - (Real.exp (-y) / (2^n * 2)) * h₂

def quadSucc (a : RI) (N : ℕ) : ℕ → RI
  | 0 => baseQuad N a
  | k+1 =>
    let boundary := (expBox a.neg).divNat (2^(k+1))
    (((RI.point 1).sub boundary).sub (a.mul (quadSucc a N k))).divNat (k+1)

/-- Order n ≥ 1. Higher orders use integration by parts on the finite interval. -/
def quadBox (n N : ℕ) (a : RI) := quadSucc a N (n-1)

lemma mem_quadBox {a : RI} {y : ℝ} (ha : a.Mem y) (hy : 0 < y)
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (hm : y ≤ 16 * N) (he : y ≤ 128) :
    (quadBox n N a).Mem (∫ u in (0:ℝ)..1, Real.exp (-y*u) / (1+u)^n) := by
  cases n with
  | zero => omega
  | succ k =>
    change (quadSucc a N k).Mem (shortIntegral (k+1) y)
    clear hn
    induction k with
    | zero => exact mem_baseQuad ha hN (by rwa [abs_of_pos hy])
    | succ k ih =>
      rw [shortIntegral_recurrence k hy]
      have hb := RI.mem_divNat (mem_expBox (RI.mem_neg ha) 10
        (by rw [abs_neg, abs_of_pos hy]; norm_num; exact he)) (by positivity : 0 < 2^(k+1))
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hb
      exact RI.mem_divNat (RI.mem_sub (RI.mem_sub (by simpa only [Int.cast_one] using RI.mem_point 1)
        hb) (RI.mem_mul ha ih)) (Nat.succ_pos k)

/-- For a very small positive argument, rounding the lower endpoint may
give zero. Intersect the last doubled interval with the proved lower bound
before taking reciprocals. -/
def scaledPositive (n : ℕ) : ℕ → RI → RI
  | 0, a => asymBox (a.imax (RI.point 100)) n 94
  | k+1, a =>
    (quadBox n 8 a).add (((expBox a.neg).mul
      (scaledPositive n k (a.add a))).divNat (2^(n-1)))

lemma mem_scaledPositive {n : ℕ} (hn : 0 < n) (steps : ℕ) {a : RI} {x : ℝ}
    (ha : a.Mem x) (hx : 0 < x) (hl : 100 ≤ 2^steps*x)
    (hu : steps = 0 ∨ 2^steps*x ≤ 200) :
    (scaledPositive n steps a).Mem (scaledExpInt n x) := by
  induction steps generalizing a x with
  | zero =>
    simp only [pow_zero, one_mul] at hl
    have hm := RI.mem_max ha (RI.mem_point 100)
    rw [Int.cast_ofNat, max_eq_left hl] at hm
    exact mem_asymBox hm (lt_of_lt_of_le (by decide +kernel : 0 < (RI.point 100).lo)
      (le_max_right _ _)) _ _
  | succ k ih =>
    have hu' := hu.resolve_left (Nat.succ_ne_zero k)
    rw [pow_succ, mul_assoc] at hu' hl
    have h₀ : x ≤ 100 := by
      have : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      nlinarith
    have hh := RI.mem_add ha ha
    rw [← two_mul] at hh
    have htail := ih hh (by positivity) hl (.inr hu')
    have hq := mem_quadBox ha hx hn (by decide : 0 < 8) (by norm_num; linarith) (by linarith)
    have he := mem_expBox (RI.mem_neg ha) 10 (by rw [abs_neg, abs_of_pos hx]; norm_num; linarith)
    rw [scaledExpInt_doubling n hx]
    apply RI.mem_add hq
    convert RI.mem_divNat (RI.mem_mul he htail) (by positivity : 0 < 2^(n-1)) using 1
    rw [show (1:ℤ) - n = -((n-1:ℕ):ℤ) by omega, zpow_neg, zpow_natCast, Nat.cast_pow,
      Nat.cast_ofNat, div_eq_inv_mul, mul_assoc]

def scaledExpIntBox (n steps : ℕ) (a : RI) : RI :=
  if a.hi = 0 then RI.rat 1 (n-1) else scaledPositive n steps a

lemma mem_scaledExpIntBox {n : ℕ} (hn : 0 < n) (steps : ℕ) {a : RI} {x : ℝ}
    (ha : a.Mem x) (hx : 0 < x) (hl : 100 ≤ 2^steps*x)
    (hu : steps = 0 ∨ 2^steps*x ≤ 200) :
    (scaledExpIntBox n steps a).Mem (scaledExpInt n x) := by
  have hp : (0:ℝ) < a.hi := (mul_pos scale_pos hx).trans_le ha.2
  have h : a.hi ≠ 0 := by exact_mod_cast hp.ne'
  rw [scaledExpIntBox, ite_eq_right h]
  exact mem_scaledPositive hn steps ha hx hl hu

lemma mem_scaledExpIntBox_zero {n : ℕ} (hn : 2 ≤ n) (steps : ℕ) :
    (scaledExpIntBox n steps (RI.point 0)).Mem (scaledExpInt n 0) := by
  rw [scaledExpInt_zero hn, scaledExpIntBox, ite_eq_left (by simp [RI.point])]
  simpa only [Int.cast_one, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] using
    RI.mem_rat 1 (n-1) (by omega)

/-- Every positive input has a least doubling count. Its validity does
not depend on the resolution of the fixed-point grid. -/
lemma exists_scaledExpIntBox {a : RI} {x : ℝ} (ha : a.Mem x) (hx : 0 < x) :
    ∃ k : ℕ, 100 ≤ 2^k*x ∧ (∀ j < k, 2^j*x < 100) ∧
      ∀ n : ℕ, 0 < n → (scaledExpIntBox n k a).Mem (scaledExpInt n x) := by
  have h : ∃ k : ℕ, 100 ≤ 2^k*x := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (100/x) (by norm_num : (1:ℝ) < 2)
    exact ⟨k, ((div_lt_iff₀ hx).mp hk).le⟩
  have hm : ∀ j < Nat.find h, 2^j*x < 100 :=
    fun j hj => lt_of_not_ge (Nat.find_min h hj)
  refine ⟨Nat.find h, Nat.find_spec h, hm, fun n hn =>
    mem_scaledExpIntBox hn _ ha hx (Nat.find_spec h) ?_⟩
  by_cases hk : Nat.find h = 0
  · exact .inl hk
  · right
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hk, pow_succ]
    linarith [hm k (by omega)]

/-- Turn endpoint evaluations into an enclosure for the whole input interval. -/
lemma scaledExpInt_endpoint_bound {n : ℕ} {a l r : RI} {x : ℝ} (ha : a.Mem x)
    (hlo : 0 < a.lo)
    (hl : l.Mem (scaledExpInt n ((a.lo:ℝ) / scale)))
    (hr : r.Mem (scaledExpInt n ((a.hi:ℝ) / scale))) :
    (RI.mk r.lo l.hi).Mem (scaledExpInt n x) := by
  have h₁ : 0 < (a.lo:ℝ) / scale := div_pos (by exact_mod_cast hlo) scale_pos
  have h₂ := RI.pos_of_lo_pos ha hlo
  have h₃ := h₂.trans_le (RI.le_upper ha)
  exact ⟨hr.1.trans (mul_le_mul_of_nonneg_left
    (scaledExpInt_antitone n h₂ h₃ (RI.le_upper ha)) scale_pos.le),
    (mul_le_mul_of_nonneg_left (scaledExpInt_antitone n h₁ h₂ (RI.lower_le ha))
      scale_pos.le).trans hl.2⟩

end LJKernelIV
