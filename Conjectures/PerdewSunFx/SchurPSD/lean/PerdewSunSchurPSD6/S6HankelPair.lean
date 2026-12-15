import PerdewSunSchurPSD6.S6GaussianMoment
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ComplexConjugate ENNReal Topology
namespace PerdewSunSchurPSD6

/-- Gaussian feature of width `p` and radial order `m`, in precision form
`(1/(4p))^m ‖k‖^{2m} e^{-‖k‖²/(4p)}`. -/
def hFeature6 (p : ℝ) (m : ℕ) (k : PerdewSunSchurPSD.Space) : ℝ :=
  (1/(4*p))^m * ((‖k‖^2)^m * Real.exp (-(1/(4*p))*‖k‖^2))

/-- All-order Hermite–Gaussian single profile `(p/π)^{3/2} d!L_d^{(1/2)}(p r²) e^{-p r²}`. -/
def hermiteSingle6 (p : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  (p/Real.pi)^(3/2:ℝ) * (lag m).eval (p*r^2) * Real.exp (-(p*r^2))

/-- All-order Hermite–Gaussian pair profile: combined width `pq/(p+q)` and order `m+n`, weighted
by `(q/(p+q))^m (p/(p+q))^n`.  At `p = q` the weight is exactly `2^{-(m+n)}` and the width `p/2`. -/
def hermitePair6 (p q : ℝ) (m n : ℕ) (r : ℝ) : ℝ :=
  (q/(p+q))^m * (p/(p+q))^n * hermiteSingle6 (p*q/(p+q)) (m+n) r

theorem hFeature6_shape (v : ℝ) (d : ℕ) (k : PerdewSunSchurPSD.Space) :
    (‖k‖^2/(4*v))^d * Real.exp (-(‖k‖^2/(4*v))) = hFeature6 v d k := by
  rw [hFeature6, show ‖k‖^2/(4*v) = (1/(4*v))*‖k‖^2 by ring, mul_pow, neg_mul, mul_assoc]

theorem hFeature6_int {p : ℝ} (hp : 0 < p) (m : ℕ) : Integrable (hFeature6 p m) := by
  have h := (gauss_int m (b := 1/(4*p)) (by positivity)).const_mul ((1/(4*p))^m)
  exact h

/-- **Confluent product law.**  Two Gaussian features multiply to a single feature at the combined
width `pq/(p+q)` with weight `(q/(p+q))^m (p/(p+q))^n`; the identity is uniform in `p = q`. -/
theorem hFeature6_pair {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ)
    (k : PerdewSunSchurPSD.Space) :
    hFeature6 p m k * hFeature6 q n k =
      ((q/(p+q))^m * (p/(p+q))^n) * hFeature6 (p*q/(p+q)) (m+n) k := by
  have e (v : ℝ) (d : ℕ) : hFeature6 v d k =
      (1/(4*v)*‖k‖^2)^d * Real.exp (-(1/(4*v))*‖k‖^2) := by
    rw [hFeature6, mul_pow, mul_assoc]
  rw [e, e, e, mul_mul_mul_comm, ← Real.exp_add, pow_add, ← mul_assoc,
    mul_mul_mul_comm ((_/_)^m) ((_/_)^n), ← mul_pow, ← mul_pow]
  congr 2
  all_goals try congr 1
  all_goals field_simp
  ring

theorem hFeature6_pair_integrable {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ) :
    Integrable (fun k : PerdewSunSchurPSD.Space => hFeature6 p m k * hFeature6 q n k) := by
  have hc : ∀ k : PerdewSunSchurPSD.Space, hFeature6 p m k * hFeature6 q n k
      = ((q/(p+q))^m * (p/(p+q))^n) * hFeature6 (p*q/(p+q)) (m+n) k :=
    fun k => hFeature6_pair hp hq m n k
  simp_rw [hc]
  exact (hFeature6_int (by positivity : (0:ℝ) < p*q/(p+q)) (m+n)).const_mul _

theorem hFeature6_pair_cos_int {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ)
    (w : PerdewSunSchurPSD.Space) :
    Integrable (fun k : PerdewSunSchurPSD.Space =>
      hFeature6 p m k * hFeature6 q n k * Real.cos ⟪w,k⟫) := by
  have hc : ∀ k : PerdewSunSchurPSD.Space, hFeature6 p m k * hFeature6 q n k
      = ((q/(p+q))^m * (p/(p+q))^n) * hFeature6 (p*q/(p+q)) (m+n) k :=
    fun k => hFeature6_pair hp hq m n k
  simp_rw [hc]
  have hf : Integrable (fun k : PerdewSunSchurPSD.Space =>
      ((q/(p+q))^m * (p/(p+q))^n) * hFeature6 (p*q/(p+q)) (m+n) k) :=
    (hFeature6_int (by positivity : (0:ℝ) < p*q/(p+q)) (m+n)).const_mul _
  exact hf.mul_bdd (by fun_prop) (Filter.Eventually.of_forall fun k => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

theorem hFeature6_pair_sin_int {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ)
    (w : PerdewSunSchurPSD.Space) :
    Integrable (fun k : PerdewSunSchurPSD.Space =>
      hFeature6 p m k * hFeature6 q n k * Real.sin ⟪w,k⟫) := by
  have hc : ∀ k : PerdewSunSchurPSD.Space, hFeature6 p m k * hFeature6 q n k
      = ((q/(p+q))^m * (p/(p+q))^n) * hFeature6 (p*q/(p+q)) (m+n) k :=
    fun k => hFeature6_pair hp hq m n k
  simp_rw [hc]
  have hf : Integrable (fun k : PerdewSunSchurPSD.Space =>
      ((q/(p+q))^m * (p/(p+q))^n) * hFeature6 (p*q/(p+q)) (m+n) k) :=
    (hFeature6_int (by positivity : (0:ℝ) < p*q/(p+q)) (m+n)).const_mul _
  exact hf.mul_bdd (by fun_prop) (Filter.Eventually.of_forall fun k => by
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

/-- **All-order single Hankel transform.**  For every order `d` the cosine Hankel transform of the
Gaussian feature of width `p` is `hermiteSingle6 p d` (frozen `hermite_fourier` covers only
`d ≤ 4`). -/
theorem hermite_fourier_all {p : ℝ} (hp : 0 < p) (m : ℕ) (w : PerdewSunSchurPSD.Space) :
    (∫ k : PerdewSunSchurPSD.Space,
        ((‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p)))) * Real.cos ⟪w,k⟫) /
      (2*Real.pi)^3 = hermiteSingle6 p m ‖w‖ := by
  have e (k : PerdewSunSchurPSD.Space) :
      (‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p))) * Real.cos ⟪w,k⟫ =
        (1/(4*p))^m * ((‖k‖^2)^m * Real.exp (-(1/(4*p))*‖k‖^2) * Real.cos ⟪w,k⟫) := by
    rw [show ‖k‖^2/(4*p) = (1/(4*p))*‖k‖^2 by ring, mul_pow, neg_mul]
    ring
  simp_rw [e]
  rw [integral_const_mul, gaussian_moment_cos w m (b := 1/(4*p)) (by positivity), gaussMoment,
    show ‖w‖^2/(4*(1/(4*p))) = p*‖w‖^2 by field_simp,
    show Real.pi/(1/(4*p)) = (2*Real.pi)^2 * (p/Real.pi) by field_simp; ring,
    Real.mul_rpow (by positivity) (by positivity)]
  have h : ((2*Real.pi)^2)^(3/2:ℝ) = (2*Real.pi)^3 := by
    rw [← Real.rpow_natCast (2*Real.pi) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h, hermiteSingle6, inv_pow]
  field_simp

/-- Degree-`6` single Hankel transform (the `d ≤ 6` single branch of the certificate). -/
theorem hermite_fourier_six {p : ℝ} (hp : 0 < p) (m : ℕ) (_hm : m ≤ 6)
    (w : PerdewSunSchurPSD.Space) :
    (∫ k : PerdewSunSchurPSD.Space,
        ((‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p)))) * Real.cos ⟪w,k⟫) /
      (2*Real.pi)^3 = hermiteSingle6 p m ‖w‖ :=
  hermite_fourier_all hp m w

/-- **All-order pair Hankel transform, including the confluent case.**  For all widths `p, q > 0`
and all orders with `m + n ≤ 12` — with no side condition excluding `p = q` — the product feature
transforms to `hermitePair6 p q m n`. -/
theorem hermite_pair_fourier {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ)
    (_hmn : m + n ≤ 12) (w : PerdewSunSchurPSD.Space) :
    (∫ k : PerdewSunSchurPSD.Space,
        ((‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p)))) *
          ((‖k‖^2/(4*q))^n * Real.exp (-(‖k‖^2/(4*q)))) * Real.cos ⟪w,k⟫) /
      (2*Real.pi)^3 = hermitePair6 p q m n ‖w‖ := by
  have hs : 0 < p*q/(p+q) := by positivity
  have e (k : PerdewSunSchurPSD.Space) :
      ((‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p)))) *
          ((‖k‖^2/(4*q))^n * Real.exp (-(‖k‖^2/(4*q)))) * Real.cos ⟪w,k⟫ =
        ((q/(p+q))^m * (p/(p+q))^n) *
          (((‖k‖^2/(4*(p*q/(p+q))))^(m+n) *
            Real.exp (-(‖k‖^2/(4*(p*q/(p+q)))))) * Real.cos ⟪w,k⟫) := by
    rw [hFeature6_shape p m k, hFeature6_shape q n k,
      hFeature6_shape (p*q/(p+q)) (m+n) k, hFeature6_pair hp hq m n k]
    ring
  simp_rw [e]
  have hsingle := hermite_fourier_all hs (m+n) w
  simp only [hermitePair6]
  rw [integral_const_mul, mul_div_assoc, hsingle]

/-- **Confluent equal-width pair transform.**  At `p = q` the product weight is exactly
`2^{-(m+n)}` and the combined width is `s = p/2`. -/
theorem hermite_pair_fourier_confluent {p : ℝ} (hp : 0 < p) (m n : ℕ) (_hmn : m + n ≤ 12)
    (w : PerdewSunSchurPSD.Space) :
    (∫ k : PerdewSunSchurPSD.Space,
        ((‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p)))) *
          ((‖k‖^2/(4*p))^n * Real.exp (-(‖k‖^2/(4*p)))) * Real.cos ⟪w,k⟫) /
      (2*Real.pi)^3 = (2:ℝ)^(-((m+n:ℕ):ℤ)) * hermiteSingle6 (p/2) (m+n) ‖w‖ := by
  have h := hermite_pair_fourier hp hp m n _hmn w
  have hpq : p/(p+p) = (1/2:ℝ) := by field_simp; norm_num
  have hsq : p*p/(p+p) = p/2 := by field_simp; norm_num
  have hwt : (1/2:ℝ)^(m+n) = (2:ℝ)^(-((m+n:ℕ):ℤ)) := by
    rw [one_div, inv_pow, ← zpow_natCast, zpow_neg]
  have hwt' : (p/(p+p))^m * (p/(p+p))^n = (2:ℝ)^(-((m+n:ℕ):ℤ)) := by
    rw [hpq, ← pow_add, hwt]
  simpa only [hermitePair6, hsq, hwt'] using h

/-- Odd part of the pair feature: the sine Hankel transform vanishes by reflection symmetry. -/
theorem hFeature6_pair_sin_zero {p q : ℝ} (_hp : 0 < p) (_hq : 0 < q) (m n : ℕ)
    (w : PerdewSunSchurPSD.Space) :
    ∫ k : PerdewSunSchurPSD.Space, hFeature6 p m k * hFeature6 q n k * Real.sin ⟪w,k⟫ = 0 := by
  have hodd : ∀ k : PerdewSunSchurPSD.Space,
      hFeature6 p m (-k) * hFeature6 q n (-k) * Real.sin ⟪w,-k⟫ =
        -(hFeature6 p m k * hFeature6 q n k * Real.sin ⟪w,k⟫) := by
    intro k
    simp [hFeature6, inner_neg_right, Real.sin_neg, norm_neg]
  have h1 : (∫ k : PerdewSunSchurPSD.Space,
        hFeature6 p m (-k) * hFeature6 q n (-k) * Real.sin ⟪w,-k⟫) =
      ∫ k : PerdewSunSchurPSD.Space, hFeature6 p m k * hFeature6 q n k * Real.sin ⟪w,k⟫ :=
    integral_neg_eq_self
      (fun k : PerdewSunSchurPSD.Space =>
        hFeature6 p m k * hFeature6 q n k * Real.sin ⟪w,k⟫) volume
  simp_rw [hodd] at h1
  rw [integral_neg, neg_eq_iff_add_eq_zero, ← two_mul] at h1
  linarith [h1]

/-- Cosine transform of the pair feature, in feature normalisation. -/
theorem hFeature6_pair_cos_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ)
    (hmn : m + n ≤ 12) (w : PerdewSunSchurPSD.Space) :
    ∫ k : PerdewSunSchurPSD.Space, hFeature6 p m k * hFeature6 q n k * Real.cos ⟪w,k⟫ =
      (2*Real.pi)^3 * hermitePair6 p q m n ‖w‖ := by
  have h := hermite_pair_fourier hp hq m n hmn w
  have hI : (∫ k : PerdewSunSchurPSD.Space, hFeature6 p m k * hFeature6 q n k * Real.cos ⟪w,k⟫) =
      ∫ k : PerdewSunSchurPSD.Space,
        ((‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p)))) *
          ((‖k‖^2/(4*q))^n * Real.exp (-(‖k‖^2/(4*q)))) * Real.cos ⟪w,k⟫ := by
    congr 1
    funext k
    rw [hFeature6_shape p m k, hFeature6_shape q n k]
  have hπ : ((2*Real.pi)^3 : ℝ) ≠ 0 := by positivity
  have h' : (∫ k : PerdewSunSchurPSD.Space,
        ((‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p)))) *
          ((‖k‖^2/(4*q))^n * Real.exp (-(‖k‖^2/(4*q)))) * Real.cos ⟪w,k⟫) =
      hermitePair6 p q m n ‖w‖ * (2*Real.pi)^3 := by
    have hc := congrArg (fun x : ℝ => x * (2*Real.pi)^3) h
    rw [div_mul_cancel₀ _ hπ] at hc
    exact hc
  rw [hI, h', mul_comm]

set_option maxHeartbeats 800000 in
/-- **Complex-phase pair Hankel transform (Euler form).**  With the complex exponential kernel
`e^{i⟪w,k⟫}` the all-order pair transform is the complexification of `hermitePair6`; the sine part
vanishes by reflection symmetry. -/
theorem hermite_pair_fourier_complex {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ)
    (hmn : m + n ≤ 12) (w : PerdewSunSchurPSD.Space) :
    (∫ k : PerdewSunSchurPSD.Space, ((hFeature6 p m k * hFeature6 q n k : ℝ) : ℂ) *
        Complex.exp (Complex.I * ⟪w,k⟫)) / ((2*Real.pi)^3 : ℂ) =
      ((hermitePair6 p q m n ‖w‖ : ℝ) : ℂ) := by
  have hsplit : (fun k : PerdewSunSchurPSD.Space => ((hFeature6 p m k * hFeature6 q n k : ℝ) : ℂ) *
      Complex.exp (Complex.I * ⟪w,k⟫)) =
      fun k => ((hFeature6 p m k * hFeature6 q n k * Real.cos ⟪w,k⟫ : ℝ) : ℂ)
        + ((hFeature6 p m k * hFeature6 q n k * Real.sin ⟪w,k⟫ : ℝ) : ℂ) * Complex.I := by
    funext k
    rw [show Complex.I * (⟪w,k⟫ : ℝ) = ((⟪w,k⟫ : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    push_cast
    ring
  have hπ : ((2*Real.pi)^3 : ℂ) ≠ 0 := by
    have h : ((2*Real.pi)^3 : ℝ) ≠ 0 := by positivity
    exact_mod_cast h
  rw [hsplit, div_eq_iff hπ]
  have key := integral_add ((hFeature6_pair_cos_int hp hq m n w).ofReal)
    ((hFeature6_pair_sin_int hp hq m n w).ofReal.mul_const Complex.I)
  simp only [integral_ofReal, integral_mul_const, hFeature6_pair_sin_zero hp hq m n w,
    hFeature6_pair_cos_eq hp hq m n hmn w] at key
  refine key.trans ?_
  rw [RCLike.ofReal_zero, zero_mul, add_zero]
  rw [show ((2*Real.pi)^3 * hermitePair6 p q m n ‖w‖ : ℝ)
      = hermitePair6 p q m n ‖w‖ * (2*Real.pi)^3 by ring]
  rw [RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_mul]
  rfl

/-- **Complex-amplitude pair transform.**  Complex amplitudes `a, b` on the two pair columns simply
multiply the all-order pair transform. -/
theorem hermite_pair_fourier_complex_amp {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ)
    (hmn : m + n ≤ 12) (a b : ℂ) (w : PerdewSunSchurPSD.Space) :
    (∫ k : PerdewSunSchurPSD.Space, (a * (hFeature6 p m k : ℂ)) * (b * (hFeature6 q n k : ℂ)) *
        Complex.exp (Complex.I * ⟪w,k⟫)) / ((2*Real.pi)^3 : ℂ) =
      a * b * ((hermitePair6 p q m n ‖w‖ : ℝ) : ℂ) := by
  have h := hermite_pair_fourier_complex hp hq m n hmn w
  have hfun : (fun k : PerdewSunSchurPSD.Space => (a * (hFeature6 p m k : ℂ)) *
      (b * (hFeature6 q n k : ℂ)) * Complex.exp (Complex.I * ⟪w,k⟫)) =
      fun k => (a * b) * (((hFeature6 p m k * hFeature6 q n k : ℝ) : ℂ) *
        Complex.exp (Complex.I * ⟪w,k⟫)) := by
    funext k
    push_cast
    ring
  rw [hfun, integral_const_mul, mul_div_assoc, h]

end PerdewSunSchurPSD6
