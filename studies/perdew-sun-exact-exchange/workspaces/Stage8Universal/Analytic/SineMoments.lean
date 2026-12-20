import Stage8Universal.Analytic.KernelIntegral

noncomputable section
namespace Stage8Universal.Laguerre
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 850000

def laplace (z : ℂ) (n : ℕ) (t : ℝ) := (t:ℂ)^n * Complex.exp (z*t)

theorem laplace_norm {z : ℂ} (hz : z.re = -1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖laplace z n t‖ = t^n * exp (-t) := by
  simp [laplace, norm_pow, Complex.norm_exp, abs_of_nonneg ht, hz]

theorem laplace_int {z : ℂ} (hz : z.re = -1) (n : ℕ) :
    IntegrableOn (laplace z n) (Ioi 0) := by
  apply (moment_int n).mono' (show Continuous (laplace z n) by unfold laplace; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (laplace_norm hz n ht.le).le

theorem laplace_eq {z : ℂ} (hz : z.re = -1) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), laplace z n t) = (n.factorial:ℂ) / (-z)^(n+1) := by
  have hn : z ≠ 0 := fun e => by simp [e] at hz
  induction n with
  | zero =>
    simp [div_eq_mul_inv,laplace,integral_exp_mul_complex_Ioi (show z.re < 0 by linarith)]
  | succ n ih =>
    let d (t : ℝ) := ((n+1:ℕ):ℂ) * laplace z n t + z * laplace z (n+1) t
    have hd (t : ℝ) (_ : t ∈ Ici (0:ℝ)) : HasDerivAt (laplace z (n+1)) (d t) t := by
      have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
        simpa using (hasDerivAt_id' t).ofReal_comp
      convert! (h.pow (n+1)).mul (h.const_mul z).cexp using 1
      simp only [d, Pi.pow_apply, laplace, Nat.add_sub_cancel, mul_one]
      ring
    have ht : Tendsto (laplace z (n+1)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply (tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1)).congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t h using (laplace_norm hz _ h).symm
    have h1 := (laplace_int hz n).const_mul ((n+1:ℕ):ℂ)
    have h2 := (laplace_int hz (n+1)).const_mul z
    have e := integral_Ioi_of_hasDerivAt_of_tendsto' hd (h1.add h2) ht
    unfold d at e
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul, ih,
      show laplace z (n+1) 0 = 0 by simp [laplace], sub_zero] at e
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ (-z) (n+1)]
    apply mul_left_cancel₀ hn
    rw [show z * (↑(n+1:ℕ) * (n.factorial:ℂ) / ((-z)^(n+1)* -z)) =
      -((↑(n+1:ℕ):ℂ) * ((n.factorial:ℂ) / (-z)^(n+1))) by field_simp]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)

theorem sine_moment (w : ℝ) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), t^n * exp (-t) * sin (w*t)) =
      n.factorial * ((1 / (1-w*Complex.I:ℂ))^(n+1)).im := by
  let z := -(1-w*Complex.I : ℂ)
  have hz : z.re = -1 := by simp [z]
  have hi := integral_im (laplace_int hz n)
  simp only [RCLike.im_to_complex, laplace_eq hz, div_eq_mul_inv,
    ← inv_pow, ← Complex.ofReal_natCast, Complex.im_ofReal_mul] at hi
  have e (t : ℝ) : (laplace z n t).im = t^n * exp (-t) * sin (w*t) := by
    rw [laplace, ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.exp_im]
    simp [z, mul_assoc]
  simp_rw [e] at hi
  simpa [z,one_div,Complex.mul_im] using hi

private theorem cayley (w : ℝ) : (1 / (1-w*Complex.I:ℂ)) =
    (Complex.exp (((2*arctan w:ℝ):ℂ)*Complex.I)+1)/2 := by
  have hp : 0 < 1+w^2 := by positivity
  have ht : (√(1+w^2))^2 = 1+w^2 := Real.sq_sqrt hp.le
  have hn : (1-w*Complex.I:ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [div_eq_iff hn, Complex.exp_ofReal_mul_I, cos_two_mul, sin_two_mul, sin_arctan,cos_arctan]
  have hs : (0:ℝ) < √(1+w^2) := by positivity
  apply Complex.ext <;> simp [pow_two] <;> field_simp <;> nlinarith [congrArg (fun y => y*w) ht, congrArg (fun y => y*(√(1+w^2))^2) ht]

def shifted (p : ℕ) (w : ℝ) :=
  (∑ k ∈ Finset.range (p+1), (p.choose k:ℝ) * sin (k * (2*arctan w))) / 2^p

theorem shift_eq (w : ℝ) (p : ℕ) :
    ((1 / (1-w*Complex.I:ℂ))^p).im = shifted p w := by
  rw [cayley,div_pow,add_pow,shifted]
  let z := Complex.exp (((2*arctan w:ℝ):ℂ)*Complex.I)
  have e (k : ℕ) : (z^k).im = sin (k * (2*arctan w)) := by
    unfold z
    rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
  rw [show (2:ℂ)^p = ((2^p:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow,mul_one, ← Complex.ofReal_natCast,Complex.mul_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  exact (congrArg (fun y => y * (p.choose k:ℝ)) (e k)).trans (mul_comm _ _)

def monomial : ℕ → List ℤ → ℕ → ℝ
  | _, [], _ => 0
  | i, c::cs, j => c * coeff i j + monomial (i+1) cs j

theorem coeff_zero {i j : ℕ} (h : i < j) : coeff i j = 0 := by
  simp [coeff,Nat.choose_eq_zero_of_lt h]

theorem series_eq (i : ℕ) (cs : List ℤ) (D : ℕ) (hd : i+cs.length ≤ D) (t : ℝ) :
    series i cs t = ∑ j ∈ Finset.range D, monomial i cs j * t^j := by
  induction cs generalizing i with
  | nil => simp [monomial,series]
  | cons c cs ih =>
    simp only [List.length_cons] at hd
    rw [series, ih (i+1) (by omega)]
    simp only [monomial,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [L,Finset.mul_sum]
    simp only [← mul_assoc]
    exact Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => by
      rw [coeff_zero (show i < j by simp at hj; omega),mul_zero,zero_mul]

def mode (cs : List ℤ) (a : ℝ) (j : ℕ) :=
  monomial 0 cs j * 2^j * a^(j+2) / (10:ℝ)^22

theorem feature_eq (cs : List ℤ) (a t : ℝ) :
    a * feature cs (a*t) = ∑ j ∈ Finset.range cs.length, mode cs a j * t^(j+1) * exp (-(a*t)) := by
  rw [feature,series_eq 0 cs cs.length (by omega)]
  simp only [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold mode
  simp only [mul_pow,pow_add]
  ring

theorem row_shift (cs : List ℤ) {a b : ℝ} (hab : a+b = 1) (w : ℝ) :
    rowG cs a b w =
      ∑ i ∈ Finset.range cs.length, ∑ j ∈ Finset.range cs.length,
        mode cs a i * mode cs b j * ((i+j+3).factorial * shifted (i+j+4) w) := by
  let f (i j : ℕ) (t : ℝ) := mode cs a i * mode cs b j *
    (t^(i+j+3) * exp (-t) * sin (w*t))
  have hi (i j : ℕ) : IntegrableOn (f i j) (Ioi 0) :=
    ((moment_int (i+j+3)).mul_bdd
      (show Continuous (fun t : ℝ => sin (w*t)) by fun_prop).aestronglyMeasurable
      (.of_forall fun t => Real.abs_sin_le_one _)).const_mul _
  have eq (t : ℝ) : t * (a*feature cs (a*t)) * (b*feature cs (b*t)) * sin (w*t) =
      ∑ i ∈ Finset.range cs.length, ∑ j ∈ Finset.range cs.length, f i j t := by
    rw [feature_eq, feature_eq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have he : exp (-t) = exp (-(a*t))*exp (-(b*t)) := by
      rw [← exp_add, ← neg_add, ← add_mul,hab,one_mul]
    unfold f
    rw [he]
    simp only [pow_add]
    ring
  unfold rowG
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul,sine_moment,shift_eq]

end Stage8Universal.Laguerre
