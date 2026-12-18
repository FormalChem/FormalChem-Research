import PerdewSunSchurPSD6.S6Laguerre
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ComplexConjugate ENNReal Topology
open Polynomial
namespace PerdewSunSchurPSD6

/-- Value of `lag d` at `z`. -/
def pv (d : ℕ) (z : ℝ) : ℝ := (lag d).eval z
/-- Value of the first derivative of `lag d` at `z`. -/
def qv (d : ℕ) (z : ℝ) : ℝ := (lag d).derivative.eval z
/-- Value of the second derivative of `lag d` at `z`. -/
def rv (d : ℕ) (z : ℝ) : ℝ := (lag d).derivative.derivative.eval z
/-- Value of the third derivative of `lag d` at `z`. -/
def sv (d : ℕ) (z : ℝ) : ℝ := (lag d).derivative.derivative.derivative.eval z

theorem lag_step_eval (n : ℕ) (z : ℝ) :
    pv (n+2) z = (2 * ((n:ℝ) + 1) + 3/2 - z) * pv (n+1) z
      - (((n:ℝ) + 1) * ((n:ℝ) + 1 + 1/2)) * pv n z := by
  have h := congrArg (fun p : ℝ[X] => p.eval z) (lag_step n)
  simp only [eval_sub, eval_mul, eval_C, eval_X, pv] at h ⊢
  linarith [h]

theorem hasDerivAt_pv (d : ℕ) (z : ℝ) : HasDerivAt (fun x => pv d x) (qv d z) z :=
  (lag d).hasDerivAt z

theorem hasDerivAt_qv (d : ℕ) (z : ℝ) : HasDerivAt (fun x => qv d x) (rv d z) z :=
  (lag d).derivative.hasDerivAt z

theorem hasDerivAt_rv (d : ℕ) (z : ℝ) : HasDerivAt (fun x => rv d x) (sv d z) z :=
  (lag d).derivative.derivative.hasDerivAt z

/-- **All-order Hermite–Laguerre invariants.**  For every `n` the polynomial `lag n` satisfies the
three-term recursion in differentiated form (`A`,`B`,`C`), the second-order Laguerre equation (`D`)
and its derivative (`E`); every statement holds at every real point. -/
theorem lag_invariants : ∀ n : ℕ, ∀ z : ℝ,
    (pv (n+1) z = (3/2 + (n:ℝ) - z) * pv n z + z * qv n z) ∧
    (qv (n+1) z = (5/2 + (n:ℝ) - z) * qv n z + z * rv n z - pv n z) ∧
    (rv (n+1) z = (7/2 + (n:ℝ) - z) * rv n z + z * sv n z - 2 * qv n z) ∧
    (z * rv n z + (3/2 - z) * qv n z + (n:ℝ) * pv n z = 0) ∧
    (z * sv n z + (5/2 - z) * rv n z + ((n:ℝ) - 1) * qv n z = 0)
  | 0 => by
    intro z
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [pv, qv, rv, sv, lag_zero, lag_one]
  | (n+1) => by
    have hA : ∀ z : ℝ, pv (n+1) z = (3/2 + (n:ℝ) - z) * pv n z + z * qv n z :=
      fun z => (lag_invariants n z).1
    have hB : ∀ z : ℝ, qv (n+1) z = (5/2 + (n:ℝ) - z) * qv n z + z * rv n z - pv n z :=
      fun z => (lag_invariants n z).2.1
    have hC : ∀ z : ℝ, rv (n+1) z = (7/2 + (n:ℝ) - z) * rv n z + z * sv n z - 2 * qv n z :=
      fun z => (lag_invariants n z).2.2.1
    have hD : ∀ z : ℝ, z * rv n z + (3/2 - z) * qv n z + (n:ℝ) * pv n z = 0 :=
      fun z => (lag_invariants n z).2.2.2.1
    have hE : ∀ z : ℝ, z * sv n z + (5/2 - z) * rv n z + ((n:ℝ) - 1) * qv n z = 0 :=
      fun z => (lag_invariants n z).2.2.2.2
    have hE' : ∀ z : ℝ, z * qv (n+1) z - ((n:ℝ)+1) * pv (n+1) z
        + (((n:ℝ)+1) * ((n:ℝ)+1 + 1/2)) * pv n z = 0 := by
      intro z
      have h2 : z * rv n z = -((3/2 - z) * qv n z) - (n:ℝ) * pv n z := by linarith [hD z]
      rw [hB z, hA z, h2]
      ring
    have hA' : ∀ z : ℝ, pv (n+2) z = (3/2 + ((n:ℝ)+1) - z) * pv (n+1) z
        + z * qv (n+1) z := by
      intro z
      rw [lag_step_eval n z]
      linarith [hE' z]
    have hB' : ∀ z : ℝ, qv (n+2) z = (5/2 + ((n:ℝ)+1) - z) * qv (n+1) z
        + z * rv (n+1) z - pv (n+1) z := by
      intro z
      have hF : (fun x => pv (n+2) x) =
          fun x => (3/2 + ((n:ℝ)+1) - x) * pv (n+1) x + x * qv (n+1) x :=
        funext hA'
      have h1 := hasDerivAt_pv (n+1) z
      have h2 := hasDerivAt_qv (n+1) z
      have h3 : HasDerivAt (fun x : ℝ => 3/2 + ((n:ℝ)+1) - x) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (3/2 + ((n:ℝ)+1))
      have h4 : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
      have hd : HasDerivAt (fun x => (3/2 + ((n:ℝ)+1) - x) * pv (n+1) x + x * qv (n+1) x)
          ((5/2 + ((n:ℝ)+1) - z) * qv (n+1) z + z * rv (n+1) z - pv (n+1) z) z := by
        convert (h3.mul h1).add (h4.mul h2) using 1; ring
      exact (hasDerivAt_pv (n+2) z).unique
        (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => congrFun hF x))
    have hC' : ∀ z : ℝ, rv (n+2) z = (7/2 + ((n:ℝ)+1) - z) * rv (n+1) z
        + z * sv (n+1) z - 2 * qv (n+1) z := by
      intro z
      have hF : (fun x => qv (n+2) x) =
          fun x => (5/2 + ((n:ℝ)+1) - x) * qv (n+1) x + x * rv (n+1) x - pv (n+1) x :=
        funext hB'
      have h1 := hasDerivAt_qv (n+1) z
      have h2 := hasDerivAt_rv (n+1) z
      have h0 := hasDerivAt_pv (n+1) z
      have h3 : HasDerivAt (fun x : ℝ => 5/2 + ((n:ℝ)+1) - x) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (5/2 + ((n:ℝ)+1))
      have h4 : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
      have hd : HasDerivAt
          (fun x => (5/2 + ((n:ℝ)+1) - x) * qv (n+1) x + x * rv (n+1) x - pv (n+1) x)
          ((7/2 + ((n:ℝ)+1) - z) * rv (n+1) z + z * sv (n+1) z - 2 * qv (n+1) z) z := by
        convert ((h3.mul h1).add (h4.mul h2)).sub h0 using 1; ring
      exact (hasDerivAt_qv (n+2) z).unique
        (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => congrFun hF x))
    have hD' : ∀ z : ℝ, z * rv (n+1) z + (3/2 - z) * qv (n+1) z
        + ((n:ℝ)+1) * pv (n+1) z = 0 := by
      intro z
      have step1 : z * rv (n+1) z + (3/2 - z) * qv (n+1) z + ((n:ℝ)+1) * pv (n+1) z
          = (((n:ℝ) + 5/2) - z) * (z * rv n z + (3/2 - z) * qv n z + (n:ℝ) * pv n z)
            + z * (z * sv n z + (5/2 - z) * rv n z + ((n:ℝ) - 1) * qv n z) := by
        rw [hC z, hB z, hA z]
        ring
      rw [step1, hD z, hE z]
      ring
    have hE'' : ∀ z : ℝ, z * sv (n+1) z + (5/2 - z) * rv (n+1) z
        + (((n:ℝ)+1) - 1) * qv (n+1) z = 0 := by
      intro z
      have hF : (fun x => x * rv (n+1) x + (3/2 - x) * qv (n+1) x + ((n:ℝ)+1) * pv (n+1) x)
          = fun _ => (0:ℝ) := funext hD'
      have h1 := hasDerivAt_rv (n+1) z
      have h2 := hasDerivAt_qv (n+1) z
      have h0 := hasDerivAt_pv (n+1) z
      have hd : HasDerivAt
          (fun x => x * rv (n+1) x + (3/2 - x) * qv (n+1) x + ((n:ℝ)+1) * pv (n+1) x)
          (z * sv (n+1) z + (5/2 - z) * rv (n+1) z + ((n:ℝ)+1 - 1) * qv (n+1) z) z := by
        have hid : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
        have hc : HasDerivAt (fun x : ℝ => (3/2 : ℝ) - x) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub (3/2 : ℝ)
        have hk : HasDerivAt (fun _ : ℝ => ((n:ℝ)+1)) 0 z := hasDerivAt_const z _
        convert ((hid.mul h1).add (hc.mul h2)).add (hk.mul h0) using 1; ring
      have hzero : HasDerivAt
          (fun x => x * rv (n+1) x + (3/2 - x) * qv (n+1) x + ((n:ℝ)+1) * pv (n+1) x) 0 z :=
        (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => congrFun hF x)
      exact ((hzero.unique hd).symm)
    intro z
    simp only [Nat.cast_add, Nat.cast_one]
    exact ⟨hA' z, hB' z, hC' z, hD' z, hE'' z⟩

/-- **All-order Hermite–Laguerre step.**  `lag (d+1)` is obtained from `lag d` by the first-order
differential operator `(3/2 + d − X) + X·d/dX`, evaluated at any real point. -/
theorem lag_deriv_step (d : ℕ) (z : ℝ) :
    HasDerivAt (fun x => (lag d).eval x) ((lag d).derivative.eval z) z ∧
    (lag (d+1)).eval z = (3/2 + (d:ℝ) - z) * (lag d).eval z + z * ((lag d).derivative.eval z) :=
  ⟨(lag d).hasDerivAt z, (lag_invariants d z).1⟩

private theorem gaussian_cos_integral (w : PerdewSunSchurPSD.Space) {b : ℝ} (hb : 0 < b) :
    ∫ k : PerdewSunSchurPSD.Space, Real.exp (-b*‖k‖^2) * Real.cos ⟪w,k⟫ =
      (Real.pi/b)^(3/2:ℝ) * Real.exp (-‖w‖^2/(4*b)) := by
  let f (k : PerdewSunSchurPSD.Space) := Complex.exp (-(b:ℂ)*‖k‖^2 + Complex.I*⟪w,k⟫)
  have hf : Integrable f :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (show 0 < (b:ℂ).re from hb) _ _
  have he (k : PerdewSunSchurPSD.Space) : (f k).re = Real.exp (-b*‖k‖^2) * Real.cos ⟪w,k⟫ := by
    simp [f, Complex.exp_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  simp_rw [← he]
  rw [show (∫ k, (f k).re) = (∫ k, f k).re from integral_re hf]
  have eq := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (show 0 < (b:ℂ).re from hb) Complex.I w
  change (∫ k, f k) = _ at eq
  rw [eq]
  have hc : (((Real.pi/b)^(3/2:ℝ):ℝ):ℂ) = ((Real.pi:ℂ)/b)^(3/2:ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  simp only [Fintype.card_fin, Nat.cast_ofNat, ← hc, Complex.I_sq, neg_one_mul]
  have hr : (-((‖w‖:ℂ)^2)/(4*b)) = ((-‖w‖^2/(4*b):ℝ):ℂ) := by push_cast; rfl
  rw [hr, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Integrability of `‖k‖^{2m} e^{-b‖k‖²}` on frequency space, for **every** order `m`. -/
theorem gauss_int (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun k : PerdewSunSchurPSD.Space => (‖k‖^2)^m * Real.exp (-b*‖k‖^2)) := by
  apply (integrable_fun_norm_addHaar volume
    (f := fun r => (r^2)^m * Real.exp (-b*r^2))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := ((2+2*m:ℕ):ℝ))
    (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg _))
  simpa only [PerdewSunSchurPSD.Space, smul_eq_mul, Real.rpow_natCast, finrank_euclideanSpace_fin,
    Nat.reduceSub, ← mul_assoc, ← pow_mul, ← pow_add] using h

/-- **All-order Gaussian moment polynomial** `b^{-d} d! L_d^{(1/2)}(r²/(4b)) e^{-r²/(4b)}` carrying
the `(π/b)^{3/2}` normalisation.  Unlike the frozen `M1ContactBridge.gaussMoment` this is defined
for every `d`, using `S6Laguerre.lag`. -/
def gaussMoment (d : ℕ) (b r : ℝ) : ℝ :=
  (Real.pi/b)^(3/2:ℝ) * (b⁻¹)^d * (lag d).eval (r^2/(4*b)) * Real.exp (-(r^2/(4*b)))

/-- Differentiating the moment polynomial in the precision raises the radial order by one, at
**every** order `d`. -/
theorem gaussMoment_deriv (d : ℕ) (r b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun t => gaussMoment d t r) (-gaussMoment (d+1) b r) b := by
  obtain ⟨hv, he⟩ := lag_deriv_step d (r^2/(4*b))
  have hz := (hasDerivAt_const b (r^2)).div ((hasDerivAt_id b).const_mul 4)
    (show 4*b ≠ 0 by positivity)
  have hp := ((hasDerivAt_const b Real.pi).div (hasDerivAt_id b) hb.ne').rpow_const
    (p := (3/2:ℝ)) (Or.inr (by norm_num))
  have hi := ((hasDerivAt_id b).inv hb.ne').pow d
  convert! (((hp.mul hi).mul (hv.comp b hz)).mul hz.neg.exp) using 1
  rw [gaussMoment, he, pow_succ]
  simp only [Function.comp_apply, Pi.neg_apply, Pi.inv_apply, Pi.div_apply, Pi.mul_apply,
    Pi.pow_apply, id_eq]
  rw [Real.rpow_sub_one (show Real.pi/b ≠ 0 by positivity)]
  by_cases h : d = 0
  · subst h
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    field_simp
    ring
  · rw [show (b⁻¹)^(d-1) = (b⁻¹)^d * b by
      conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ]
      field_simp]
    field_simp
    ring

/-- **All-order cosine moment.**  The `d`-th radial Gauss–Weierstrass moment is the half-integer
Laguerre moment polynomial `gaussMoment d b ‖w‖`, for **every** order `d`. -/
theorem gaussian_moment_cos (w : PerdewSunSchurPSD.Space) (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ k : PerdewSunSchurPSD.Space, (‖k‖^2)^d * Real.exp (-b*‖k‖^2) * Real.cos ⟪w,k⟫ =
      gaussMoment d b ‖w‖ := by
  induction d generalizing b with
  | zero => simpa [gaussMoment, lag_zero, neg_div] using gaussian_cos_integral w hb
  | succ d ih =>
    let f (t : ℝ) (k : PerdewSunSchurPSD.Space) := (‖k‖^2)^d * Real.exp (-t*‖k‖^2) * Real.cos ⟪w,k⟫
    let df (t : ℝ) (k : PerdewSunSchurPSD.Space) :=
      -((‖k‖^2)^(d+1) * Real.exp (-t*‖k‖^2) * Real.cos ⟪w,k⟫)
    have hf : Integrable (f b) := (gauss_int d hb).mul_bdd
      (show Continuous (fun k : PerdewSunSchurPSD.Space => Real.cos ⟪w,k⟫) by fun_prop).aestronglyMeasurable
      (.of_forall fun _ => show ‖Real.cos _‖ ≤ (1:ℝ) from Real.abs_cos_le_one _)
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
      (bound := fun k : PerdewSunSchurPSD.Space => (‖k‖^2)^(d+1)*Real.exp (-(b/2)*‖k‖^2))
      (Ioi_mem_nhds (show b/2 < b by linarith))
      (.of_forall fun t => (show Continuous (f t) by dsimp [f]; fun_prop).aestronglyMeasurable)
      hf (show Continuous (df b) by dsimp [df]; fun_prop).aestronglyMeasurable
      (.of_forall fun k t (ht : b/2 < t) => by
        dsimp [df]
        rw [abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ (‖k‖^2)^(d+1)*Real.exp (-t*‖k‖^2) by positivity)]
        refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
        gcongr)
      (gauss_int (d+1) (half_pos hb))
      (.of_forall fun k t _ => by
        convert! ((((hasDerivAt_id t).neg.mul_const (‖k‖^2)).exp.const_mul ((‖k‖^2)^d)).mul_const
          (Real.cos ⟪w,k⟫)) using 1
        simp only [df, Pi.neg_apply, pow_succ, id_eq]
        ring)
    have h' := (gaussMoment_deriv d ‖w‖ b hb).congr_of_eventuallyEq
      (f₁ := fun t => ∫ k, f t k)
      (eventually_of_mem (Ioi_mem_nhds hb) fun _ ht => ih ht)
    have he := h.2.unique h'
    dsimp only [df] at he
    rw [integral_neg] at he
    exact neg_injective he

end PerdewSunSchurPSD6
