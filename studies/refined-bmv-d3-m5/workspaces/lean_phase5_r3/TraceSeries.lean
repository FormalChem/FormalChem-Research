import WordSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}

open scoped ENNReal

def wordTerm (H B : Mat d) (k m : ℕ) : ℂ :=
  (k.factorial : ℝ)⁻¹ • wordAvg k m H B

def traceCoefficient (H B : Mat d) (m : ℕ) : ℂ :=
  (m.factorial : ℝ)⁻¹ • ∑' k, wordTerm H B k m

theorem summable_exp_terms (x : ℝ) :
    Summable (fun k : ℕ => x^k / k.factorial) := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using expSeries_summable' (𝕂 := ℝ) x

theorem norm_wordTerm (H B : Mat d) (k m : ℕ) :
    ‖wordTerm H B k m‖ ≤ d * ‖B‖^m * (‖H‖^k / k.factorial) := by
  rw [wordTerm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_wordAvg k m H B) (by positivity :
    0 ≤ (k.factorial : ℝ)⁻¹)).trans_eq ?_
  ring

theorem wordTerm_summable (H B : Mat d) (m : ℕ) :
    Summable (fun k => ‖wordTerm H B k m‖) :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_wordTerm H B k m)
    ((summable_exp_terms ‖H‖).mul_left _)

def wordPair (H B : Mat d) (p : ℕ × ℕ) : ℂ :=
  (p.2.factorial : ℝ)⁻¹ • wordTerm H B p.1 p.2

theorem wordPair_summable (H B : Mat d) :
    Summable (fun p => ‖wordPair H B p‖) := by
  have hs := ((summable_exp_terms ‖H‖).mul_of_nonneg (summable_exp_terms ‖B‖)
    (fun _ => by positivity) (fun _ => by positivity)).mul_left (d : ℝ)
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hs
  rw [wordPair, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_wordTerm H B p.1 p.2) (by positivity :
    0 ≤ (p.2.factorial : ℝ)⁻¹)).trans_eq ?_
  ring

theorem wordPair_eq (H B : Mat d) (k m : ℕ) :
    wordPair H B (k,m) = ((k+m).factorial : ℝ)⁻¹ • (wordSum k m H B).trace := by
  have eq : ((k+m).factorial : ℂ) =
      ((k+m).choose m : ℂ) * k.factorial * m.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k m).symm
  simp only [wordPair, wordTerm, wordAvg, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, eq, _root_.mul_inv_rev, mul_assoc]

theorem hasSum_trace_exp (A : Mat d) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (A^n).trace) (exp A).trace := by
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL
    (Matrix.traceLinearMap (Fin d) ℝ ℂ).toContinuousLinearMap
  refine h.congr_fun fun n => ?_
  exact (Matrix.trace_smul _ _).symm

theorem wordPair_tsum (H B : Mat d) :
    ∑' p, wordPair H B p = (exp (H+B)).trace := by
  have hs := (wordPair_summable H B).of_norm
  let e := (HasAntidiagonal.sigmaAntidiagonalEquivProd :
    (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ)
  have hs' : Summable (fun c => wordPair H B (e c)) := e.summable_iff.mpr hs
  rw [← e.tsum_eq (wordPair H B), hs'.tsum_sigma,
    ← (hasSum_trace_exp (H+B)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, word_pow, Matrix.trace_sum, Finset.smul_sum, ← sum_finset_coe _ (antidiagonal n)]
  refine sum_congr rfl fun p _ => ?_
  change wordPair H B (p.val.1,p.val.2) = _
  rw [wordPair_eq, mem_antidiagonal.mp p.property]

theorem traceCoefficient_smul (H B : Mat d) (t : ℝ) (m : ℕ) :
    traceCoefficient H (t • B) m = t^m • traceCoefficient H B m := by
  have hs (k : ℕ) : wordTerm H (t • B) k m = t^m • wordTerm H B k m := by
    have e := wordAvg_scale k m H B 1 t
    rw [one_smul, one_pow, mul_one] at e
    rw [wordTerm, e, wordTerm, smul_comm]
  simp only [traceCoefficient, hs, tsum_const_smul'']
  rw [smul_comm]

theorem traceCoefficient_sum (H B : Mat d) (t : ℝ) :
    HasSum (fun m => t^m • traceCoefficient H B m) (exp (H+t • B)).trace := by
  have hs := (wordPair_summable H (t • B)).of_norm.prod_symm
  have eq : ∑' p : ℕ × ℕ, wordPair H (t • B) p.swap = (exp (H+t • B)).trace :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq _).trans (wordPair_tsum _ _)
  rw [← eq, hs.tsum_prod]
  refine hs.prod.hasSum.congr_fun fun m => ?_
  rw [← traceCoefficient_smul, traceCoefficient, ← tsum_const_smul'']
  rfl

def traceSeries (H B : Mat d) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun m => ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (traceCoefficient H B m)

theorem trace_exp_series (H B : Mat d) :
    HasFPowerSeriesOnBall (fun t : ℝ => (exp (H + t • B)).trace)
      (traceSeries H B) 0 ⊤ := by
  refine ⟨le_of_eq (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ ?_).symm,
    ENNReal.zero_lt_top, ?_⟩
  · intro r
    have hs := (traceCoefficient_sum H B r).summable.norm
    simpa [traceSeries, norm_smul, mul_comm] using hs
  · intro t _
    simpa [traceSeries, ContinuousMultilinearMap.mkPiRing_apply] using
      traceCoefficient_sum H B t

theorem trace_real_series (H B : Mat d) :
    HasFPowerSeriesOnBall (fun t : ℝ => (exp (H + t • B)).trace.re)
      (Complex.reCLM.compFormalMultilinearSeries (traceSeries H B)) 0 ⊤ :=
  Complex.reCLM.comp_hasFPowerSeriesOnBall (trace_exp_series H B)

theorem trace_analytic (H B : Mat d) :
    AnalyticAt ℝ (fun t : ℝ => (exp (H + t • B)).trace.re) 0 :=
  ⟨_, _, trace_real_series H B⟩

theorem trace_differentiable (H B : Mat d) :
    DifferentiableAt ℝ (fun t : ℝ => (exp (H + t • B)).trace.re) 0 :=
  (trace_analytic H B).differentiableAt

theorem coeff_re (m : ℕ) (H B : Mat d) :
    coeff m H B = (iteratedDeriv m (fun t : ℝ => (exp (H + t • B)).trace) 0).re := by
  rw [coeff, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    ← (trace_real_series H B).factorial_smul, ← (trace_exp_series H B).factorial_smul]
  exact (map_nsmul Complex.reCLM _ _).symm

theorem coeff_factorial (m : ℕ) (H B : Mat d) :
    coeff m H B = (m.factorial : ℝ) * (traceCoefficient H B m).re := by
  rw [coeff_re, iteratedDeriv_eq_iteratedFDeriv, ← (trace_exp_series H B).factorial_smul]
  simp only [traceSeries, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one,
    one_smul]
  rw [Complex.smul_re, nsmul_eq_mul]

theorem coeff_series (m : ℕ) (H B : Mat d) :
    coeff m H B = ∑' k, (wordAvg k m H B).re / k.factorial := by
  have h := Complex.hasSum_re (wordTerm_summable H B m).of_norm.hasSum
  rw [coeff_factorial, traceCoefficient, Complex.smul_re, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul, ← h.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [wordTerm, Complex.smul_re, smul_eq_mul, div_eq_inv_mul]

end
end RefinedBMV.Phase5R3
