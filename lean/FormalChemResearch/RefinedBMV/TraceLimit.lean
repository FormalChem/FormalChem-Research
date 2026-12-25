module

public import FormalChemResearch.RefinedBMV.Uniform
public import FormalChemResearch.RefinedBMV.WordDerivative
public import FormalChemResearch.RefinedBMV.RankOne

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Filter NormedSpace Matrix
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} [NeZero d]

private theorem real_axis {f : ℂ → ℂ} (hf : Differentiable ℂ f) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ => (f t).re) = fun t : ℝ => (iteratedDeriv m f t).re := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have h : deriv (fun t : ℝ => (f t).re) = fun t : ℝ => (deriv f t).re := by
      funext t
      exact (hf t).hasDerivAt.real_of_complex.deriv
    rw [iteratedDeriv_succ',h,ih hf.deriv,iteratedDeriv_succ']

private theorem uniform_derivatives {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn F f atTop Set.univ)
    (hF : ∀ n, Differentiable ℂ (F n)) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv m (F n)) (iteratedDeriv m f)
      atTop Set.univ := by
  induction m generalizing F f with
  | zero => simpa
  | succ m ih =>
    simp only [iteratedDeriv_succ']
    exact ih (h.deriv (Eventually.of_forall fun n => (hF n).differentiableOn) isOpen_univ)
      (fun n => (hF n).deriv)

def coefficient (H B : Mat d) (m : ℕ) :=
  iteratedDeriv m (fun t : ℝ => (exp (H+t • B)).trace.re) 0

theorem derivative_limit (H B : Mat d) (m : ℕ) :
    Tendsto (fun n : ℕ => m.factorial * ((n:ℝ)⁻¹)^m *
      (wordSum (exp ((n:ℝ)⁻¹ • H)) B n m).trace.re) atTop (𝓝 (coefficient H B m)) := by
  let F := fun n : ℕ => fun z : ℂ => (approximant H B m n z).trace
  let f := fun z : ℂ => (exp (H+z • B)).trace
  have h : TendstoLocallyUniformlyOn F f atTop Set.univ :=
    (traceMap d).uniformContinuous.comp_tendstoLocallyUniformlyOn (uniform_product H B m)
  have hF (n : ℕ) : Differentiable ℂ (F n) := by
    apply (traceMap d).differentiable.comp
    unfold approximant
    fun_prop
  have hf : Differentiable ℂ f := differentiableOn_univ.mp
    (h.differentiableOn (Eventually.of_forall fun n => (hF n).differentiableOn) isOpen_univ)
  have lim := (uniform_derivatives h hF m).tendsto_at (Set.mem_univ (0:ℂ))
  have he : coefficient H B m = (iteratedDeriv m f 0).re := by
    simpa [coefficient,f,Complex.coe_smul] using congrFun (real_axis hf m) 0
  rw [he]
  refine (Complex.continuous_re.continuousAt.tendsto.comp lim).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, F,approximant,trace_power_derivative]
  rw [show (n:ℂ)⁻¹ = (((n:ℝ)⁻¹:ℝ):ℂ) by simp,Complex.coe_smul,Complex.coe_smul,
    word_scale,trace_smul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.smul_re,smul_eq_mul,zero_mul,sub_zero,mul_assoc,zero_smul,add_zero]

private theorem normalization_limit (m : ℕ) :
    Tendsto (fun n : ℕ => ((n+1).ascFactorial m : ℝ) * ((n:ℝ)⁻¹)^m) atTop (𝓝 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (1:ℝ))).add (hinv.const_mul ((m:ℝ)+1))
    have e := h.mul ih
    rw [mul_zero,add_zero,one_mul] at e
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.ascFactorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    ring

theorem word_average_limit (H B : Mat d) (m : ℕ) :
    Tendsto (fun n : ℕ => average (exp ((n:ℝ)⁻¹ • H)) B n m) atTop (𝓝 (coefficient H B m)) := by
  have h := (derivative_limit H B m).div (normalization_limit m) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply,Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul,average]
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hc : (0:ℝ) < (n+m).choose m := by exact_mod_cast Nat.choose_pos (by omega : m ≤ n+m)
  field_simp

end
end FormalChemResearch.RefinedBMV
