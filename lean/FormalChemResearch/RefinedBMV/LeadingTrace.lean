module

public import FormalChemResearch.RefinedBMV.Asymptotic

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d m : ℕ}

def topMark (M x : ℝ) : ℂ := if x = M then 1 else 0

def lowMark (M x : ℝ) : ℂ := if x < M then (((1-x/M)⁻¹:ℝ):ℂ) else 0

def topMask (a : Fin d → ℝ) (M : ℝ) := diagonal (topMark M ∘ a)
def lowMask (a : Fin d → ℝ) (M : ℝ) := diagonal (lowMark M ∘ a)

private theorem mark_prod (x : Fin m → ℝ) (M : ℝ) (s : Finset (Fin m)) :
    ∏ i ∈ s, topMark M (x i) = (topFactor x M s : ℂ) := by
  by_cases h : ∀ i ∈ s, x i = M
  · rw [topFactor,ite_eq_left h,Complex.ofReal_one]
    exact prod_eq_one fun i hi => ite_eq_left (h i hi)
  · rw [topFactor,ite_eq_right h,Complex.ofReal_zero]
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero hi (ite_eq_right he)

theorem marked_product_derivative (x : Fin m → ℝ) (M : ℝ) :
    HasDerivAt (fun z : ℂ => ∏ i, (topMark M (x i) + z*lowMark M (x i)))
      (leadingKernel x M : ℂ) 0 := by
  have h (i : Fin m) : HasDerivAt (fun z : ℂ => topMark M (x i) + z*lowMark M (x i))
      (lowMark M (x i)) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (lowMark M (x i))).const_add (topMark M (x i))
  have e := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => h i)
  simp only [zero_mul,add_zero,smul_eq_mul,mark_prod] at e
  convert e using 1
  rw [leadingKernel,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold lowMark
  split <;> simp

theorem layer_trace (a : Fin d → ℝ) (M : ℝ) (B : Mat d) (m : ℕ) :
    (∑ p : Fin (m+1) → Fin d, leadingKernel (a ∘ p) M * (cycleWeight B p).re) =
      (m+1:ℕ) * (((topMask a M * B)^m * (lowMask a M * B)).trace.re) := by
  let X := topMask a M * B
  let Y := lowMask a M * B
  let f := fun z : ℂ => ((X+z • Y)^(m+1)).trace
  have e (z : ℂ) : f z = ∑ p : Fin (m+1) → Fin d,
      (∏ i, (topMark M (a (p i)) + z*lowMark M (a (p i)))) * cycleWeight B p := by
    apply cycle_expansion (RingHom.id ℂ) (fun i => topMark M (a i) + z*lowMark M (a i)) B
    intro i j
    simp [X,Y,topMask,lowMask,diagonal_mul,add_mul,mul_assoc]
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Fin (m+1) → Fin d))) (fun p _ =>
    (marked_product_derivative (a ∘ p) M).mul_const (cycleWeight B p))
  have he : deriv f 0 = ∑ p : Fin (m+1) → Fin d,
      (leadingKernel (a ∘ p) M:ℂ)*cycleWeight B p := by
    rw [funext e]
    exact hd.deriv
  have t := congrFun (trace_power_derivative X Y m 1) 0
  have h := trace_single X Y m 0
  rw [pow_zero,one_mul,zero_add] at h
  rw [iteratedDeriv_one,zero_smul,add_zero,h,Nat.factorial_one,Nat.cast_one,one_mul] at t
  have u := congrArg Complex.re (he.symm.trans t)
  simpa only [Complex.re_sum,Complex.ofReal_re,Complex.ofReal_im,nsmul_eq_mul,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using u

theorem leading_trace {A : Mat d} (ha : A.PosSemidef) (M : ℝ) (B : Mat d) (m : ℕ) :
    let a := ha.isHermitian.eigenvalues
    let D := basisChange ha.isHermitian.eigenvectorUnitary B
    leading ha M B (m+1) = ((topMask a M * D)^m * (lowMask a M * D)).trace.re := by
  rw [leading,layer_trace,mul_div_cancel_left₀ _ (by positivity)]

end
end FormalChemResearch.RefinedBMV
