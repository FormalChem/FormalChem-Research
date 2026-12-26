module

public import FormalChemResearch.RefinedBMV.Cycles

@[expose] public section
namespace FormalChemResearch.RefinedBMV.PhaseOrder
open Matrix MvPolynomial Finset
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

abbrev Count := Fin 3 →₀ ℕ
abbrev Poly := MvPolynomial (Fin 3) ℂ

def content {m : ℕ} (p : Fin m → Fin 3) : Count := ∑ i, Finsupp.single (p i) 1

def counts (m : ℕ) : Finset Count := univ.image (@content m)

def walkMatrix (B : Mat 3) : Matrix (Fin 3) (Fin 3) Poly :=
  Matrix.of fun i j => X i * C (B i j)

def tracePoly (B : Mat 3) (m : ℕ) : Poly := (walkMatrix B ^ m).trace

theorem content_prod {R : Type} [CommMonoid R] {m : ℕ} (p : Fin m → Fin 3) (f : Fin 3 → R) :
    (content p).prod (fun i n => f i^n) = ∏ i, f (p i) := by
  rw [content,← Finsupp.prod_finsetSum_index (fun i => pow_zero (f i)) (fun i => pow_add (f i))]
  exact prod_congr rfl fun i _ => by rw [Finsupp.prod_single_index (h := fun i n => f i^n) (pow_zero _),pow_one]

theorem content_monomial {m : ℕ} (p : Fin m → Fin 3) (c : ℂ) :
    (∏ i, (X (p i) : Poly)) * C c = monomial (content p) c := by
  rw [monomial_eq,mul_comm,content_prod]

theorem trace_coeff (B : Mat 3) (m : ℕ) (a : Count) :
    (tracePoly B (m+1)).coeff a =
      ∑ p : Fin (m+1) → Fin 3, if content p = a then cycleWeight B p else 0 := by
  rw [tracePoly,cycle_expansion C X B _ (by intros; rfl),coeff_sum]
  exact sum_congr rfl fun p _ => by rw [content_monomial,coeff_monomial]

def kernelAt (x : Fin 3 → ℝ) (n m : ℕ) (a : Count) : ℝ :=
  PowerSeries.coeff n (a.prod fun i k => geom (x i)^k) / ((n+m).choose m:ℝ) -
    (a.prod fun i k => x i^k)^((n:ℝ)/(m+1:ℕ))

theorem kernelAt_content (x : Fin 3 → ℝ) (n m : ℕ) (p : Fin (m+1) → Fin 3) :
    kernelAt x n m (content p) = defectKernel (x ∘ p) n := by
  rw [kernelAt,content_prod p (fun i => geom (x i)),content_prod p x]
  rfl

theorem grouped_defect (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (B : Mat 3) (n m : ℕ) :
    average (diagReal x) B n (m+1) -
      ((diagReal (fun i => x i ^ ((n:ℝ)/(m+1:ℕ))) * B)^(m+1)).trace.re =
      ∑ a ∈ counts (m+1), kernelAt x n m a * ((tracePoly B (m+1)).coeff a).re := by
  rw [diagReal,diagReal,word_paths,product_paths hx,← sum_sub_distrib]
  simp only [trace_coeff,Complex.re_sum,Finset.mul_sum]
  rw [sum_comm (s := counts (m+1))]
  refine sum_congr rfl fun p _ => ?_
  rw [counts,sum_eq_single_of_mem (content p) (mem_image_of_mem _ (mem_univ _)),ite_eq_left rfl,
    kernelAt_content,defectKernel,sub_mul]
  · rfl
  · intro a _ ha
    rw [ite_eq_right (Ne.symm ha),Complex.zero_re,mul_zero]

theorem defect_of_trace_order {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) {B D : Mat 3} (n m : ℕ)
    (h : ∀ a, 0 ≤ ((tracePoly B (m+1) - tracePoly D (m+1)).coeff a).re) :
    average (diagReal x) D n (m+1) -
      ((diagReal (fun i => x i ^ ((n:ℝ)/(m+1:ℕ))) * D)^(m+1)).trace.re ≤
    average (diagReal x) B n (m+1) -
      ((diagReal (fun i => x i ^ ((n:ℝ)/(m+1:ℕ))) * B)^(m+1)).trace.re := by
  rw [grouped_defect x hx,grouped_defect x hx]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  rw [kernelAt_content]
  apply mul_le_mul_of_nonneg_left _ (kernel_nonneg (fun i => hx (p i)) n)
  simpa only [MvPolynomial.coeff_sub,Complex.sub_re,sub_nonneg] using h (content p)

end
end FormalChemResearch.RefinedBMV.PhaseOrder
