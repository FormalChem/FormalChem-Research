module

public import FormalChemResearch.PerdewSunFx.Contraction

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Real
noncomputable section
set_option maxHeartbeats 2000000

/-- Degree n Bernstein weights on each local chart. -/
@[expose] def basisWeight (n : ℕ) (x : ℝ) (i : ℕ) :=
  x^i * (1-x)^(n-i) * n.choose i

@[expose] def blendRow (n : ℕ) (x : ℝ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), basisWeight n x i * f i

theorem weight_pos (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) (i : ℕ) :
    0 ≤ basisWeight n x i := by
  have h := sub_nonneg.mpr hx.2
  have p := hx.1
  unfold basisWeight
  positivity

theorem weight_sum (n : ℕ) (x : ℝ) :
    ∑ i ∈ range (n+1), basisWeight n x i = 1 := by
  unfold basisWeight
  rw [← add_pow,add_sub_cancel,one_pow]

theorem blend_stable (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) {f g : ℕ → ℝ} {e : ℝ}
    (h : ∀ i ≤ n, |f i - g i| ≤ e) :
    |blendRow n x f - blendRow n x g| ≤ e := by
  rw [blendRow,blendRow,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (n+1), basisWeight n x i * e := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (weight_pos n hx i)]
      exact mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (weight_pos n hx i)
    _ = e := by rw [← sum_mul,weight_sum,one_mul]

theorem swap_blend (m n : ℕ) (x : ℝ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) :
    (∑ j ∈ range m, f j * blendRow n x (g j)) =
      blendRow n x (fun i => ∑ j ∈ range m, f j * g j i) := by
  simp only [blendRow,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem blend_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    {f : ℕ → ℝ} (hf : ∀ i ≤ n, 0 ≤ f i) : 0 ≤ blendRow n x f :=
  sum_nonneg fun i hi => mul_nonneg (weight_pos n hx i) (hf _ (Nat.le_of_lt_succ (mem_range.mp hi)))

/-- The two contractions can be checked on integer coefficient tables before
evaluating the surface. Both rounding losses survive convex interpolation. -/
theorem surface_bound {r w x y : ℝ} (hr : r ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (bounded : ∀ j < 130, ∀ k < 258, |matrix j k| ≤ 10)
    (A B V T : ℕ → ℕ → ℝ)
    (ha : ∀ (j : ℕ), j < 130 →
      |cos (2*j*arccos r) - blendRow 60 x (A j)| ≤ radialError)
    (hb : ∀ k < 258, |harmonic (k+1) w - blendRow 60 y (B k)| ≤ frequencyError)
    (hv : ∀ j < 130, ∀ i ≤ 60, |(∑ k ∈ range 258, matrix j k * B k i) - V j i| ≤ 1/2^48)
    (ht : ∀ i ≤ 60, ∀ l ≤ 60, |(∑ j ∈ range 130, A j i * V j l) - T i l| ≤ 1/2^44) :
    seriesValue r w ≤ blendRow 60 x (fun i => blendRow 60 y (T i)) + 220/2^44 := by
  apply contraction_bound hr bounded (fun j => blendRow 60 x (A j))
    (fun k => blendRow 60 y (B k)) (fun j => blendRow 60 y (V j)) ha hb
  · intro j hj
    rw [swap_blend 258 60 y (matrix j) B]
    exact blend_stable 60 hy (hv j hj)
  · simp_rw [mul_comm (blendRow 60 x _) (blendRow 60 y _)]
    rw [swap_blend 130 60 x (fun j => blendRow 60 y (V j)) A]
    apply blend_stable 60 hx
    intro i hi
    simp_rw [mul_comm (blendRow 60 y _) (A _ i)]
    rw [swap_blend 130 60 y (fun j => A j i) V]
    exact blend_stable 60 hy (ht i hi)

end
end FormalChemResearch.PerdewSunFx.D128
