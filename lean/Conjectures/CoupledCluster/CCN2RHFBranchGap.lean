import Conjectures.CoupledCluster.CCN2RHFBranchLevels

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed Matrix
noncomputable section

theorem rotation_val (R : ℝ) (z : Pair → V) (b : Pair) (i j : Three) :
    (rotation b i j).val R z = cayley (z b) i j := by
  have sub (a c : Expr) : (a-c).val R z = a.val R z - c.val R z := rfl
  fin_cases i <;> fin_cases j <;> simp [rotation,sub,Expr.val,axis_eq,cayley] <;> ring_nf

theorem level_val (R : ℝ) (z : Pair → V) (b : Pair) (i j : Three) :
    (level b i j).val R z = rotatedFock R z b i j := by
  rw [rotatedFock,Matrix.mul_assoc]
  simp only [level,sum3,Expr.val,rotation_val,Matrix.mul_apply,transpose_apply,Fin.sum_univ_three,blockFock]

private theorem compare_levels (M : M3) (x y : ℝ)
    (h0 : |M 2 2 - M 0 0 - 16| ≤ 4) (h1 : |M 2 2 - M 1 1 - 2| ≤ 3/2)
    (h2 : |M 0 1| ≤ 1) (h3 : |M 1 0| ≤ 1) :
    x*(M 0 0*x + M 0 1*y) + y*(M 1 0*x + M 1 1*y) ≤
      (M 2 2 - 1/4)*(x^2 + y^2) := by
  have cross (a : ℝ) (h : |a| ≤ 1) : a*(x*y) ≤ |x| * |y| := by
    rw [← abs_mul]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h)
  have sq : 2*(|x| * |y|) ≤ 4*x^2 + y^2/4 := by
    nlinarith [sq_nonneg (2*|x|-|y|/2), sq_abs x, sq_abs y]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h0).1 (sq_nonneg x),
    mul_le_mul_of_nonneg_right (abs_le.mp h1).1 (sq_nonneg y),
    cross _ h2,cross _ h3,sq,sq_nonneg x]

theorem gap_of_check {s : Pair} {R : ℝ} (hR : R ∈ subNeighborhood s) (z : Pair → V)
    (hm : ∀ e, (approx s e).Mem (coordSub s R) (e.val R z))
    (b : Pair) (hc : gapCheck s b = true) (x y : ℝ) :
    let M := rotatedFock R z b
    x*(M 0 0*x + M 0 1*y) + y*(M 1 0*x + M 1 1*y) ≤
      (M 2 2 - 1/4)*(x^2 + y^2) := by
  let M := rotatedFock R z b
  have ht (i j : Three) : (approx s (level b i j)).Mem (coordSub s R) (M i j) := by
    rw [show M i j = _ from (level_val R z b i j).symm]
    exact hm _
  simp only [gapCheck,Bool.and_eq_true_iff] at hc
  have hx := coordSub_bound hR
  have h0 := bounded_sound hx
    (TM.mem_sub (TM.mem_sub (ht 2 2) (ht 0 0)) (TM.mem_exact _ _)) hc.1.1.1 (by decide)
  have h1 := bounded_sound hx
    (TM.mem_sub (TM.mem_sub (ht 2 2) (ht 1 1)) (TM.mem_exact _ _)) hc.1.1.2 (by decide)
  have h2 := bounded_sound hx (ht 0 1) hc.1.2 (by decide)
  have h3 := bounded_sound hx (ht 1 0) hc.2 (by decide)
  norm_num [D] at h0 h1 h2 h3
  exact compare_levels M x y h0 h1 h2 h3

end
end W4_CoupledCluster.CCN2RHFBranch
