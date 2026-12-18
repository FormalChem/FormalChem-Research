import Conjectures.CoupledCluster.CCN2RHFBranchReal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section

abbrev M3 := Matrix Three Three ℝ
def skew (v : V) : M3 := !![0,0,v 0; 0,0,v 1; -v 0,-v 1,0]

def cayley (v : V) : M3 :=
  let a := v 0
  let b := v 1
  let c := (den v)⁻¹
  !![1-2*a*a*c, -2*a*b*c, -2*a*c;
    -2*a*b*c, 1-2*b*b*c, -2*b*c;
    2*a*c, 2*b*c, 2*c-1]

theorem cayley_identity (v : V) : cayley v * (1 + skew v) = 1 - skew v := by
  have hn : den v ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (den_ge _))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_three,skew,cayley,Matrix.one_apply] <;>
    field_simp <;> unfold den <;> ring

theorem cayley_orthogonal (v : V) : (cayley v)ᵀ * cayley v = 1 := by
  have hn : den v ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (den_ge _))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_three,cayley] <;>
    field_simp <;> unfold den <;> ring

theorem axis_eq (R : ℝ) (z : Pair → V) (b : Pair) (i : Three) :
    (axis b i).val R z = -cayley (z b) i 2 := by
  have hs (a c : Expr) : (a-c).val R z = a.val R z - c.val R z := rfl
  fin_cases i <;> simp [cayley,axis,Expr.val,hs] <;> ring_nf <;> simp

theorem projector_eq (R : ℝ) (z : Pair → V) (b : Pair) (i j : Three) :
    (projector b i j).val R z = ∑ k : Pair,
      cayley (z b) i k.castSucc * cayley (z b) j k.castSucc := by
  have h := congrArg (fun M : M3 => M i j) (mul_eq_one_comm.mp (cayley_orthogonal (z b)))
  simp only [Matrix.mul_apply,transpose_apply,Fin.sum_univ_three,Matrix.one_apply] at h
  have hid : (if i = j then Expr.unit else Expr.zero).val R z = if i = j then 1 else 0 := by
    split <;> rfl
  change (if i = j then Expr.unit else Expr.zero).val R z -
    (axis b i).val R z * (axis b j).val R z = _
  rw [hid,axis_eq,axis_eq,neg_mul_neg,Fin.sum_univ_two]
  change _ = cayley (z b) i 0 * cayley (z b) j 0 + cayley (z b) i 1 * cayley (z b) j 1
  linarith only [h]

def frame (R : ℝ) (b : Pair) (v : V) : Matrix AO Three ℝ :=
  (n2CholeskyInvT R).submatrix id (sigma b) * cayley v

theorem frame_metric {R : ℝ} (hR : R ∈ n2Neighborhood) (b : Pair) (v : V) :
    (frame R b v)ᵀ * n2SAOOverlap R * frame R b v = 1 := by
  let X := (n2CholeskyInvT R).submatrix id (sigma b)
  have hm : Xᵀ * n2SAOOverlap R * X = 1 := by
    ext i j
    have he := congrArg (fun M : Mat => M (sigma b i) (sigma b j)) (n2CholeskyInvT_metric hR)
    have hi : Function.Injective (sigma b) := by
      unfold Function.Injective
      exact (by decide : ∀ a i j, sigma a i = sigma a j → i = j) b
    simp only [Matrix.one_apply, hi.eq_iff] at he
    rw [Matrix.one_apply]
    exact he
  change (X * cayley v)ᵀ * _ * (X * cayley v) = _
  rw [transpose_mul]
  simp only [Matrix.mul_assoc] at hm ⊢
  rw [← Matrix.mul_assoc (n2SAOOverlap R),← Matrix.mul_assoc Xᵀ,hm,Matrix.one_mul,
    cayley_orthogonal]

def blockFock (R : ℝ) (z : Pair → V) (b : Pair) : M3 :=
  fun i j => (field (sigma b i) (sigma b j)).val R z

theorem equation_eq (R : ℝ) (z : Pair → V) (b i : Pair) :
    (equation b i).val R z =
      -((cayley (z b))ᵀ * blockFock R z b * cayley (z b)) i.castSucc 2 := by
  let v := z b
  let f := fun j => (fv b j).val R z
  have hf (j : Three) : (blockFock R z b * cayley v) j 2 = -f j := by
    simp only [f,fv,Expr.val,sum3,axis_eq,Matrix.mul_apply,Fin.sum_univ_three,
      blockFock,v]
    ring
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fin.sum_univ_three,transpose_apply,transpose_apply,transpose_apply]
  change f i.castSucc - (axis b i.castSucc).val R z *
    (v 0 * f 0 + v 1 * f 1 - f 2) = -(cayley v 0 i.castSucc * (blockFock R z b * cayley v) 0 2 +
    cayley v 1 i.castSucc * (blockFock R z b * cayley v) 1 2 +
    cayley v 2 i.castSucc * (blockFock R z b * cayley v) 2 2)
  rw [hf,hf,hf,axis_eq]
  fin_cases i <;> simp [cayley,v] <;> ring

end
end W4_CoupledCluster.CCN2RHFBranch
