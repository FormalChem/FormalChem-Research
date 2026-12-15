import Conjectures.CoupledCluster.CCN2RHFBranchCayley

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section

theorem overlap_inverse {R : ℝ} (hR : R ∈ n2Neighborhood) :
    (n2SAOOverlap R)⁻¹ = n2CholeskyInvT R * (n2CholeskyInvT R)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [← n2CholeskyL_mul_transpose hR,Matrix.mul_assoc,← Matrix.mul_assoc (n2CholeskyL R)ᵀ,
    n2CholeskyL_transpose_mul_invT hR, Matrix.one_mul]
  exact n2CholeskyL_mul_inv hR

/-- Four frozen spatial orbitals, two per sigma block, in single-spin units. -/
def frozenBlock (R : ℝ) (b : Pair) (v : V) (i j : AO) : ℝ :=
  ∑ k : Pair, frame R b v i k.castSucc * frame R b v j k.castSucc

theorem frozen_projector (R : ℝ) (b : Pair) (z : Pair → V) (i j : AO) :
    frozenBlock R b (z b) i j =
      ∑ k, ∑ l, n2CholeskyInvT R i (sigma b k) * n2CholeskyInvT R j (sigma b l) *
        (projector b k l).val R z := by
  simp only [frozenBlock,frame,Matrix.mul_apply,submatrix_apply,id_eq,projector_eq,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring

theorem filled_block {R : ℝ} (hR : R ∈ n2Neighborhood) (b : Pair) (v : V)
    (i j : Three) :
    ∑ k, frame R b v (sigma b i) k * frame R b v (sigma b j) k =
      (n2SAOOverlap R)⁻¹ (sigma b i) (sigma b j) := by
  let X := (n2CholeskyInvT R).submatrix id (sigma b)
  have h : frame R b v * (frame R b v)ᵀ = X * Xᵀ := by
    change X * cayley v * (X * cayley v)ᵀ = _
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (cayley v),
      mul_eq_one_comm.mp (cayley_orthogonal v),Matrix.one_mul]
  change (frame R b v * (frame R b v)ᵀ) (sigma b i) (sigma b j) = _
  rw [h,overlap_inverse hR,Matrix.mul_apply,Matrix.mul_apply]
  simp only [X,submatrix_apply,transpose_apply,id_eq]
  have hi : Function.Injective (sigma b) :=
    (by decide : ∀ a i j, sigma a i = sigma a j → i = j) b
  refine Fintype.sum_of_injective (sigma b) hi _ _ ?_ (fun _ => rfl)
  intro k hk
  have hne : Sym.irrep (sigma b i) ≠ Sym.irrep k := by
    have h : ∀ b i k, Sym.irrep (sigma b i) = Sym.irrep k → ∃ j, sigma b j = k := by decide
    exact fun e => hk (h b i k e)
  rw [n2CholeskyInvT_zero R (.inr hne),zero_mul]

theorem pi_filled {R : ℝ} (hR : R ∈ n2Neighborhood) {i : AO} (hi : 6 ≤ i) :
    n2CholeskyInvT R i i * n2CholeskyInvT R i i = (n2SAOOverlap R)⁻¹ i i := by
  rw [overlap_inverse hR,Matrix.mul_apply,Finset.sum_eq_single i]
  · rfl
  · intro j _ hj
    have hn : ∀ i j : AO, 6 ≤ i → j ≠ i → Sym.irrep i ≠ Sym.irrep j := by decide
    rw [n2CholeskyInvT_zero R (.inr (hn i j hi hj)),zero_mul]
  · simp

theorem frozen_complement {R : ℝ} (hR : R ∈ n2Neighborhood) (b : Pair) (v : V)
    (i j : Three) :
    frozenBlock R b v (sigma b i) (sigma b j) =
      (n2SAOOverlap R)⁻¹ (sigma b i) (sigma b j) -
        (-frame R b v (sigma b i) 2) * (-frame R b v (sigma b j) 2) := by
  rw [← filled_block hR b v i j,Fin.sum_univ_three,frozenBlock,Fin.sum_univ_two,
    neg_mul_neg,add_sub_cancel_right]
  rfl

end
end W4_CoupledCluster.CCN2RHFBranch
