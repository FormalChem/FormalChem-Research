module

public import FormalChemResearch.RefinedBMV.LeadingKernel
public import FormalChemResearch.RefinedBMV.Cycles

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d m : ℕ} {A B : Mat d} {M : ℝ}

/-- Sum over cycles with exactly one visit below the maximal eigenvalue.
The division removes the choice of starting vertex. -/
def leading (ha : A.PosSemidef) (M : ℝ) (B : Mat d) : ℕ → ℝ
  | 0 => 0
  | m+1 => (∑ p : Fin (m+1) → Fin d, leadingKernel (ha.isHermitian.eigenvalues ∘ p) M *
      (cycleWeight (basisChange ha.isHermitian.eigenvectorUnitary B) p).re) / (m+1:ℕ)

private theorem cycle_limit (ha : A.PosSemidef) (B : Mat d) (hm : 0 < M)
    (hmax : IsGreatest (Set.range ha.isHermitian.eigenvalues) M) (k : ℕ) :
    Tendsto (fun n : ℕ => ((n+(k+1)).choose (k+1):ℝ) *
      (average A B n (k+2) - ((A^((n:ℝ)/(k+2:ℕ))*B)^(k+2)).trace.re) / growth M k n)
      atTop (𝓝 (leading ha M B (k+2) * (k+2:ℕ) / k.factorial)) := by
  have hs (p : Fin (k+2) → Fin d) (i : Fin (k+2)) :
      (ha.isHermitian.eigenvalues ∘ p) i ∈ Set.Icc 0 M :=
    ⟨ha.eigenvalues_nonneg _,hmax.2 ⟨p i,rfl⟩⟩
  rw [leading,div_mul_cancel₀ _ (by positivity),Finset.sum_div]
  simp only [show k+2 = k+1+1 from rfl,defect_paths ha,Finset.mul_sum,Finset.sum_div]
  apply tendsto_finsetSum
  intro p _
  have h := (kernel_asymptotic hm _ (hs p)).mul_const
    (cycleWeight (basisChange ha.isHermitian.eigenvectorUnitary B) p).re
  simpa only [div_mul_eq_mul_div,mul_assoc] using h

theorem defect_asymptotic_limit (ha : A.PosSemidef) (B : Mat d) (hm : 0 < M)
    (hmax : IsGreatest (Set.range ha.isHermitian.eigenvalues) M) (h : 2 ≤ m) :
    Tendsto (fun n : ℕ => ((n+m-1).choose (m-1):ℝ) *
      (average A B n m - ((A^((n:ℝ)/m)*B)^m).trace.re) /
      (((m:ℝ)*(n:ℝ)^(m-2)/(m-2).factorial)*M^n)) atTop (𝓝 (leading ha M B m)) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at hk
  subst m
  have ht := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ratio : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 1) := by
    have e := (tendsto_const_nhds (x := (1:ℝ))).add ht
    rw [add_zero] at e
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    field_simp
  have t := (((cycle_limit ha B hm hmax k).mul (ratio.pow k)).mul_const
    (k.factorial:ℝ)).div_const ((k+2:ℕ):ℝ)
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  rw [one_pow,mul_one,div_mul_cancel₀ _ hf.ne',mul_div_cancel_right₀ _ (by positivity)] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [show n+(k+2)-1 = n+(k+1) by omega,show k+2-1 = k+1 by omega,
    Nat.add_sub_cancel,growth,div_pow]
  field_simp

theorem conjectureE_eventually_of_leading_pos (ha : A.PosSemidef) (hm : 0 < M)
    (hmax : IsGreatest (Set.range ha.isHermitian.eigenvalues) M) (h : 2 ≤ m)
    (hl : 0 < leading ha M B m) :
    ∃ N : ℕ, ∀ n ≥ N, ((A^((n:ℝ)/m)*B)^m).trace.re < average A B n m := by
  apply eventually_atTop.mp
  filter_upwards [(defect_asymptotic_limit ha B hm hmax h).eventually
    (lt_mem_nhds hl)] with n hn
  by_contra! hh
  exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hh)) (by positivity))

end
end FormalChemResearch.RefinedBMV
