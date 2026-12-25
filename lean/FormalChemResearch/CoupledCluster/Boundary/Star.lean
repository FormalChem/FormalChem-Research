module

public import FormalChemResearch.CoupledCluster.Boundary.Linearization
public import FormalChemResearch.CoupledCluster.SD.Negative
public import FormalChemResearch.CoupledCluster.CCD

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered
open MvPolynomial

theorem star_dimension (m v : ℕ) :
    m * v.choose 2 ≤ CCSD.krullDim (ccdZeroLocus (m+1) v) := by
  let e := excIndexEquiv (m+1) v
  let p (a : DoubleExc (m+1) v) : MvPolynomial (Fin m × Pair v) ℂ :=
    if a.1.val.1 = 0 then
      X (a.1.val.2.pred (lt_of_le_of_lt (Fin.zero_le _) a.1.property).ne', a.2) else 0
  let g (i : Fin m × Pair v) := e (⟨(0,i.1.succ), Fin.succ_pos _⟩,i.2)
  have hg (i) : (p ∘ e.symm) (g i) = X i := by simp [g,p]
  have h := CCSD.krullDim_param ℂ _ g hg
  rw [Fintype.card_prod, Fintype.card_fin, card_pair] at h
  rw [← h]
  apply CCSD.krullDim_mono
  rintro _ ⟨y,rfl⟩
  apply (mem_ccdZeroLocus_iff _).mpr
  apply ccdQuad_eval_holeFixed_eq_zero 0
  intro a ha _
  change eval y (p (e.symm (e a))) = 0
  rw [Equiv.symm_apply_apply]
  simp [p, ha]

theorem excess_of_star {d v : ℕ} (hd : 4 ≤ d) (hv : d ≤ v)
    (hne : ¬ CCD.six d (d+v)) (he : ¬ (d = 5 ∧ v = 6)) :
    ccdVars d v - ccdQuads d v < CCSD.krullDim (ccdZeroLocus d v) := by
  have h := CCD.star_count hd hv hne he
  obtain _|m := d
  · omega
  apply lt_of_lt_of_le _ (star_dimension m v)
  simp only [Nat.add_sub_cancel] at h
  have hp := Nat.mul_pos (show 0 < m by omega) (Nat.choose_pos (by omega : 2 ≤ v))
  unfold ccdVars ccdQuads
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul]
  change m * v.choose 2 + m.choose 2 * v.choose 2 - (m+1).choose 4 * v.choose 4 < m * v.choose 2
  omega

end FormalChemResearch.CoupledCluster.Ordered
