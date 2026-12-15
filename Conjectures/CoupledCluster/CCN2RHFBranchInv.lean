import Conjectures.CoupledCluster.CCN2RHFBranchInputs
import Conjectures.CoupledCluster.CCN2Integrals

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCN2Integrals
open CCH4PolyEnvelope CCBeH2Integrals.Packed
open CCBeH2Integrals (boysF boysF_smooth boysF_zero_arg K PolyEnv)
open CCBeH2Integrals.Bank (readRow unpack zeroEnv)
open Set MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

namespace Chol
open _root_.W4_CoupledCluster.CCN2Integrals.Sym _root_.W4_CoupledCluster.CCN2Integrals.Bank
-- Keep the full packed model before the degree-seven projection in the upstream bank.
private theorem block3TM_sound {s : SubInt} {i0 i1 i2 : AO} {h0 h1 : List ℤ} {R : ℝ}
    (hR : R ∈ subNeighborhood s)
    (hs0 : N2TM.safeHalf (block3TM s i0 i1 i2 h0 h1).d0 = true)
    (hs1 : N2TM.safeHalf (block3TM s i0 i1 i2 h0 h1).d1 = true) :
    let B := block3Of i0 i1 i2
    let T := block3TM s i0 i1 i2 h0 h1
    let x := coordSub s R
    T.d0.Mem x (B.d0 R) ∧ T.l10.Mem x (B.l10 R) ∧ T.l20.Mem x (B.l20 R) ∧
    T.d1.Mem x (B.d1 R) ∧ T.u21.Mem x (B.u21 R) ∧ T.l21.Mem x (B.l21 R) ∧
    T.d2.Mem x (B.d2 R) := by
  have hx := coordSub_bound hR
  have hmem (a b : AO) :
      (N2TM.fitN 18 (FastTM.toTM (FastTM.fastOverlap s a b))).Mem (coordSub s R) (n2SAOOverlap R a b) := by
    rw [fastOverlap_eq]
    exact N2TM.fitN_sound hx ((overlapF a b).valid s hR)
  have h00 := hmem i0 i0
  have h01 := hmem i0 i1
  have h02 := hmem i0 i2
  have h11 := hmem i1 i1
  have h12 := hmem i1 i2
  have h22 := hmem i2 i2
  simp only [block3TM, block3TMOf] at hs0 hs1 ⊢
  have hd0_lb : (1 : ℝ) / 2 ≤ n2SAOOverlap R i0 i0 := N2TM.safeHalf_lower hx h00 hs0
  have hinv0 := N2TM.invTM_sound (l := h0) hx h00 hd0_lb
  have hl10 : (N2TM.fitN 18 ((N2TM.fitN 18 (FastTM.toTM (FastTM.fastOverlap s i0 i1))).mul
      (N2TM.invTM (N2TM.fitN 18 (FastTM.toTM (FastTM.fastOverlap s i0 i0))) h0))).Mem
      (coordSub s R) ((block3Of i0 i1 i2).l10 R) := by
    simpa [block3Of, div_eq_mul_inv] using N2TM.fitN_sound hx (TM.mem_mul hx h01 hinv0)
  have hl20 : (N2TM.fitN 18 ((N2TM.fitN 18 (FastTM.toTM (FastTM.fastOverlap s i0 i2))).mul
      (N2TM.invTM (N2TM.fitN 18 (FastTM.toTM (FastTM.fastOverlap s i0 i0))) h0))).Mem
      (coordSub s R) ((block3Of i0 i1 i2).l20 R) := by
    simpa [block3Of, div_eq_mul_inv] using N2TM.fitN_sound hx (TM.mem_mul hx h02 hinv0)
  have hd1 := N2TM.fitN_sound (k := 18) hx (TM.mem_sub h11 (TM.mem_mul hx h01 hl10))
  have hd1_lb : (1 : ℝ) / 2 ≤ (block3Of i0 i1 i2).d1 R := N2TM.safeHalf_lower hx hd1 hs1
  have hinv1 := N2TM.invTM_sound (l := h1) hx hd1 hd1_lb
  have hu21 := N2TM.fitN_sound (k := 18) hx (TM.mem_sub h12 (TM.mem_mul hx h02 hl10))
  have hl21 := N2TM.fitN_sound (k := 18) hx (TM.mem_mul hx hu21 hinv1)
  rw [← div_eq_mul_inv] at hl21
  have hd2 := N2TM.fitN_sound (k := 18) hx (TM.mem_sub (TM.mem_sub h22 (TM.mem_mul hx h02 hl20)) (TM.mem_mul hx hu21 hl21))
  exact ⟨h00, hl10, hl20, hd1, hu21, hl21, hd2⟩

end Chol
namespace Bank
theorem invModel_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
    (Chol.cholInvTTM s i j).Mem (coordSub s R) (n2CholeskyInvT R i j) := by
  have hx := coordSub_bound hR
  simp only [n2CholeskyInvT, Matrix.mul_diagonal]
  by_cases hnz : Chol.isCholXNonzero i j = true
  · have hAg := Chol.block3TM_sound (i0 := 0) (i1 := 1) (i2 := 2)
      (h0 := cholInvHints s 0) (h1 := cholInvHints s 1) hR
      (Chol.pivot_safeHalf s 0) (Chol.pivot_safeHalf s 1)
    have hB1 := Chol.block3TM_sound (i0 := 3) (i1 := 4) (i2 := 5)
      (h0 := cholInvHints s 2) (h1 := cholInvHints s 3) hR
      (Chol.pivot_safeHalf s 3) (Chol.pivot_safeHalf s 4)
    have hir (k : AO) : (Chol.invRootPivotTM s k).Mem (coordSub s R) (Real.sqrt (Chol.pivot k R))⁻¹ :=
      N2TM.invRootTM_sound hx (Chol.pivotTM_sound hR k) (Chol.pivot_lower_sub hR k)
    rcases (Chol.isCholXNonzero_iff i j).mp hnz with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp only [Chol.cholInvTTM, Chol.unitU, Fin.isValue, Fin.reduceEq, and_self, and_false,
      false_and, ite_true, ite_false, one_mul]
    · exact hir 0
    · exact TM.mem_mul hx (TM.mem_neg hAg.2.1) (hir 1)
    · exact TM.mem_mul hx (TM.mem_sub (TM.mem_mul hx hAg.2.1 hAg.2.2.2.2.2.1) hAg.2.2.1) (hir 2)
    · exact hir 1
    · exact TM.mem_mul hx (TM.mem_neg hAg.2.2.2.2.2.1) (hir 2)
    · exact hir 2
    · exact hir 3
    · exact TM.mem_mul hx (TM.mem_neg hB1.2.1) (hir 4)
    · exact TM.mem_mul hx (TM.mem_sub (TM.mem_mul hx hB1.2.1 hB1.2.2.2.2.2.1) hB1.2.2.1) (hir 5)
    · exact hir 4
    · exact TM.mem_mul hx (TM.mem_neg hB1.2.2.2.2.2.1) (hir 5)
    · exact hir 5
    · exact hir 6
    · exact hir 7
    · exact hir 8
    · exact hir 9
  · have hf : Chol.isCholXNonzero i j = false := Bool.eq_false_iff.mpr hnz
    unfold Chol.isCholXNonzero at hf
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hf
    have htm : Chol.cholInvTTM s i j = TM.exact 0 := by
      unfold Chol.cholInvTTM; simp only [hf.1.1.1.1.1.1, ite_false]; split_ifs <;> simp_all
    have hu : Chol.unitU R i j = 0 := by
      unfold Chol.unitU; simp only [hf.1.1.1.1.1.1, ite_false]; split_ifs <;> simp_all
    rw [htm, hu, zero_mul]
    simpa using TM.mem_exact (coordSub s R) 0

end Bank
end
end W4_CoupledCluster.CCN2Integrals

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed
noncomputable section

set_option maxHeartbeats 30000000

private theorem xCheckL : ∀ i j, (invW 0 i j).check (Chol.cholInvTTM 0 i j) = true :=
  by decide +kernel
private theorem xCheckR : ∀ i j, (invW 1 i j).check (Chol.cholInvTTM 1 i j) = true :=
  by decide +kernel

theorem invMem {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
    (invW s i j).model.Mem (coordSub s R) (n2CholeskyInvT R i j) := by
  refine Witness.sound (coordSub_bound hR) (Bank.invModel_sound hR i j) ?_
  fin_cases s
  · exact xCheckL i j
  · exact xCheckR i j

end
end W4_CoupledCluster.CCN2RHFBranch
