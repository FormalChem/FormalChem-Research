import Conjectures.CoupledCluster.CCN2ERI0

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

set_option maxHeartbeats 15000000 in
theorem overlap_chol_right : overlapCholCheck 1 = true := by decide +kernel

theorem overlap_chol_checked : ∀ s : SubInt, overlapCholCheck s = true := by
  intro s
  fin_cases s
  · exact overlap_chol_left
  · exact overlap_chol_right

private theorem peel_nat_eq {p : FastTM.NatTM} {f : FastTM.NatTM → Bool} {Q : Prop}
    (h : FastTM.forceNatTM p f = true) (k : ∀ x, x = p → f x = true → Q) : Q :=
  k p rfl (by rwa [FastTM.forceNatTM_eq] at h)

private theorem peel_tm_eq {p : TM} {f : TM → Bool} {Q : Prop}
    (h : N2TM.forceTM p f = true) (k : ∀ x, x = p → f x = true → Q) : Q :=
  k p rfl (by rwa [N2TM.forceTM_eq] at h)

private theorem peel_b3_eq {p : Block3TM} {f : Block3TM → Bool} {Q : Prop}
    (h : forceBlock3TM p f = true) (k : ∀ x, x = p → f x = true → Q) : Q :=
  k p rfl (by rwa [forceBlock3TM_eq] at h)

private theorem overlap_chol_parts (s : SubInt) :
    checkOvOk (FastTM.fastOverlap s 0 0) (FastTM.fastOverlap s 0 1) (FastTM.fastOverlap s 0 2)
      (FastTM.fastOverlap s 1 1) (FastTM.fastOverlap s 1 2) (FastTM.fastOverlap s 2 2)
      (FastTM.fastOverlap s 3 3) (FastTM.fastOverlap s 3 4) (FastTM.fastOverlap s 3 5)
      (FastTM.fastOverlap s 4 4) (FastTM.fastOverlap s 4 5) (FastTM.fastOverlap s 5 5)
      (FastTM.fastOverlap s 6 6) (FastTM.fastOverlap s 7 7) (FastTM.fastOverlap s 8 8)
      (FastTM.fastOverlap s 9 9) = true ∧
    checkOvEnv s (FastTM.toTM (FastTM.fastOverlap s 0 0)) (FastTM.toTM (FastTM.fastOverlap s 0 1))
      (FastTM.toTM (FastTM.fastOverlap s 0 2)) (FastTM.toTM (FastTM.fastOverlap s 1 1))
      (FastTM.toTM (FastTM.fastOverlap s 1 2)) (FastTM.toTM (FastTM.fastOverlap s 2 2))
      (FastTM.toTM (FastTM.fastOverlap s 3 3)) (FastTM.toTM (FastTM.fastOverlap s 3 4))
      (FastTM.toTM (FastTM.fastOverlap s 3 5)) (FastTM.toTM (FastTM.fastOverlap s 4 4))
      (FastTM.toTM (FastTM.fastOverlap s 4 5)) (FastTM.toTM (FastTM.fastOverlap s 5 5))
      (FastTM.toTM (FastTM.fastOverlap s 6 6)) (FastTM.toTM (FastTM.fastOverlap s 7 7))
      (FastTM.toTM (FastTM.fastOverlap s 8 8)) (FastTM.toTM (FastTM.fastOverlap s 9 9)) = true ∧
    checkPiv (agTM s) (b1uTM s) (pivotTM s 6) (pivotTM s 7) (pivotTM s 8) (pivotTM s 9) = true ∧
    checkCholL s (agTM s) (b1uTM s)
      (sqrtPivotTM s 0) (sqrtPivotTM s 1) (sqrtPivotTM s 2)
      (sqrtPivotTM s 3) (sqrtPivotTM s 4) (sqrtPivotTM s 5)
      (sqrtPivotTM s 6) (sqrtPivotTM s 7) (sqrtPivotTM s 8) (sqrtPivotTM s 9) = true ∧
    checkCholX s (agTM s) (b1uTM s)
      (invRootPivotTM s 0) (invRootPivotTM s 1) (invRootPivotTM s 2)
      (invRootPivotTM s 3) (invRootPivotTM s 4) (invRootPivotTM s 5)
      (invRootPivotTM s 6) (invRootPivotTM s 7) (invRootPivotTM s 8) (invRootPivotTM s 9) = true := by
  have h := overlap_chol_checked s
  unfold overlapCholCheck at h
  refine peel_nat_eq h fun o00 ho00 h => peel_nat_eq h fun o01 ho01 h => peel_nat_eq h fun o02 ho02 h =>
    peel_nat_eq h fun o11 ho11 h => peel_nat_eq h fun o12 ho12 h => peel_nat_eq h fun o22 ho22 h =>
    peel_nat_eq h fun o33 ho33 h => peel_nat_eq h fun o34 ho34 h => peel_nat_eq h fun o35 ho35 h =>
    peel_nat_eq h fun o44 ho44 h => peel_nat_eq h fun o45 ho45 h => peel_nat_eq h fun o55 ho55 h =>
    peel_nat_eq h fun o66 ho66 h => peel_nat_eq h fun o77 ho77 h => peel_nat_eq h fun o88 ho88 h =>
    peel_nat_eq h fun o99 ho99 h =>
    peel_tm_eq h fun t00 ht00 h => peel_tm_eq h fun t01 ht01 h => peel_tm_eq h fun t02 ht02 h =>
    peel_tm_eq h fun t11 ht11 h => peel_tm_eq h fun t12 ht12 h => peel_tm_eq h fun t22 ht22 h =>
    peel_tm_eq h fun t33 ht33 h => peel_tm_eq h fun t34 ht34 h => peel_tm_eq h fun t35 ht35 h =>
    peel_tm_eq h fun t44 ht44 h => peel_tm_eq h fun t45 ht45 h => peel_tm_eq h fun t55 ht55 h =>
    peel_tm_eq h fun t66 ht66 h => peel_tm_eq h fun t77 ht77 h => peel_tm_eq h fun t88 ht88 h =>
    peel_tm_eq h fun t99 ht99 h =>
    peel_b3_eq h fun ag hag h => peel_b3_eq h fun b1 hb1 h =>
    peel_tm_eq h fun d6 hd6 h => peel_tm_eq h fun d7 hd7 h => peel_tm_eq h fun d8 hd8 h => peel_tm_eq h fun d9 hd9 h =>
    peel_tm_eq h fun sq0 hsq0 h => peel_tm_eq h fun sq1 hsq1 h => peel_tm_eq h fun sq2 hsq2 h =>
    peel_tm_eq h fun sq3 hsq3 h => peel_tm_eq h fun sq4 hsq4 h => peel_tm_eq h fun sq5 hsq5 h =>
    peel_tm_eq h fun sq6 hsq6 h => peel_tm_eq h fun sq7 hsq7 h => peel_tm_eq h fun sq8 hsq8 h =>
    peel_tm_eq h fun sq9 hsq9 h =>
    peel_tm_eq h fun ir0 hir0 h => peel_tm_eq h fun ir1 hir1 h => peel_tm_eq h fun ir2 hir2 h =>
    peel_tm_eq h fun ir3 hir3 h => peel_tm_eq h fun ir4 hir4 h => peel_tm_eq h fun ir5 hir5 h =>
    peel_tm_eq h fun ir6 hir6 h => peel_tm_eq h fun ir7 hir7 h => peel_tm_eq h fun ir8 hir8 h =>
    peel_tm_eq h fun ir9 hir9 h => ?_
  simp only [Bool.and_eq_true_iff] at h
  have hAg : agTM s = ag := by
    rw [hag, forceBlock3TMOf_eq, ht00, ht01, ht02, ht11, ht12, ht22, ho00, ho01, ho02, ho11, ho12, ho22]; rfl
  have hB1 : b1uTM s = b1 := by
    rw [hb1, forceBlock3TMOf_eq, ht33, ht34, ht35, ht44, ht45, ht55, ho33, ho34, ho35, ho44, ho45, ho55]; rfl
  have hd6' : pivotTM s 6 = d6 := by rw [hd6, ht66, ho66]; rfl
  have hd7' : pivotTM s 7 = d7 := by rw [hd7, ht77, ho77]; rfl
  have hd8' : pivotTM s 8 = d8 := by rw [hd8, ht88, ho88]; rfl
  have hd9' : pivotTM s 9 = d9 := by rw [hd9, ht99, ho99]; rfl
  have hsq0' : sqrtPivotTM s 0 = sq0 := by rw [hsq0, ← hAg]; rfl
  have hsq1' : sqrtPivotTM s 1 = sq1 := by rw [hsq1, ← hAg]; rfl
  have hsq2' : sqrtPivotTM s 2 = sq2 := by rw [hsq2, ← hAg]; rfl
  have hsq3' : sqrtPivotTM s 3 = sq3 := by rw [hsq3, ← hB1]; rfl
  have hsq4' : sqrtPivotTM s 4 = sq4 := by rw [hsq4, ← hB1]; rfl
  have hsq5' : sqrtPivotTM s 5 = sq5 := by rw [hsq5, ← hB1]; rfl
  have hsq6' : sqrtPivotTM s 6 = sq6 := by rw [hsq6, ← hd6']; rfl
  have hsq7' : sqrtPivotTM s 7 = sq7 := by rw [hsq7, ← hd7']; rfl
  have hsq8' : sqrtPivotTM s 8 = sq8 := by rw [hsq8, ← hd8']; rfl
  have hsq9' : sqrtPivotTM s 9 = sq9 := by rw [hsq9, ← hd9']; rfl
  have hir0' : invRootPivotTM s 0 = ir0 := by rw [hir0, ← hAg]; rfl
  have hir1' : invRootPivotTM s 1 = ir1 := by rw [hir1, ← hAg]; rfl
  have hir2' : invRootPivotTM s 2 = ir2 := by rw [hir2, ← hAg]; rfl
  have hir3' : invRootPivotTM s 3 = ir3 := by rw [hir3, ← hB1]; rfl
  have hir4' : invRootPivotTM s 4 = ir4 := by rw [hir4, ← hB1]; rfl
  have hir5' : invRootPivotTM s 5 = ir5 := by rw [hir5, ← hB1]; rfl
  have hir6' : invRootPivotTM s 6 = ir6 := by rw [hir6, ← hd6']; rfl
  have hir7' : invRootPivotTM s 7 = ir7 := by rw [hir7, ← hd7']; rfl
  have hir8' : invRootPivotTM s 8 = ir8 := by rw [hir8, ← hd8']; rfl
  have hir9' : invRootPivotTM s 9 = ir9 := by rw [hir9, ← hd9']; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← ho00, ← ho01, ← ho02, ← ho11, ← ho12, ← ho22, ← ho33, ← ho34, ← ho35,
      ← ho44, ← ho45, ← ho55, ← ho66, ← ho77, ← ho88, ← ho99]
    exact h.1.1.1.1
  · rw [← ho00, ← ho01, ← ho02, ← ho11, ← ho12, ← ho22, ← ho33, ← ho34, ← ho35,
      ← ho44, ← ho45, ← ho55, ← ho66, ← ho77, ← ho88, ← ho99,
      ← ht00, ← ht01, ← ht02, ← ht11, ← ht12, ← ht22, ← ht33, ← ht34, ← ht35,
      ← ht44, ← ht45, ← ht55, ← ht66, ← ht77, ← ht88, ← ht99]
    exact h.1.1.1.2
  · rw [hAg, hB1, hd6', hd7', hd8', hd9']
    exact h.1.1.2
  · rw [hAg, hB1, hsq0', hsq1', hsq2', hsq3', hsq4', hsq5', hsq6', hsq7', hsq8', hsq9']
    exact h.1.2
  · rw [hAg, hB1, hir0', hir1', hir2', hir3', hir4', hir5', hir6', hir7', hir8', hir9']
    exact h.2

private theorem fastOverlap_zero_ok :
    (FastTM.scalar 0).ok = true ∧
    checkTol epsSAO zeroEnv (FastTM.toTM (FastTM.scalar 0)) = true ∧
    checkTol epsSAO zeroEnv (TM.exact 0) = true := by decide +kernel

private theorem upper_same_irrep_iff (i j : AO) :
    (i ≤ j ∧ irrep i = irrep j) ↔
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
      (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨
      (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5) ∨
      (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 5) ∨
      (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) ∨ (i = 8 ∧ j = 8) ∨ (i = 9 ∧ j = 9) := by
  decide +revert

theorem fastOverlap_ok_upper (s : SubInt) (i j : AO) (hij : i ≤ j) :
    (FastTM.fastOverlap s i j).ok = true := by
  by_cases hir : irrep i = irrep j
  · have hov := (overlap_chol_parts s).1
    unfold checkOvOk at hov
    simp only [Bool.and_eq_true_iff] at hov
    rcases (upper_same_irrep_iff i j).mp ⟨hij, hir⟩ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.2
    · exact hov.1.1.1.1.2
    · exact hov.1.1.1.2
    · exact hov.1.1.2
    · exact hov.1.2
    · exact hov.2
  · simp only [FastTM.fastOverlap, hir, ite_false]
    exact fastOverlap_zero_ok.1

theorem fastOverlap_eq (s : SubInt) (i j : AO) :
    FastTM.toTM (FastTM.fastOverlap s i j) = (overlapF i j).tm s := by
  apply FastTM.fastOverlap_matches
  rcases le_total i j with h | h
  · exact fastOverlap_ok_upper s i j h
  · have hsym : FastTM.fastOverlap s i j = FastTM.fastOverlap s j i := by
      by_cases h' : irrep i = irrep j
      · simp [FastTM.fastOverlap, h', min_comm, max_comm]
      · have h'' : irrep j ≠ irrep i := Ne.symm h'
        simp [FastTM.fastOverlap, h', h'']
    rw [hsym]
    exact fastOverlap_ok_upper s j i h

private theorem overlapEnv_zero_of_ne_irrep_ok :
    ∀ s : SubInt, ∀ i j : AO, irrep i ≠ irrep j → eqPolyEnv (overlapEnv s i j) zeroEnv = true := by
  decide +kernel

theorem overlap_env_upper_ok (s : SubInt) (i j : AO) (hij : i ≤ j) :
    checkTol epsSAO (overlapEnv s i j) (FastTM.toTM (FastTM.fastOverlap s i j)) = true := by
  by_cases hir : irrep i = irrep j
  · have hov := (overlap_chol_parts s).2.1
    unfold checkOvEnv at hov
    simp only [Bool.and_eq_true_iff] at hov
    rcases (upper_same_irrep_iff i j).mp ⟨hij, hir⟩ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.1.2
    · exact hov.1.1.1.1.1.2
    · exact hov.1.1.1.1.2
    · exact hov.1.1.1.2
    · exact hov.1.1.2
    · exact hov.1.2
    · exact hov.2
  · have hz : overlapEnv s i j = zeroEnv := eqPolyEnv_eq (overlapEnv_zero_of_ne_irrep_ok s i j hir)
    simp only [FastTM.fastOverlap, hir, ite_false, hz]
    exact fastOverlap_zero_ok.2.1

def isCholLNonzero (i j : AO) : Bool :=
  (i == j) || (i == 1 && j == 0) || (i == 2 && j == 0) || (i == 2 && j == 1) ||
  (i == 4 && j == 3) || (i == 5 && j == 3) || (i == 5 && j == 4)

def isCholXNonzero (i j : AO) : Bool :=
  (i == j) || (i == 0 && j == 1) || (i == 0 && j == 2) || (i == 1 && j == 2) ||
  (i == 3 && j == 4) || (i == 3 && j == 5) || (i == 4 && j == 5)

theorem isCholLNonzero_iff (i j : AO) :
    isCholLNonzero i j = true ↔
      (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
      (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
      (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨
      (i = 5 ∧ j = 3) ∨ (i = 5 ∧ j = 4) ∨ (i = 5 ∧ j = 5) ∨
      (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) ∨ (i = 8 ∧ j = 8) ∨ (i = 9 ∧ j = 9) := by
  decide +revert

theorem isCholXNonzero_iff (i j : AO) :
    isCholXNonzero i j = true ↔
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
      (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨
      (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5) ∨
      (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 5) ∨
      (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) ∨ (i = 8 ∧ j = 8) ∨ (i = 9 ∧ j = 9) := by
  decide +revert

private theorem cholLEnv_zero_of_false_ok :
    ∀ s : SubInt, ∀ i j : AO, isCholLNonzero i j = false → eqPolyEnv (cholLEnv s i j) zeroEnv = true := by
  decide +kernel

private theorem cholInvTEnv_zero_of_false_ok :
    ∀ s : SubInt, ∀ i j : AO, isCholXNonzero i j = false → eqPolyEnv (cholInvTEnv s i j) zeroEnv = true := by
  decide +kernel

theorem cholL_checked (s : SubInt) (i j : AO) :
    checkTol epsSAO (cholLEnv s i j) (cholLTM s i j) = true := by
  by_cases hnz : isCholLNonzero i j = true
  · have hl := (overlap_chol_parts s).2.2.2.1
    unfold checkCholL at hl
    simp only [Bool.and_eq_true_iff] at hl
    rcases (isCholLNonzero_iff i j).mp hnz with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp only [cholLTM, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false]
    · exact hl.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · exact hl.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hl.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hl.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hl.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hl.1.1.1.1.1.1.1.1.1.1.2
    · exact hl.1.1.1.1.1.1.1.1.1.2
    · exact hl.1.1.1.1.1.1.1.1.2
    · exact hl.1.1.1.1.1.1.1.2
    · exact hl.1.1.1.1.1.1.2
    · exact hl.1.1.1.1.1.2
    · exact hl.1.1.1.1.2
    · exact hl.1.1.1.2
    · exact hl.1.1.2
    · exact hl.1.2
    · exact hl.2
  · have hf : isCholLNonzero i j = false := Bool.eq_false_iff.mpr hnz
    have htm : cholLTM s i j = TM.exact 0 := by
      unfold isCholLNonzero at hf
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hf
      unfold cholLTM
      simp only [hf.1.1.1.1.1.1, ite_false]
      split_ifs <;> simp_all
    rw [eqPolyEnv_eq (cholLEnv_zero_of_false_ok s i j hf), htm]
    exact fastOverlap_zero_ok.2.2

theorem cholInvT_checked (s : SubInt) (i j : AO) :
    checkTol epsSAO (cholInvTEnv s i j) (cholInvTTM s i j) = true := by
  by_cases hnz : isCholXNonzero i j = true
  · have hx := (overlap_chol_parts s).2.2.2.2
    unfold checkCholX at hx
    simp only [Bool.and_eq_true_iff] at hx
    rcases (isCholXNonzero_iff i j).mp hnz with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp only [cholInvTTM, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false]
    · exact hx.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · exact hx.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hx.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hx.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hx.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hx.1.1.1.1.1.1.1.1.1.1.2
    · exact hx.1.1.1.1.1.1.1.1.1.2
    · exact hx.1.1.1.1.1.1.1.1.2
    · exact hx.1.1.1.1.1.1.1.2
    · exact hx.1.1.1.1.1.1.2
    · exact hx.1.1.1.1.1.2
    · exact hx.1.1.1.1.2
    · exact hx.1.1.1.2
    · exact hx.1.1.2
    · exact hx.1.2
    · exact hx.2
  · have hf : isCholXNonzero i j = false := Bool.eq_false_iff.mpr hnz
    have htm : cholInvTTM s i j = TM.exact 0 := by
      unfold isCholXNonzero at hf
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hf
      unfold cholInvTTM
      simp only [hf.1.1.1.1.1.1, ite_false]
      split_ifs <;> simp_all
    rw [eqPolyEnv_eq (cholInvTEnv_zero_of_false_ok s i j hf), htm]
    exact fastOverlap_zero_ok.2.2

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

theorem ao_cases (i : AO) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  decide +revert

theorem pivot_safeHalf (s : SubInt) (i : AO) : N2TM.safeHalf (pivotTM s i) = true := by
  have hp := (overlap_chol_parts s).2.2.1
  unfold checkPiv at hp
  simp only [Bool.and_eq_true_iff] at hp
  rcases ao_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp.1.1.1.1.1.1.1.1.1
  · exact hp.1.1.1.1.1.1.1.1.2
  · exact hp.1.1.1.1.1.1.1.2
  · exact hp.1.1.1.1.1.1.2
  · exact hp.1.1.1.1.1.2
  · exact hp.1.1.1.1.2
  · exact hp.1.1.1.2
  · exact hp.1.1.2
  · exact hp.1.2
  · exact hp.2

theorem pivotTM_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i : AO) :
    (pivotTM s i).Mem (coordSub s R) (pivot i R) := by
  have hAg := block3TM_sound (i0 := 0) (i1 := 1) (i2 := 2)
    (h0 := cholInvHints s 0) (h1 := cholInvHints s 1) hR (pivot_safeHalf s 0) (pivot_safeHalf s 1)
  have hB1 := block3TM_sound (i0 := 3) (i1 := 4) (i2 := 5)
    (h0 := cholInvHints s 2) (h1 := cholInvHints s 3) hR (pivot_safeHalf s 3) (pivot_safeHalf s 4)
  fin_cases i
  · exact hAg.1
  · exact hAg.2.2.2.1
  · exact hAg.2.2.2.2.2.2
  · exact hB1.1
  · exact hB1.2.2.2.1
  · exact hB1.2.2.2.2.2.2
  · simp only [pivotTM, pivot]; rw [fastOverlap_eq]; exact N2TM.fitN_sound (coordSub_bound hR) ((overlapF 6 6).valid s hR)
  · simp only [pivotTM, pivot]; rw [fastOverlap_eq]; exact N2TM.fitN_sound (coordSub_bound hR) ((overlapF 7 7).valid s hR)
  · simp only [pivotTM, pivot]; rw [fastOverlap_eq]; exact N2TM.fitN_sound (coordSub_bound hR) ((overlapF 8 8).valid s hR)
  · simp only [pivotTM, pivot]; rw [fastOverlap_eq]; exact N2TM.fitN_sound (coordSub_bound hR) ((overlapF 9 9).valid s hR)

theorem pivot_lower_sub {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i : AO) :
    (1 : ℝ) / 2 ≤ pivot i R :=
  N2TM.safeHalf_lower (coordSub_bound hR) (pivotTM_sound hR i) (pivot_safeHalf s i)

theorem pivot_lower {R : ℝ} (hR : R ∈ n2Neighborhood) (i : AO) :
    (1 : ℝ) / 2 ≤ pivot i R := by
  rcases neighborhood_cover hR with h0 | h1
  · exact pivot_lower_sub h0 i
  · exact pivot_lower_sub h1 i

theorem pivot_pos {R : ℝ} (hR : R ∈ n2Neighborhood) (i : AO) : 0 < pivot i R :=
  lt_of_lt_of_le (by norm_num) (pivot_lower hR i)

private theorem block3_ldlt {i0 i1 i2 : AO} {R : ℝ}
    (h0 : (block3Of i0 i1 i2).d0 R ≠ 0) (h1 : (block3Of i0 i1 i2).d1 R ≠ 0) :
    let B := block3Of i0 i1 i2
    n2SAOOverlap R i0 i0 = B.d0 R ∧
    n2SAOOverlap R i0 i1 = B.l10 R * B.d0 R ∧
    n2SAOOverlap R i0 i2 = B.l20 R * B.d0 R ∧
    n2SAOOverlap R i1 i1 = B.l10 R * B.l10 R * B.d0 R + B.d1 R ∧
    n2SAOOverlap R i1 i2 = B.l10 R * B.l20 R * B.d0 R + B.l21 R * B.d1 R ∧
    n2SAOOverlap R i2 i2 = B.l20 R * B.l20 R * B.d0 R + B.l21 R * B.l21 R * B.d1 R + B.d2 R := by
  dsimp only [block3Of] at h0 h1 ⊢
  have h1' : n2SAOOverlap R i0 i0 * n2SAOOverlap R i1 i1 - n2SAOOverlap R i0 i1 ^ 2 ≠ 0 := by
    intro h; apply h1; field_simp [h0]; linarith
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [h0, h1, h1'] <;> ring

private theorem sum_fin10 (f : Fin 10 → ℝ) :
    ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
  ring

theorem unitL_mul_diag_mul_transpose {R : ℝ} (hR : R ∈ n2Neighborhood) :
    unitL R * diagonal (fun i => pivot i R) * (unitL R)ᵀ = n2SAOOverlap R := by
  have hAg := block3_ldlt (i0 := 0) (i1 := 1) (i2 := 2)
    (pivot_pos hR 0).ne' (pivot_pos hR 1).ne'
  have hB1 := block3_ldlt (i0 := 3) (i1 := 4) (i2 := 5)
    (pivot_pos hR 3).ne' (pivot_pos hR 4).ne'
  have hsym := n2SAOOverlap_symm R
  have hzero : ∀ i j : AO, irrep i ≠ irrep j → n2SAOOverlap R i j = 0 := by
    intro i j h
    simp [n2SAOOverlap, overlapF, h, F.rat, F.const, K.rat]
  ext i j
  rw [Matrix.mul_apply, sum_fin10]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rcases ao_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ao_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [unitL, pivot, agB, b1uB, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
  all_goals first
    | exact (hzero _ _ (by decide)).symm
    | rfl
    | (rw [hsym]; linarith [hAg.1, hAg.2.1, hAg.2.2.1, hAg.2.2.2.1, hAg.2.2.2.2.1, hAg.2.2.2.2.2,
        hB1.1, hB1.2.1, hB1.2.2.1, hB1.2.2.2.1, hB1.2.2.2.2.1, hB1.2.2.2.2.2])
    | linarith [hAg.1, hAg.2.1, hAg.2.2.1, hAg.2.2.2.1, hAg.2.2.2.2.1, hAg.2.2.2.2.2,
        hB1.1, hB1.2.1, hB1.2.2.1, hB1.2.2.2.1, hB1.2.2.2.2.1, hB1.2.2.2.2.2]

theorem unitL_transpose_mul_unitU (R : ℝ) : (unitL R)ᵀ * unitU R = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin10]
  simp only [Matrix.transpose_apply]
  rcases ao_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ao_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [unitL, unitU, Matrix.one_apply, Fin.isValue, Fin.reduceEq, and_self, and_false,
      false_and, ite_true, ite_false, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
  all_goals ring

end Chol

/-- Positive lower-triangular block-diagonal Cholesky factor `L(R)` (`L * Lᵀ = S`). -/
def n2CholeskyL (R : ℝ) : Mat :=
  Chol.unitL R * diagonal (fun i => Real.sqrt (Chol.pivot i R))

/-- Upper-triangular Cholesky inverse transpose `L(R)^{-T}` (`Xᵀ * S * X = 1`). -/
def n2CholeskyInvT (R : ℝ) : Mat :=
  Chol.unitU R * diagonal (fun i => (Real.sqrt (Chol.pivot i R))⁻¹)

theorem n2CholeskyL_diag_pos {R : ℝ} (hR : R ∈ n2Neighborhood) (i : AO) :
    0 < n2CholeskyL R i i := by
  simp only [n2CholeskyL, Matrix.mul_diagonal, Chol.unitL, ite_true, one_mul]
  exact Real.sqrt_pos.mpr (Chol.pivot_pos hR i)

theorem n2CholeskyL_mul_transpose {R : ℝ} (hR : R ∈ n2Neighborhood) :
    n2CholeskyL R * (n2CholeskyL R)ᵀ = n2SAOOverlap R := by
  rw [n2CholeskyL, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Chol.unitL R), Matrix.diagonal_mul_diagonal]
  have hsq : diagonal (fun i => Real.sqrt (Chol.pivot i R) * Real.sqrt (Chol.pivot i R)) =
      diagonal (fun i => Chol.pivot i R) := by
    congr 1; funext i; exact Real.mul_self_sqrt (Chol.pivot_pos hR i).le
  rw [hsq]
  exact Chol.unitL_mul_diag_mul_transpose hR

theorem n2CholeskyL_transpose_mul_invT {R : ℝ} (hR : R ∈ n2Neighborhood) :
    (n2CholeskyL R)ᵀ * n2CholeskyInvT R = 1 := by
  rw [n2CholeskyL, n2CholeskyInvT, Matrix.transpose_mul, Matrix.diagonal_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc (diagonal _), Chol.unitL_transpose_mul_unitU,
    Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (Chol.pivot_pos hR i)).ne']
  · simp [h]

theorem n2CholeskyInvT_metric {R : ℝ} (hR : R ∈ n2Neighborhood) :
    (n2CholeskyInvT R)ᵀ * n2SAOOverlap R * n2CholeskyInvT R = 1 := by
  rw [← n2CholeskyL_mul_transpose hR]
  have h1 : (n2CholeskyInvT R)ᵀ * n2CholeskyL R = 1 := by
    have ht := congrArg Matrix.transpose (n2CholeskyL_transpose_mul_invT hR)
    simpa [Matrix.transpose_mul] using ht
  calc (n2CholeskyInvT R)ᵀ * (n2CholeskyL R * (n2CholeskyL R)ᵀ) * n2CholeskyInvT R
      = ((n2CholeskyInvT R)ᵀ * n2CholeskyL R) * ((n2CholeskyL R)ᵀ * n2CholeskyInvT R) := by
        simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [h1, n2CholeskyL_transpose_mul_invT hR]
    _ = 1 := Matrix.one_mul 1

private theorem block3_smooth {i0 i1 i2 : AO}
    (h0 : ∀ R ∈ n2Neighborhood, (Chol.block3Of i0 i1 i2).d0 R ≠ 0)
    (h1 : ∀ R ∈ n2Neighborhood, (Chol.block3Of i0 i1 i2).d1 R ≠ 0) :
    let B := Chol.block3Of i0 i1 i2
    ContDiffOn ℝ 1 B.d0 n2Neighborhood ∧
    ContDiffOn ℝ 1 B.l10 n2Neighborhood ∧
    ContDiffOn ℝ 1 B.l20 n2Neighborhood ∧
    ContDiffOn ℝ 1 B.d1 n2Neighborhood ∧
    ContDiffOn ℝ 1 B.l21 n2Neighborhood ∧
    ContDiffOn ℝ 1 B.d2 n2Neighborhood := by
  have hs (a b : AO) : ContDiffOn ℝ 1 (fun R => n2SAOOverlap R a b) n2Neighborhood :=
    (Sym.overlapF a b).smooth.contDiffOn
  have hd0 : ContDiffOn ℝ 1 (Chol.block3Of i0 i1 i2).d0 n2Neighborhood := hs i0 i0
  have hl10 : ContDiffOn ℝ 1 (Chol.block3Of i0 i1 i2).l10 n2Neighborhood :=
    (hs i0 i1).div hd0 h0
  have hl20 : ContDiffOn ℝ 1 (Chol.block3Of i0 i1 i2).l20 n2Neighborhood :=
    (hs i0 i2).div hd0 h0
  have hd1 : ContDiffOn ℝ 1 (Chol.block3Of i0 i1 i2).d1 n2Neighborhood :=
    (hs i1 i1).sub ((hs i0 i1).mul hl10)
  have hu21 : ContDiffOn ℝ 1 (Chol.block3Of i0 i1 i2).u21 n2Neighborhood :=
    (hs i1 i2).sub ((hs i0 i2).mul hl10)
  have hl21 : ContDiffOn ℝ 1 (Chol.block3Of i0 i1 i2).l21 n2Neighborhood :=
    hu21.div hd1 h1
  have hd2 : ContDiffOn ℝ 1 (Chol.block3Of i0 i1 i2).d2 n2Neighborhood :=
    ((hs i2 i2).sub ((hs i0 i2).mul hl20)).sub (hu21.mul hl21)
  exact ⟨hd0, hl10, hl20, hd1, hl21, hd2⟩

attribute [local irreducible] Chol.block3Of Sym.overlapF in
theorem n2CholeskyL_smooth : ContDiffOn ℝ 1 n2CholeskyL n2Neighborhood := by
  have hAg := block3_smooth (i0 := 0) (i1 := 1) (i2 := 2)
    (fun R hR => (Chol.pivot_pos hR 0).ne') (fun R hR => (Chol.pivot_pos hR 1).ne')
  have hB1 := block3_smooth (i0 := 3) (i1 := 4) (i2 := 5)
    (fun R hR => (Chol.pivot_pos hR 3).ne') (fun R hR => (Chol.pivot_pos hR 4).ne')
  have hpiv : ∀ j : AO, ContDiffOn ℝ 1 (Chol.pivot j) n2Neighborhood := by
    intro j; fin_cases j
    · exact hAg.1
    · exact hAg.2.2.2.1
    · exact hAg.2.2.2.2.2
    · exact hB1.1
    · exact hB1.2.2.2.1
    · exact hB1.2.2.2.2.2
    · exact (Sym.overlapF 6 6).smooth.contDiffOn
    · exact (Sym.overlapF 7 7).smooth.contDiffOn
    · exact (Sym.overlapF 8 8).smooth.contDiffOn
    · exact (Sym.overlapF 9 9).smooth.contDiffOn
  apply contDiffOn_pi.mpr; intro i
  apply contDiffOn_pi.mpr; intro j
  simp only [n2CholeskyL, Matrix.mul_diagonal]
  have hsq : ContDiffOn ℝ 1 (fun R => Real.sqrt (Chol.pivot j R)) n2Neighborhood :=
    (hpiv j).sqrt (fun R hR => (Chol.pivot_pos hR j).ne')
  refine ContDiffOn.mul ?_ hsq
  unfold Chol.unitL
  split_ifs
  all_goals first
    | exact contDiffOn_const
    | exact hAg.2.1
    | exact hAg.2.2.1
    | exact hAg.2.2.2.2.1
    | exact hB1.2.1
    | exact hB1.2.2.1
    | exact hB1.2.2.2.2.1

attribute [local irreducible] Chol.block3Of Sym.overlapF in
theorem n2CholeskyInvT_smooth : ContDiffOn ℝ 1 n2CholeskyInvT n2Neighborhood := by
  have hAg := block3_smooth (i0 := 0) (i1 := 1) (i2 := 2)
    (fun R hR => (Chol.pivot_pos hR 0).ne') (fun R hR => (Chol.pivot_pos hR 1).ne')
  have hB1 := block3_smooth (i0 := 3) (i1 := 4) (i2 := 5)
    (fun R hR => (Chol.pivot_pos hR 3).ne') (fun R hR => (Chol.pivot_pos hR 4).ne')
  have hpiv : ∀ j : AO, ContDiffOn ℝ 1 (Chol.pivot j) n2Neighborhood := by
    intro j; fin_cases j
    · exact hAg.1
    · exact hAg.2.2.2.1
    · exact hAg.2.2.2.2.2
    · exact hB1.1
    · exact hB1.2.2.2.1
    · exact hB1.2.2.2.2.2
    · exact (Sym.overlapF 6 6).smooth.contDiffOn
    · exact (Sym.overlapF 7 7).smooth.contDiffOn
    · exact (Sym.overlapF 8 8).smooth.contDiffOn
    · exact (Sym.overlapF 9 9).smooth.contDiffOn
  apply contDiffOn_pi.mpr; intro i
  apply contDiffOn_pi.mpr; intro j
  simp only [n2CholeskyInvT, Matrix.mul_diagonal]
  have hinvsq : ContDiffOn ℝ 1 (fun R => (Real.sqrt (Chol.pivot j R))⁻¹) n2Neighborhood :=
    ((hpiv j).sqrt (fun R hR => (Chol.pivot_pos hR j).ne')).inv
      (fun R hR => (Real.sqrt_pos.mpr (Chol.pivot_pos hR j)).ne')
  refine ContDiffOn.mul ?_ hinvsq
  unfold Chol.unitU
  split_ifs
  all_goals first
    | exact contDiffOn_const
    | exact hAg.2.1.neg
    | exact (hAg.2.1.mul hAg.2.2.2.2.1).sub hAg.2.2.1
    | exact hAg.2.2.2.2.1.neg
    | exact hB1.2.1.neg
    | exact (hB1.2.1.mul hB1.2.2.2.2.1).sub hB1.2.2.1
    | exact hB1.2.2.2.2.1.neg

-- ============================================================================
-- 8. Kernel-Verified 2-Subinterval Degree-7 Envelopes for S, h1, L, L^{-T}
-- ============================================================================

namespace Bank

def overlapCheck (s : SubInt) (i j : AO) : Bool :=
  checkTol epsSAO (overlapEnv s i j) (FastTM.toTM (FastTM.fastOverlap s i j))

def coreCheck (s : SubInt) (i j : AO) : Bool :=
  checkTol epsSAO (coreEnv s i j) ((Sym.coreF i j).tm s)

theorem coreFastCheck_sound (s : SubInt) (i j : AO) (h : coreFastCheck s i j = true) :
    coreCheck s i j = true := by
  have hok : (FastTM.fastCore s i j).ok = true := by
    simp only [coreFastCheck, checkTol, N2TM.forceTM_eq, PolyEnv.residual, TM.tighten, TM.sub,
      TM.add, FastTM.toTM, Bool.and_eq_true_iff] at h
    exact h.1.1.1.1
  unfold coreCheck
  rw [← FastTM.fastCore_matches s i j hok]
  exact h

def cholLCheck (s : SubInt) (i j : AO) : Bool :=
  checkTol epsSAO (cholLEnv s i j) (Chol.cholLTM s i j)

def cholInvTCheck (s : SubInt) (i j : AO) : Bool :=
  checkTol epsSAO (cholInvTEnv s i j) (Chol.cholInvTTM s i j)

theorem overlap_upper_ok (s : SubInt) (i j : AO) (h : i ≤ j) : overlapCheck s i j = true :=
  Chol.overlap_env_upper_ok s i j h

private theorem overlapEnv_symm_ok :
    ∀ s : SubInt, ∀ i j : AO, Chol.eqPolyEnv (overlapEnv s i j) (overlapEnv s j i) = true := by
  decide +kernel

theorem overlap_ok (s : SubInt) (i j : AO) : overlapCheck s i j = true := by
  rcases le_total i j with h | h
  · exact overlap_upper_ok s i j h
  · have henv : overlapEnv s i j = overlapEnv s j i :=
      Chol.eqPolyEnv_eq (overlapEnv_symm_ok s i j)
    have hf : FastTM.fastOverlap s i j = FastTM.fastOverlap s j i := by
      by_cases h' : Sym.irrep i = Sym.irrep j
      · simp [FastTM.fastOverlap, h', min_comm, max_comm]
      · have h'' : Sym.irrep j ≠ Sym.irrep i := Ne.symm h'
        simp [FastTM.fastOverlap, h', h'']
    rw [overlapCheck, henv, hf]
    exact overlap_upper_ok s j i h

theorem cholL_ok (s : SubInt) (i j : AO) : cholLCheck s i j = true :=
  Chol.cholL_checked s i j

theorem cholInvT_ok (s : SubInt) (i j : AO) : cholInvTCheck s i j = true :=
  Chol.cholInvT_checked s i j

set_option maxHeartbeats 20000000 in
private theorem shared_core_right : ∀ i j : AO, i ≤ j → sharedCoreCheck 1 i j = true := by
  decide +kernel

theorem core_upper_1 (i j : AO) (h : i ≤ j) : coreFastCheck 1 i j = true :=
  (sharedCoreCheck_eq 1 i j).symm.trans (shared_core_right i j h)

theorem core_upper_ok (s : SubInt) (i j : AO) (h : i ≤ j) : coreCheck s i j = true := by
  apply coreFastCheck_sound
  fin_cases s
  · exact core_upper_0 i j h
  · exact core_upper_1 i j h

private theorem coreEnv_symm_ok :
    ∀ s : SubInt, ∀ i j : AO, Chol.eqPolyEnv (coreEnv s i j) (coreEnv s j i) = true := by
  decide +kernel

theorem core_ok (s : SubInt) (i j : AO) : coreCheck s i j = true := by
  rcases le_total i j with h | h
  · exact core_upper_ok s i j h
  · have henv : coreEnv s i j = coreEnv s j i :=
      Chol.eqPolyEnv_eq (coreEnv_symm_ok s i j)
    have hf : Sym.coreF i j = Sym.coreF j i := by
      by_cases h' : Sym.irrep i = Sym.irrep j
      · simp [Sym.coreF, h', min_comm, max_comm]
      · have h'' : Sym.irrep j ≠ Sym.irrep i := Ne.symm h'
        simp [Sym.coreF, h', h'']
    rw [coreCheck, henv, hf]
    exact core_upper_ok s j i h

theorem overlap_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
    (overlapEnv s i j).coeff.length ≤ 8 ∧
    |n2SAOOverlap R i j - evalSub s (overlapEnv s i j) R| ≤ 2 / 1000000000 := by
  have hok : checkTol epsSAO (overlapEnv s i j) ((Sym.overlapF i j).tm s) = true := by
    rw [← Chol.fastOverlap_eq]
    exact overlap_ok s i j
  have h := polyEnv_soundTol hR ((Sym.overlapF i j).valid s hR) hok
  exact ⟨h.1, h.2.trans epsSAO_div_D⟩

theorem core_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
    (coreEnv s i j).coeff.length ≤ 8 ∧
    |n2SAOCoreH R i j - evalSub s (coreEnv s i j) R| ≤ 2 / 1000000000 := by
  have h := polyEnv_soundTol hR ((Sym.coreF i j).valid s hR) (core_ok s i j)
  exact ⟨h.1, h.2.trans epsSAO_div_D⟩

private theorem cholLTM_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
    (Chol.cholLTM s i j).Mem (coordSub s R) (n2CholeskyL R i j) := by
  have hx := coordSub_bound hR
  simp only [n2CholeskyL, Matrix.mul_diagonal]
  by_cases hnz : Chol.isCholLNonzero i j = true
  · have hAg := Chol.block3TM_sound (i0 := 0) (i1 := 1) (i2 := 2)
      (h0 := cholInvHints s 0) (h1 := cholInvHints s 1) hR
      (Chol.pivot_safeHalf s 0) (Chol.pivot_safeHalf s 1)
    have hB1 := Chol.block3TM_sound (i0 := 3) (i1 := 4) (i2 := 5)
      (h0 := cholInvHints s 2) (h1 := cholInvHints s 3) hR
      (Chol.pivot_safeHalf s 3) (Chol.pivot_safeHalf s 4)
    have hsq (k : AO) : (Chol.sqrtPivotTM s k).Mem (coordSub s R) (Real.sqrt (Chol.pivot k R)) :=
      N2TM.sqrtTM_sound hx (Chol.pivotTM_sound hR k) (Chol.pivot_lower_sub hR k)
    rcases (Chol.isCholLNonzero_iff i j).mp hnz with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp only [Chol.cholLTM, Chol.unitL, Fin.isValue, Fin.reduceEq, and_self, and_false,
      false_and, ite_true, ite_false, one_mul]
    · exact hsq 0
    · exact TM.mem_mul hx hAg.2.1 (hsq 0)
    · exact hsq 1
    · exact TM.mem_mul hx hAg.2.2.1 (hsq 0)
    · exact TM.mem_mul hx hAg.2.2.2.2.2.1 (hsq 1)
    · exact hsq 2
    · exact hsq 3
    · exact TM.mem_mul hx hB1.2.1 (hsq 3)
    · exact hsq 4
    · exact TM.mem_mul hx hB1.2.2.1 (hsq 3)
    · exact TM.mem_mul hx hB1.2.2.2.2.2.1 (hsq 4)
    · exact hsq 5
    · exact hsq 6
    · exact hsq 7
    · exact hsq 8
    · exact hsq 9
  · have hf : Chol.isCholLNonzero i j = false := Bool.eq_false_iff.mpr hnz
    unfold Chol.isCholLNonzero at hf
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hf
    have htm : Chol.cholLTM s i j = TM.exact 0 := by
      unfold Chol.cholLTM; simp only [hf.1.1.1.1.1.1, ite_false]; split_ifs <;> simp_all
    have hu : Chol.unitL R i j = 0 := by
      unfold Chol.unitL; simp only [hf.1.1.1.1.1.1, ite_false]; split_ifs <;> simp_all
    rw [htm, hu, zero_mul]
    simpa using TM.mem_exact (coordSub s R) 0

private theorem cholInvTTM_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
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

theorem cholL_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
    (cholLEnv s i j).coeff.length ≤ 8 ∧
    |n2CholeskyL R i j - evalSub s (cholLEnv s i j) R| ≤ 2 / 1000000000 := by
  have h := polyEnv_soundTol hR (cholLTM_sound hR i j) (cholL_ok s i j)
  exact ⟨h.1, h.2.trans epsSAO_div_D⟩

theorem cholInvT_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
    (cholInvTEnv s i j).coeff.length ≤ 8 ∧
    |n2CholeskyInvT R i j - evalSub s (cholInvTEnv s i j) R| ≤ 2 / 1000000000 := by
  have h := polyEnv_soundTol hR (cholInvTTM_sound hR i j) (cholInvT_ok s i j)
  exact ⟨h.1, h.2.trans epsSAO_div_D⟩

end Bank

theorem n2CholeskyL_zero (R : ℝ) {i j : AO} (h : i < j ∨ Sym.irrep i ≠ Sym.irrep j) :
    n2CholeskyL R i j = 0 := by
  have hz : ∀ i j : AO, i < j ∨ Sym.irrep i ≠ Sym.irrep j →
      i ≠ j ∧ ¬ (i = 1 ∧ j = 0) ∧ ¬ (i = 2 ∧ j = 0) ∧ ¬ (i = 2 ∧ j = 1) ∧
      ¬ (i = 4 ∧ j = 3) ∧ ¬ (i = 5 ∧ j = 3) ∧ ¬ (i = 5 ∧ j = 4) := by decide +kernel
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz i j h
  simp only [n2CholeskyL, Matrix.mul_diagonal, Chol.unitL, h0, h1, h2, h3, h4, h5, h6,
    ite_false, zero_mul]

theorem n2CholeskyInvT_zero (R : ℝ) {i j : AO} (h : j < i ∨ Sym.irrep i ≠ Sym.irrep j) :
    n2CholeskyInvT R i j = 0 := by
  have hz : ∀ i j : AO, j < i ∨ Sym.irrep i ≠ Sym.irrep j →
      i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 1 ∧ j = 2) ∧
      ¬ (i = 3 ∧ j = 4) ∧ ¬ (i = 3 ∧ j = 5) ∧ ¬ (i = 4 ∧ j = 5) := by decide +kernel
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz i j h
  simp only [n2CholeskyInvT, Matrix.mul_diagonal, Chol.unitU, h0, h1, h2, h3, h4, h5, h6,
    ite_false, zero_mul]

/-- The inverse reuses the certified inverse-transpose entries with swapped indices. -/
def n2CholeskyInv (R : ℝ) : Mat := (n2CholeskyInvT R)ᵀ

theorem n2CholeskyInv_mul_L {R : ℝ} (hR : R ∈ n2Neighborhood) :
    n2CholeskyInv R * n2CholeskyL R = 1 := by
  simpa [n2CholeskyInv, Matrix.transpose_mul] using
    congrArg Matrix.transpose (n2CholeskyL_transpose_mul_invT hR)

theorem n2CholeskyL_mul_inv {R : ℝ} (hR : R ∈ n2Neighborhood) :
    n2CholeskyL R * n2CholeskyInv R = 1 :=
  mul_eq_one_comm.mp (n2CholeskyInv_mul_L hR)

theorem n2CholeskyInv_smooth : ContDiffOn ℝ 1 n2CholeskyInv n2Neighborhood := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  exact contDiffOn_pi.mp (contDiffOn_pi.mp n2CholeskyInvT_smooth j) i

theorem Bank.cholInv_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
    (Bank.cholInvTEnv s j i).coeff.length ≤ 8 ∧
    |n2CholeskyInv R i j - evalSub s (Bank.cholInvTEnv s j i) R| ≤ 2 / 1000000000 :=
  Bank.cholInvT_sound hR j i

end
end W4_CoupledCluster.CCN2Integrals
