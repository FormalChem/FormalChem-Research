import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base45_0 : Nat := baseWord 45 0
theorem init45_0 : initialOK (boxAt 45 0) (cachedGrid 45 0) base45_0 = true ∧
    basicTree 45 0 base45_0 = true := by
  have h : (initialOK (boxAt 45 0) (cachedGrid 45 0) base45_0 &&
      basicTree 45 0 base45_0) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_0 : Prepared 45 0 := Or.inr ⟨base45_0,init45_0⟩
def base45_1 : Nat := baseWord 45 1
theorem init45_1 : initialOK (boxAt 45 1) (cachedGrid 45 1) base45_1 = true ∧
    basicTree 45 1 base45_1 = true := by
  have h : (initialOK (boxAt 45 1) (cachedGrid 45 1) base45_1 &&
      basicTree 45 1 base45_1) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_1 : Prepared 45 1 := Or.inr ⟨base45_1,init45_1⟩
def base45_2 : Nat := baseWord 45 2
theorem init45_2 : initialOK (boxAt 45 2) (cachedGrid 45 2) base45_2 = true ∧
    basicTree 45 2 base45_2 = true := by
  have h : (initialOK (boxAt 45 2) (cachedGrid 45 2) base45_2 &&
      basicTree 45 2 base45_2) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_2 : Prepared 45 2 := Or.inr ⟨base45_2,init45_2⟩
def base45_3 : Nat := baseWord 45 3
theorem init45_3 : initialOK (boxAt 45 3) (cachedGrid 45 3) base45_3 = true ∧
    basicTree 45 3 base45_3 = true := by
  have h : (initialOK (boxAt 45 3) (cachedGrid 45 3) base45_3 &&
      basicTree 45 3 base45_3) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_3 : Prepared 45 3 := Or.inr ⟨base45_3,init45_3⟩
def base45_4 : Nat := baseWord 45 4
theorem init45_4 : initialOK (boxAt 45 4) (cachedGrid 45 4) base45_4 = true ∧
    basicTree 45 4 base45_4 = true := by
  have h : (initialOK (boxAt 45 4) (cachedGrid 45 4) base45_4 &&
      basicTree 45 4 base45_4) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_4 : Prepared 45 4 := Or.inr ⟨base45_4,init45_4⟩
def base45_5 : Nat := baseWord 45 5
theorem init45_5 : initialOK (boxAt 45 5) (cachedGrid 45 5) base45_5 = true ∧
    basicTree 45 5 base45_5 = true := by
  have h : (initialOK (boxAt 45 5) (cachedGrid 45 5) base45_5 &&
      basicTree 45 5 base45_5) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_5 : Prepared 45 5 := Or.inr ⟨base45_5,init45_5⟩
def base45_6 : Nat := baseWord 45 6
theorem init45_6 : initialOK (boxAt 45 6) (cachedGrid 45 6) base45_6 = true ∧
    basicTree 45 6 base45_6 = true := by
  have h : (initialOK (boxAt 45 6) (cachedGrid 45 6) base45_6 &&
      basicTree 45 6 base45_6) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_6 : Prepared 45 6 := Or.inr ⟨base45_6,init45_6⟩
def base45_7 : Nat := baseWord 45 7
theorem init45_7 : initialOK (boxAt 45 7) (cachedGrid 45 7) base45_7 = true ∧
    basicTree 45 7 base45_7 = true := by
  have h : (initialOK (boxAt 45 7) (cachedGrid 45 7) base45_7 &&
      basicTree 45 7 base45_7) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_7 : Prepared 45 7 := Or.inr ⟨base45_7,init45_7⟩
def base45_8 : Nat := baseWord 45 8
theorem init45_8 : initialOK (boxAt 45 8) (cachedGrid 45 8) base45_8 = true ∧
    basicTree 45 8 base45_8 = true := by
  have h : (initialOK (boxAt 45 8) (cachedGrid 45 8) base45_8 &&
      basicTree 45 8 base45_8) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_8 : Prepared 45 8 := Or.inr ⟨base45_8,init45_8⟩
def base45_9 : Nat := baseWord 45 9
theorem init45_9 : initialOK (boxAt 45 9) (cachedGrid 45 9) base45_9 = true ∧
    basicTree 45 9 base45_9 = true := by
  have h : (initialOK (boxAt 45 9) (cachedGrid 45 9) base45_9 &&
      basicTree 45 9 base45_9) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_9 : Prepared 45 9 := Or.inr ⟨base45_9,init45_9⟩
def base45_10 : Nat := baseWord 45 10
theorem init45_10 : initialOK (boxAt 45 10) (cachedGrid 45 10) base45_10 = true ∧
    basicTree 45 10 base45_10 = true := by
  have h : (initialOK (boxAt 45 10) (cachedGrid 45 10) base45_10 &&
      basicTree 45 10 base45_10) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_10 : Prepared 45 10 := Or.inr ⟨base45_10,init45_10⟩
def base45_11 : Nat := baseWord 45 11
theorem init45_11 : initialOK (boxAt 45 11) (cachedGrid 45 11) base45_11 = true ∧
    basicTree 45 11 base45_11 = true := by
  have h : (initialOK (boxAt 45 11) (cachedGrid 45 11) base45_11 &&
      basicTree 45 11 base45_11) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_11 : Prepared 45 11 := Or.inr ⟨base45_11,init45_11⟩
def base45_12 : Nat := baseWord 45 12
theorem init45_12 : initialOK (boxAt 45 12) (cachedGrid 45 12) base45_12 = true ∧
    basicTree 45 12 base45_12 = true := by
  have h : (initialOK (boxAt 45 12) (cachedGrid 45 12) base45_12 &&
      basicTree 45 12 base45_12) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_12 : Prepared 45 12 := Or.inr ⟨base45_12,init45_12⟩
def base45_13 : Nat := baseWord 45 13
theorem init45_13 : initialOK (boxAt 45 13) (cachedGrid 45 13) base45_13 = true ∧
    basicTree 45 13 base45_13 = true := by
  have h : (initialOK (boxAt 45 13) (cachedGrid 45 13) base45_13 &&
      basicTree 45 13 base45_13) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_13 : Prepared 45 13 := Or.inr ⟨base45_13,init45_13⟩
def base45_14 : Nat := baseWord 45 14
theorem init45_14 : initialOK (boxAt 45 14) (cachedGrid 45 14) base45_14 = true ∧
    basicTree 45 14 base45_14 = true := by
  have h : (initialOK (boxAt 45 14) (cachedGrid 45 14) base45_14 &&
      basicTree 45 14 base45_14) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_14 : Prepared 45 14 := Or.inr ⟨base45_14,init45_14⟩
def base45_15 : Nat := baseWord 45 15
theorem init45_15 : initialOK (boxAt 45 15) (cachedGrid 45 15) base45_15 = true ∧
    basicTree 45 15 base45_15 = true := by
  have h : (initialOK (boxAt 45 15) (cachedGrid 45 15) base45_15 &&
      basicTree 45 15 base45_15) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_15 : Prepared 45 15 := Or.inr ⟨base45_15,init45_15⟩

end Stage8Universal.D512
