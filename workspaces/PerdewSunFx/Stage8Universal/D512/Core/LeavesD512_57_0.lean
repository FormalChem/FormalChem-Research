import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base57_0 : Nat := baseWord 57 0
theorem init57_0 : initialOK (boxAt 57 0) (cachedGrid 57 0) base57_0 = true ∧
    basicTree 57 0 base57_0 = true := by
  have h : (initialOK (boxAt 57 0) (cachedGrid 57 0) base57_0 &&
      basicTree 57 0 base57_0) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_0 : Prepared 57 0 := Or.inr ⟨base57_0,init57_0⟩
def base57_1 : Nat := baseWord 57 1
theorem init57_1 : initialOK (boxAt 57 1) (cachedGrid 57 1) base57_1 = true ∧
    basicTree 57 1 base57_1 = true := by
  have h : (initialOK (boxAt 57 1) (cachedGrid 57 1) base57_1 &&
      basicTree 57 1 base57_1) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_1 : Prepared 57 1 := Or.inr ⟨base57_1,init57_1⟩
def base57_2 : Nat := baseWord 57 2
theorem init57_2 : initialOK (boxAt 57 2) (cachedGrid 57 2) base57_2 = true ∧
    basicTree 57 2 base57_2 = true := by
  have h : (initialOK (boxAt 57 2) (cachedGrid 57 2) base57_2 &&
      basicTree 57 2 base57_2) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_2 : Prepared 57 2 := Or.inr ⟨base57_2,init57_2⟩
def base57_3 : Nat := baseWord 57 3
theorem init57_3 : initialOK (boxAt 57 3) (cachedGrid 57 3) base57_3 = true ∧
    basicTree 57 3 base57_3 = true := by
  have h : (initialOK (boxAt 57 3) (cachedGrid 57 3) base57_3 &&
      basicTree 57 3 base57_3) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_3 : Prepared 57 3 := Or.inr ⟨base57_3,init57_3⟩
def base57_4 : Nat := baseWord 57 4
theorem init57_4 : initialOK (boxAt 57 4) (cachedGrid 57 4) base57_4 = true ∧
    basicTree 57 4 base57_4 = true := by
  have h : (initialOK (boxAt 57 4) (cachedGrid 57 4) base57_4 &&
      basicTree 57 4 base57_4) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_4 : Prepared 57 4 := Or.inr ⟨base57_4,init57_4⟩
def base57_5 : Nat := baseWord 57 5
theorem init57_5 : initialOK (boxAt 57 5) (cachedGrid 57 5) base57_5 = true ∧
    basicTree 57 5 base57_5 = true := by
  have h : (initialOK (boxAt 57 5) (cachedGrid 57 5) base57_5 &&
      basicTree 57 5 base57_5) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_5 : Prepared 57 5 := Or.inr ⟨base57_5,init57_5⟩
def base57_6 : Nat := baseWord 57 6
theorem init57_6 : initialOK (boxAt 57 6) (cachedGrid 57 6) base57_6 = true ∧
    basicTree 57 6 base57_6 = true := by
  have h : (initialOK (boxAt 57 6) (cachedGrid 57 6) base57_6 &&
      basicTree 57 6 base57_6) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_6 : Prepared 57 6 := Or.inr ⟨base57_6,init57_6⟩
def base57_7 : Nat := baseWord 57 7
theorem init57_7 : initialOK (boxAt 57 7) (cachedGrid 57 7) base57_7 = true ∧
    basicTree 57 7 base57_7 = true := by
  have h : (initialOK (boxAt 57 7) (cachedGrid 57 7) base57_7 &&
      basicTree 57 7 base57_7) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_7 : Prepared 57 7 := Or.inr ⟨base57_7,init57_7⟩
def base57_8 : Nat := baseWord 57 8
theorem init57_8 : initialOK (boxAt 57 8) (cachedGrid 57 8) base57_8 = true ∧
    basicTree 57 8 base57_8 = true := by
  have h : (initialOK (boxAt 57 8) (cachedGrid 57 8) base57_8 &&
      basicTree 57 8 base57_8) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_8 : Prepared 57 8 := Or.inr ⟨base57_8,init57_8⟩
def base57_9 : Nat := baseWord 57 9
theorem init57_9 : initialOK (boxAt 57 9) (cachedGrid 57 9) base57_9 = true ∧
    basicTree 57 9 base57_9 = true := by
  have h : (initialOK (boxAt 57 9) (cachedGrid 57 9) base57_9 &&
      basicTree 57 9 base57_9) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_9 : Prepared 57 9 := Or.inr ⟨base57_9,init57_9⟩
def base57_10 : Nat := baseWord 57 10
theorem init57_10 : initialOK (boxAt 57 10) (cachedGrid 57 10) base57_10 = true ∧
    basicTree 57 10 base57_10 = true := by
  have h : (initialOK (boxAt 57 10) (cachedGrid 57 10) base57_10 &&
      basicTree 57 10 base57_10) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_10 : Prepared 57 10 := Or.inr ⟨base57_10,init57_10⟩
def base57_11 : Nat := baseWord 57 11
theorem init57_11 : initialOK (boxAt 57 11) (cachedGrid 57 11) base57_11 = true ∧
    basicTree 57 11 base57_11 = true := by
  have h : (initialOK (boxAt 57 11) (cachedGrid 57 11) base57_11 &&
      basicTree 57 11 base57_11) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_11 : Prepared 57 11 := Or.inr ⟨base57_11,init57_11⟩
def base57_12 : Nat := baseWord 57 12
theorem init57_12 : initialOK (boxAt 57 12) (cachedGrid 57 12) base57_12 = true ∧
    basicTree 57 12 base57_12 = true := by
  have h : (initialOK (boxAt 57 12) (cachedGrid 57 12) base57_12 &&
      basicTree 57 12 base57_12) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_12 : Prepared 57 12 := Or.inr ⟨base57_12,init57_12⟩
def base57_13 : Nat := baseWord 57 13
theorem init57_13 : initialOK (boxAt 57 13) (cachedGrid 57 13) base57_13 = true ∧
    basicTree 57 13 base57_13 = true := by
  have h : (initialOK (boxAt 57 13) (cachedGrid 57 13) base57_13 &&
      basicTree 57 13 base57_13) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_13 : Prepared 57 13 := Or.inr ⟨base57_13,init57_13⟩
def base57_14 : Nat := baseWord 57 14
theorem init57_14 : initialOK (boxAt 57 14) (cachedGrid 57 14) base57_14 = true ∧
    basicTree 57 14 base57_14 = true := by
  have h : (initialOK (boxAt 57 14) (cachedGrid 57 14) base57_14 &&
      basicTree 57 14 base57_14) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_14 : Prepared 57 14 := Or.inr ⟨base57_14,init57_14⟩
def base57_15 : Nat := baseWord 57 15
theorem init57_15 : initialOK (boxAt 57 15) (cachedGrid 57 15) base57_15 = true ∧
    basicTree 57 15 base57_15 = true := by
  have h : (initialOK (boxAt 57 15) (cachedGrid 57 15) base57_15 &&
      basicTree 57 15 base57_15) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_15 : Prepared 57 15 := Or.inr ⟨base57_15,init57_15⟩

end Stage8Universal.D512
