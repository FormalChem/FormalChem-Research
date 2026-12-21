import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base51_0 : Nat := baseWord 51 0
theorem init51_0 : initialOK (boxAt 51 0) (cachedGrid 51 0) base51_0 = true ∧
    basicTree 51 0 base51_0 = true := by
  have h : (initialOK (boxAt 51 0) (cachedGrid 51 0) base51_0 &&
      basicTree 51 0 base51_0) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_0 : Prepared 51 0 := Or.inr ⟨base51_0,init51_0⟩
def base51_1 : Nat := baseWord 51 1
theorem init51_1 : initialOK (boxAt 51 1) (cachedGrid 51 1) base51_1 = true ∧
    basicTree 51 1 base51_1 = true := by
  have h : (initialOK (boxAt 51 1) (cachedGrid 51 1) base51_1 &&
      basicTree 51 1 base51_1) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_1 : Prepared 51 1 := Or.inr ⟨base51_1,init51_1⟩
def base51_2 : Nat := baseWord 51 2
theorem init51_2 : initialOK (boxAt 51 2) (cachedGrid 51 2) base51_2 = true ∧
    basicTree 51 2 base51_2 = true := by
  have h : (initialOK (boxAt 51 2) (cachedGrid 51 2) base51_2 &&
      basicTree 51 2 base51_2) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_2 : Prepared 51 2 := Or.inr ⟨base51_2,init51_2⟩
def base51_3 : Nat := baseWord 51 3
theorem init51_3 : initialOK (boxAt 51 3) (cachedGrid 51 3) base51_3 = true ∧
    basicTree 51 3 base51_3 = true := by
  have h : (initialOK (boxAt 51 3) (cachedGrid 51 3) base51_3 &&
      basicTree 51 3 base51_3) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_3 : Prepared 51 3 := Or.inr ⟨base51_3,init51_3⟩
def base51_4 : Nat := baseWord 51 4
theorem init51_4 : initialOK (boxAt 51 4) (cachedGrid 51 4) base51_4 = true ∧
    basicTree 51 4 base51_4 = true := by
  have h : (initialOK (boxAt 51 4) (cachedGrid 51 4) base51_4 &&
      basicTree 51 4 base51_4) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_4 : Prepared 51 4 := Or.inr ⟨base51_4,init51_4⟩
def base51_5 : Nat := baseWord 51 5
theorem init51_5 : initialOK (boxAt 51 5) (cachedGrid 51 5) base51_5 = true ∧
    basicTree 51 5 base51_5 = true := by
  have h : (initialOK (boxAt 51 5) (cachedGrid 51 5) base51_5 &&
      basicTree 51 5 base51_5) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_5 : Prepared 51 5 := Or.inr ⟨base51_5,init51_5⟩
def base51_6 : Nat := baseWord 51 6
theorem init51_6 : initialOK (boxAt 51 6) (cachedGrid 51 6) base51_6 = true ∧
    basicTree 51 6 base51_6 = true := by
  have h : (initialOK (boxAt 51 6) (cachedGrid 51 6) base51_6 &&
      basicTree 51 6 base51_6) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_6 : Prepared 51 6 := Or.inr ⟨base51_6,init51_6⟩
def base51_7 : Nat := baseWord 51 7
theorem init51_7 : initialOK (boxAt 51 7) (cachedGrid 51 7) base51_7 = true ∧
    basicTree 51 7 base51_7 = true := by
  have h : (initialOK (boxAt 51 7) (cachedGrid 51 7) base51_7 &&
      basicTree 51 7 base51_7) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_7 : Prepared 51 7 := Or.inr ⟨base51_7,init51_7⟩
def base51_8 : Nat := baseWord 51 8
theorem init51_8 : initialOK (boxAt 51 8) (cachedGrid 51 8) base51_8 = true ∧
    basicTree 51 8 base51_8 = true := by
  have h : (initialOK (boxAt 51 8) (cachedGrid 51 8) base51_8 &&
      basicTree 51 8 base51_8) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_8 : Prepared 51 8 := Or.inr ⟨base51_8,init51_8⟩
def base51_9 : Nat := baseWord 51 9
theorem init51_9 : initialOK (boxAt 51 9) (cachedGrid 51 9) base51_9 = true ∧
    basicTree 51 9 base51_9 = true := by
  have h : (initialOK (boxAt 51 9) (cachedGrid 51 9) base51_9 &&
      basicTree 51 9 base51_9) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_9 : Prepared 51 9 := Or.inr ⟨base51_9,init51_9⟩
def base51_10 : Nat := baseWord 51 10
theorem init51_10 : initialOK (boxAt 51 10) (cachedGrid 51 10) base51_10 = true ∧
    basicTree 51 10 base51_10 = true := by
  have h : (initialOK (boxAt 51 10) (cachedGrid 51 10) base51_10 &&
      basicTree 51 10 base51_10) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_10 : Prepared 51 10 := Or.inr ⟨base51_10,init51_10⟩
def base51_11 : Nat := baseWord 51 11
theorem init51_11 : initialOK (boxAt 51 11) (cachedGrid 51 11) base51_11 = true ∧
    basicTree 51 11 base51_11 = true := by
  have h : (initialOK (boxAt 51 11) (cachedGrid 51 11) base51_11 &&
      basicTree 51 11 base51_11) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_11 : Prepared 51 11 := Or.inr ⟨base51_11,init51_11⟩
def base51_12 : Nat := baseWord 51 12
theorem init51_12 : initialOK (boxAt 51 12) (cachedGrid 51 12) base51_12 = true ∧
    basicTree 51 12 base51_12 = true := by
  have h : (initialOK (boxAt 51 12) (cachedGrid 51 12) base51_12 &&
      basicTree 51 12 base51_12) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_12 : Prepared 51 12 := Or.inr ⟨base51_12,init51_12⟩
def base51_13 : Nat := baseWord 51 13
theorem init51_13 : initialOK (boxAt 51 13) (cachedGrid 51 13) base51_13 = true ∧
    basicTree 51 13 base51_13 = true := by
  have h : (initialOK (boxAt 51 13) (cachedGrid 51 13) base51_13 &&
      basicTree 51 13 base51_13) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_13 : Prepared 51 13 := Or.inr ⟨base51_13,init51_13⟩
def base51_14 : Nat := baseWord 51 14
theorem init51_14 : initialOK (boxAt 51 14) (cachedGrid 51 14) base51_14 = true ∧
    basicTree 51 14 base51_14 = true := by
  have h : (initialOK (boxAt 51 14) (cachedGrid 51 14) base51_14 &&
      basicTree 51 14 base51_14) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_14 : Prepared 51 14 := Or.inr ⟨base51_14,init51_14⟩
def base51_15 : Nat := baseWord 51 15
theorem init51_15 : initialOK (boxAt 51 15) (cachedGrid 51 15) base51_15 = true ∧
    basicTree 51 15 base51_15 = true := by
  have h : (initialOK (boxAt 51 15) (cachedGrid 51 15) base51_15 &&
      basicTree 51 15 base51_15) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_15 : Prepared 51 15 := Or.inr ⟨base51_15,init51_15⟩

end Stage8Universal.D512
