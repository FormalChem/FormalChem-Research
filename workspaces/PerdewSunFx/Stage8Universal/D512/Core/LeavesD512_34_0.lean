import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base34_0 : Nat := baseWord 34 0
theorem init34_0 : initialOK (boxAt 34 0) (cachedGrid 34 0) base34_0 = true ∧
    basicTree 34 0 base34_0 = true := by
  have h : (initialOK (boxAt 34 0) (cachedGrid 34 0) base34_0 &&
      basicTree 34 0 base34_0) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_0 : Prepared 34 0 := Or.inr ⟨base34_0,init34_0⟩
def base34_1 : Nat := baseWord 34 1
theorem init34_1 : initialOK (boxAt 34 1) (cachedGrid 34 1) base34_1 = true ∧
    basicTree 34 1 base34_1 = true := by
  have h : (initialOK (boxAt 34 1) (cachedGrid 34 1) base34_1 &&
      basicTree 34 1 base34_1) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_1 : Prepared 34 1 := Or.inr ⟨base34_1,init34_1⟩
def base34_2 : Nat := baseWord 34 2
theorem init34_2 : initialOK (boxAt 34 2) (cachedGrid 34 2) base34_2 = true ∧
    basicTree 34 2 base34_2 = true := by
  have h : (initialOK (boxAt 34 2) (cachedGrid 34 2) base34_2 &&
      basicTree 34 2 base34_2) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_2 : Prepared 34 2 := Or.inr ⟨base34_2,init34_2⟩
def base34_3 : Nat := baseWord 34 3
theorem init34_3 : initialOK (boxAt 34 3) (cachedGrid 34 3) base34_3 = true ∧
    basicTree 34 3 base34_3 = true := by
  have h : (initialOK (boxAt 34 3) (cachedGrid 34 3) base34_3 &&
      basicTree 34 3 base34_3) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_3 : Prepared 34 3 := Or.inr ⟨base34_3,init34_3⟩
def base34_4 : Nat := baseWord 34 4
theorem init34_4 : initialOK (boxAt 34 4) (cachedGrid 34 4) base34_4 = true ∧
    basicTree 34 4 base34_4 = true := by
  have h : (initialOK (boxAt 34 4) (cachedGrid 34 4) base34_4 &&
      basicTree 34 4 base34_4) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_4 : Prepared 34 4 := Or.inr ⟨base34_4,init34_4⟩
def base34_5 : Nat := baseWord 34 5
theorem init34_5 : initialOK (boxAt 34 5) (cachedGrid 34 5) base34_5 = true ∧
    basicTree 34 5 base34_5 = true := by
  have h : (initialOK (boxAt 34 5) (cachedGrid 34 5) base34_5 &&
      basicTree 34 5 base34_5) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_5 : Prepared 34 5 := Or.inr ⟨base34_5,init34_5⟩
def base34_6 : Nat := baseWord 34 6
theorem init34_6 : initialOK (boxAt 34 6) (cachedGrid 34 6) base34_6 = true ∧
    basicTree 34 6 base34_6 = true := by
  have h : (initialOK (boxAt 34 6) (cachedGrid 34 6) base34_6 &&
      basicTree 34 6 base34_6) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_6 : Prepared 34 6 := Or.inr ⟨base34_6,init34_6⟩
def base34_7 : Nat := baseWord 34 7
theorem init34_7 : initialOK (boxAt 34 7) (cachedGrid 34 7) base34_7 = true ∧
    basicTree 34 7 base34_7 = true := by
  have h : (initialOK (boxAt 34 7) (cachedGrid 34 7) base34_7 &&
      basicTree 34 7 base34_7) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_7 : Prepared 34 7 := Or.inr ⟨base34_7,init34_7⟩
def base34_8 : Nat := baseWord 34 8
theorem init34_8 : initialOK (boxAt 34 8) (cachedGrid 34 8) base34_8 = true ∧
    basicTree 34 8 base34_8 = true := by
  have h : (initialOK (boxAt 34 8) (cachedGrid 34 8) base34_8 &&
      basicTree 34 8 base34_8) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_8 : Prepared 34 8 := Or.inr ⟨base34_8,init34_8⟩
def base34_9 : Nat := baseWord 34 9
theorem init34_9 : initialOK (boxAt 34 9) (cachedGrid 34 9) base34_9 = true ∧
    basicTree 34 9 base34_9 = true := by
  have h : (initialOK (boxAt 34 9) (cachedGrid 34 9) base34_9 &&
      basicTree 34 9 base34_9) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_9 : Prepared 34 9 := Or.inr ⟨base34_9,init34_9⟩
def base34_10 : Nat := baseWord 34 10
theorem init34_10 : initialOK (boxAt 34 10) (cachedGrid 34 10) base34_10 = true ∧
    basicTree 34 10 base34_10 = true := by
  have h : (initialOK (boxAt 34 10) (cachedGrid 34 10) base34_10 &&
      basicTree 34 10 base34_10) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_10 : Prepared 34 10 := Or.inr ⟨base34_10,init34_10⟩
def base34_11 : Nat := baseWord 34 11
theorem init34_11 : initialOK (boxAt 34 11) (cachedGrid 34 11) base34_11 = true ∧
    basicTree 34 11 base34_11 = true := by
  have h : (initialOK (boxAt 34 11) (cachedGrid 34 11) base34_11 &&
      basicTree 34 11 base34_11) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_11 : Prepared 34 11 := Or.inr ⟨base34_11,init34_11⟩
def base34_12 : Nat := baseWord 34 12
theorem init34_12 : initialOK (boxAt 34 12) (cachedGrid 34 12) base34_12 = true ∧
    basicTree 34 12 base34_12 = true := by
  have h : (initialOK (boxAt 34 12) (cachedGrid 34 12) base34_12 &&
      basicTree 34 12 base34_12) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_12 : Prepared 34 12 := Or.inr ⟨base34_12,init34_12⟩
def base34_13 : Nat := baseWord 34 13
theorem init34_13 : initialOK (boxAt 34 13) (cachedGrid 34 13) base34_13 = true ∧
    basicTree 34 13 base34_13 = true := by
  have h : (initialOK (boxAt 34 13) (cachedGrid 34 13) base34_13 &&
      basicTree 34 13 base34_13) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_13 : Prepared 34 13 := Or.inr ⟨base34_13,init34_13⟩
def base34_14 : Nat := baseWord 34 14
theorem init34_14 : initialOK (boxAt 34 14) (cachedGrid 34 14) base34_14 = true ∧
    basicTree 34 14 base34_14 = true := by
  have h : (initialOK (boxAt 34 14) (cachedGrid 34 14) base34_14 &&
      basicTree 34 14 base34_14) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_14 : Prepared 34 14 := Or.inr ⟨base34_14,init34_14⟩
def base34_15 : Nat := baseWord 34 15
theorem init34_15 : initialOK (boxAt 34 15) (cachedGrid 34 15) base34_15 = true ∧
    basicTree 34 15 base34_15 = true := by
  have h : (initialOK (boxAt 34 15) (cachedGrid 34 15) base34_15 &&
      basicTree 34 15 base34_15) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_15 : Prepared 34 15 := Or.inr ⟨base34_15,init34_15⟩

end Stage8Universal.D512
