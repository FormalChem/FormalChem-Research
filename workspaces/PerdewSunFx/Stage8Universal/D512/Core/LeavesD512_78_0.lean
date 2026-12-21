import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base78_0 : Nat := baseWord 78 0
theorem init78_0 : initialOK (boxAt 78 0) (cachedGrid 78 0) base78_0 = true ∧
    basicTree 78 0 base78_0 = true := by
  have h : (initialOK (boxAt 78 0) (cachedGrid 78 0) base78_0 &&
      basicTree 78 0 base78_0) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_0 : Prepared 78 0 := Or.inr ⟨base78_0,init78_0⟩
def base78_1 : Nat := baseWord 78 1
theorem init78_1 : initialOK (boxAt 78 1) (cachedGrid 78 1) base78_1 = true ∧
    basicTree 78 1 base78_1 = true := by
  have h : (initialOK (boxAt 78 1) (cachedGrid 78 1) base78_1 &&
      basicTree 78 1 base78_1) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_1 : Prepared 78 1 := Or.inr ⟨base78_1,init78_1⟩
def base78_2 : Nat := baseWord 78 2
theorem init78_2 : initialOK (boxAt 78 2) (cachedGrid 78 2) base78_2 = true ∧
    basicTree 78 2 base78_2 = true := by
  have h : (initialOK (boxAt 78 2) (cachedGrid 78 2) base78_2 &&
      basicTree 78 2 base78_2) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_2 : Prepared 78 2 := Or.inr ⟨base78_2,init78_2⟩
def base78_3 : Nat := baseWord 78 3
theorem init78_3 : initialOK (boxAt 78 3) (cachedGrid 78 3) base78_3 = true ∧
    basicTree 78 3 base78_3 = true := by
  have h : (initialOK (boxAt 78 3) (cachedGrid 78 3) base78_3 &&
      basicTree 78 3 base78_3) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_3 : Prepared 78 3 := Or.inr ⟨base78_3,init78_3⟩
def base78_4 : Nat := baseWord 78 4
theorem init78_4 : initialOK (boxAt 78 4) (cachedGrid 78 4) base78_4 = true ∧
    basicTree 78 4 base78_4 = true := by
  have h : (initialOK (boxAt 78 4) (cachedGrid 78 4) base78_4 &&
      basicTree 78 4 base78_4) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_4 : Prepared 78 4 := Or.inr ⟨base78_4,init78_4⟩
def base78_5 : Nat := baseWord 78 5
theorem init78_5 : initialOK (boxAt 78 5) (cachedGrid 78 5) base78_5 = true ∧
    basicTree 78 5 base78_5 = true := by
  have h : (initialOK (boxAt 78 5) (cachedGrid 78 5) base78_5 &&
      basicTree 78 5 base78_5) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_5 : Prepared 78 5 := Or.inr ⟨base78_5,init78_5⟩
def base78_6 : Nat := baseWord 78 6
theorem init78_6 : initialOK (boxAt 78 6) (cachedGrid 78 6) base78_6 = true ∧
    basicTree 78 6 base78_6 = true := by
  have h : (initialOK (boxAt 78 6) (cachedGrid 78 6) base78_6 &&
      basicTree 78 6 base78_6) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_6 : Prepared 78 6 := Or.inr ⟨base78_6,init78_6⟩
def base78_7 : Nat := baseWord 78 7
theorem init78_7 : initialOK (boxAt 78 7) (cachedGrid 78 7) base78_7 = true ∧
    basicTree 78 7 base78_7 = true := by
  have h : (initialOK (boxAt 78 7) (cachedGrid 78 7) base78_7 &&
      basicTree 78 7 base78_7) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_7 : Prepared 78 7 := Or.inr ⟨base78_7,init78_7⟩
def base78_8 : Nat := baseWord 78 8
theorem init78_8 : initialOK (boxAt 78 8) (cachedGrid 78 8) base78_8 = true ∧
    basicTree 78 8 base78_8 = true := by
  have h : (initialOK (boxAt 78 8) (cachedGrid 78 8) base78_8 &&
      basicTree 78 8 base78_8) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_8 : Prepared 78 8 := Or.inr ⟨base78_8,init78_8⟩
def base78_9 : Nat := baseWord 78 9
theorem init78_9 : initialOK (boxAt 78 9) (cachedGrid 78 9) base78_9 = true ∧
    basicTree 78 9 base78_9 = true := by
  have h : (initialOK (boxAt 78 9) (cachedGrid 78 9) base78_9 &&
      basicTree 78 9 base78_9) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_9 : Prepared 78 9 := Or.inr ⟨base78_9,init78_9⟩
def base78_10 : Nat := baseWord 78 10
theorem init78_10 : initialOK (boxAt 78 10) (cachedGrid 78 10) base78_10 = true ∧
    basicTree 78 10 base78_10 = true := by
  have h : (initialOK (boxAt 78 10) (cachedGrid 78 10) base78_10 &&
      basicTree 78 10 base78_10) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_10 : Prepared 78 10 := Or.inr ⟨base78_10,init78_10⟩
def base78_11 : Nat := baseWord 78 11
theorem init78_11 : initialOK (boxAt 78 11) (cachedGrid 78 11) base78_11 = true ∧
    basicTree 78 11 base78_11 = true := by
  have h : (initialOK (boxAt 78 11) (cachedGrid 78 11) base78_11 &&
      basicTree 78 11 base78_11) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_11 : Prepared 78 11 := Or.inr ⟨base78_11,init78_11⟩
def base78_12 : Nat := baseWord 78 12
theorem init78_12 : initialOK (boxAt 78 12) (cachedGrid 78 12) base78_12 = true ∧
    basicTree 78 12 base78_12 = true := by
  have h : (initialOK (boxAt 78 12) (cachedGrid 78 12) base78_12 &&
      basicTree 78 12 base78_12) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_12 : Prepared 78 12 := Or.inr ⟨base78_12,init78_12⟩
def base78_13 : Nat := baseWord 78 13
theorem init78_13 : initialOK (boxAt 78 13) (cachedGrid 78 13) base78_13 = true ∧
    basicTree 78 13 base78_13 = true := by
  have h : (initialOK (boxAt 78 13) (cachedGrid 78 13) base78_13 &&
      basicTree 78 13 base78_13) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_13 : Prepared 78 13 := Or.inr ⟨base78_13,init78_13⟩
def base78_14 : Nat := baseWord 78 14
theorem init78_14 : initialOK (boxAt 78 14) (cachedGrid 78 14) base78_14 = true ∧
    basicTree 78 14 base78_14 = true := by
  have h : (initialOK (boxAt 78 14) (cachedGrid 78 14) base78_14 &&
      basicTree 78 14 base78_14) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_14 : Prepared 78 14 := Or.inr ⟨base78_14,init78_14⟩
def base78_15 : Nat := baseWord 78 15
theorem init78_15 : initialOK (boxAt 78 15) (cachedGrid 78 15) base78_15 = true ∧
    basicTree 78 15 base78_15 = true := by
  have h : (initialOK (boxAt 78 15) (cachedGrid 78 15) base78_15 &&
      basicTree 78 15 base78_15) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_15 : Prepared 78 15 := Or.inr ⟨base78_15,init78_15⟩

end Stage8Universal.D512
