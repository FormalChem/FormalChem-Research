import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base52_0 : Nat := baseWord 52 0
theorem init52_0 : initialOK (boxAt 52 0) (cachedGrid 52 0) base52_0 = true ∧
    basicTree 52 0 base52_0 = true := by
  have h : (initialOK (boxAt 52 0) (cachedGrid 52 0) base52_0 &&
      basicTree 52 0 base52_0) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_0 : Prepared 52 0 := Or.inr ⟨base52_0,init52_0⟩
def base52_1 : Nat := baseWord 52 1
theorem init52_1 : initialOK (boxAt 52 1) (cachedGrid 52 1) base52_1 = true ∧
    basicTree 52 1 base52_1 = true := by
  have h : (initialOK (boxAt 52 1) (cachedGrid 52 1) base52_1 &&
      basicTree 52 1 base52_1) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_1 : Prepared 52 1 := Or.inr ⟨base52_1,init52_1⟩
def base52_2 : Nat := baseWord 52 2
theorem init52_2 : initialOK (boxAt 52 2) (cachedGrid 52 2) base52_2 = true ∧
    basicTree 52 2 base52_2 = true := by
  have h : (initialOK (boxAt 52 2) (cachedGrid 52 2) base52_2 &&
      basicTree 52 2 base52_2) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_2 : Prepared 52 2 := Or.inr ⟨base52_2,init52_2⟩
def base52_3 : Nat := baseWord 52 3
theorem init52_3 : initialOK (boxAt 52 3) (cachedGrid 52 3) base52_3 = true ∧
    basicTree 52 3 base52_3 = true := by
  have h : (initialOK (boxAt 52 3) (cachedGrid 52 3) base52_3 &&
      basicTree 52 3 base52_3) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_3 : Prepared 52 3 := Or.inr ⟨base52_3,init52_3⟩
def base52_4 : Nat := baseWord 52 4
theorem init52_4 : initialOK (boxAt 52 4) (cachedGrid 52 4) base52_4 = true ∧
    basicTree 52 4 base52_4 = true := by
  have h : (initialOK (boxAt 52 4) (cachedGrid 52 4) base52_4 &&
      basicTree 52 4 base52_4) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_4 : Prepared 52 4 := Or.inr ⟨base52_4,init52_4⟩
def base52_5 : Nat := baseWord 52 5
theorem init52_5 : initialOK (boxAt 52 5) (cachedGrid 52 5) base52_5 = true ∧
    basicTree 52 5 base52_5 = true := by
  have h : (initialOK (boxAt 52 5) (cachedGrid 52 5) base52_5 &&
      basicTree 52 5 base52_5) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_5 : Prepared 52 5 := Or.inr ⟨base52_5,init52_5⟩
def base52_6 : Nat := baseWord 52 6
theorem init52_6 : initialOK (boxAt 52 6) (cachedGrid 52 6) base52_6 = true ∧
    basicTree 52 6 base52_6 = true := by
  have h : (initialOK (boxAt 52 6) (cachedGrid 52 6) base52_6 &&
      basicTree 52 6 base52_6) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_6 : Prepared 52 6 := Or.inr ⟨base52_6,init52_6⟩
def base52_7 : Nat := baseWord 52 7
theorem init52_7 : initialOK (boxAt 52 7) (cachedGrid 52 7) base52_7 = true ∧
    basicTree 52 7 base52_7 = true := by
  have h : (initialOK (boxAt 52 7) (cachedGrid 52 7) base52_7 &&
      basicTree 52 7 base52_7) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_7 : Prepared 52 7 := Or.inr ⟨base52_7,init52_7⟩
def base52_8 : Nat := baseWord 52 8
theorem init52_8 : initialOK (boxAt 52 8) (cachedGrid 52 8) base52_8 = true ∧
    basicTree 52 8 base52_8 = true := by
  have h : (initialOK (boxAt 52 8) (cachedGrid 52 8) base52_8 &&
      basicTree 52 8 base52_8) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_8 : Prepared 52 8 := Or.inr ⟨base52_8,init52_8⟩
def base52_9 : Nat := baseWord 52 9
theorem init52_9 : initialOK (boxAt 52 9) (cachedGrid 52 9) base52_9 = true ∧
    basicTree 52 9 base52_9 = true := by
  have h : (initialOK (boxAt 52 9) (cachedGrid 52 9) base52_9 &&
      basicTree 52 9 base52_9) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_9 : Prepared 52 9 := Or.inr ⟨base52_9,init52_9⟩
def base52_10 : Nat := baseWord 52 10
theorem init52_10 : initialOK (boxAt 52 10) (cachedGrid 52 10) base52_10 = true ∧
    basicTree 52 10 base52_10 = true := by
  have h : (initialOK (boxAt 52 10) (cachedGrid 52 10) base52_10 &&
      basicTree 52 10 base52_10) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_10 : Prepared 52 10 := Or.inr ⟨base52_10,init52_10⟩
def base52_11 : Nat := baseWord 52 11
theorem init52_11 : initialOK (boxAt 52 11) (cachedGrid 52 11) base52_11 = true ∧
    basicTree 52 11 base52_11 = true := by
  have h : (initialOK (boxAt 52 11) (cachedGrid 52 11) base52_11 &&
      basicTree 52 11 base52_11) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_11 : Prepared 52 11 := Or.inr ⟨base52_11,init52_11⟩
def base52_12 : Nat := baseWord 52 12
theorem init52_12 : initialOK (boxAt 52 12) (cachedGrid 52 12) base52_12 = true ∧
    basicTree 52 12 base52_12 = true := by
  have h : (initialOK (boxAt 52 12) (cachedGrid 52 12) base52_12 &&
      basicTree 52 12 base52_12) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_12 : Prepared 52 12 := Or.inr ⟨base52_12,init52_12⟩
def base52_13 : Nat := baseWord 52 13
theorem init52_13 : initialOK (boxAt 52 13) (cachedGrid 52 13) base52_13 = true ∧
    basicTree 52 13 base52_13 = true := by
  have h : (initialOK (boxAt 52 13) (cachedGrid 52 13) base52_13 &&
      basicTree 52 13 base52_13) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_13 : Prepared 52 13 := Or.inr ⟨base52_13,init52_13⟩
def base52_14 : Nat := baseWord 52 14
theorem init52_14 : initialOK (boxAt 52 14) (cachedGrid 52 14) base52_14 = true ∧
    basicTree 52 14 base52_14 = true := by
  have h : (initialOK (boxAt 52 14) (cachedGrid 52 14) base52_14 &&
      basicTree 52 14 base52_14) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_14 : Prepared 52 14 := Or.inr ⟨base52_14,init52_14⟩
def base52_15 : Nat := baseWord 52 15
theorem init52_15 : initialOK (boxAt 52 15) (cachedGrid 52 15) base52_15 = true ∧
    basicTree 52 15 base52_15 = true := by
  have h : (initialOK (boxAt 52 15) (cachedGrid 52 15) base52_15 &&
      basicTree 52 15 base52_15) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_15 : Prepared 52 15 := Or.inr ⟨base52_15,init52_15⟩

end Stage8Universal.D512
