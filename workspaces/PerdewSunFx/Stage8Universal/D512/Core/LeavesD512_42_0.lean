import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base42_0 : Nat := baseWord 42 0
theorem init42_0 : initialOK (boxAt 42 0) (cachedGrid 42 0) base42_0 = true ∧
    basicTree 42 0 base42_0 = true := by
  have h : (initialOK (boxAt 42 0) (cachedGrid 42 0) base42_0 &&
      basicTree 42 0 base42_0) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_0 : Prepared 42 0 := Or.inr ⟨base42_0,init42_0⟩
def base42_1 : Nat := baseWord 42 1
theorem init42_1 : initialOK (boxAt 42 1) (cachedGrid 42 1) base42_1 = true ∧
    basicTree 42 1 base42_1 = true := by
  have h : (initialOK (boxAt 42 1) (cachedGrid 42 1) base42_1 &&
      basicTree 42 1 base42_1) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_1 : Prepared 42 1 := Or.inr ⟨base42_1,init42_1⟩
def base42_2 : Nat := baseWord 42 2
theorem init42_2 : initialOK (boxAt 42 2) (cachedGrid 42 2) base42_2 = true ∧
    basicTree 42 2 base42_2 = true := by
  have h : (initialOK (boxAt 42 2) (cachedGrid 42 2) base42_2 &&
      basicTree 42 2 base42_2) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_2 : Prepared 42 2 := Or.inr ⟨base42_2,init42_2⟩
def base42_3 : Nat := baseWord 42 3
theorem init42_3 : initialOK (boxAt 42 3) (cachedGrid 42 3) base42_3 = true ∧
    basicTree 42 3 base42_3 = true := by
  have h : (initialOK (boxAt 42 3) (cachedGrid 42 3) base42_3 &&
      basicTree 42 3 base42_3) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_3 : Prepared 42 3 := Or.inr ⟨base42_3,init42_3⟩
def base42_4 : Nat := baseWord 42 4
theorem init42_4 : initialOK (boxAt 42 4) (cachedGrid 42 4) base42_4 = true ∧
    basicTree 42 4 base42_4 = true := by
  have h : (initialOK (boxAt 42 4) (cachedGrid 42 4) base42_4 &&
      basicTree 42 4 base42_4) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_4 : Prepared 42 4 := Or.inr ⟨base42_4,init42_4⟩
def base42_5 : Nat := baseWord 42 5
theorem init42_5 : initialOK (boxAt 42 5) (cachedGrid 42 5) base42_5 = true ∧
    basicTree 42 5 base42_5 = true := by
  have h : (initialOK (boxAt 42 5) (cachedGrid 42 5) base42_5 &&
      basicTree 42 5 base42_5) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_5 : Prepared 42 5 := Or.inr ⟨base42_5,init42_5⟩
def base42_6 : Nat := baseWord 42 6
theorem init42_6 : initialOK (boxAt 42 6) (cachedGrid 42 6) base42_6 = true ∧
    basicTree 42 6 base42_6 = true := by
  have h : (initialOK (boxAt 42 6) (cachedGrid 42 6) base42_6 &&
      basicTree 42 6 base42_6) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_6 : Prepared 42 6 := Or.inr ⟨base42_6,init42_6⟩
def base42_7 : Nat := baseWord 42 7
theorem init42_7 : initialOK (boxAt 42 7) (cachedGrid 42 7) base42_7 = true ∧
    basicTree 42 7 base42_7 = true := by
  have h : (initialOK (boxAt 42 7) (cachedGrid 42 7) base42_7 &&
      basicTree 42 7 base42_7) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_7 : Prepared 42 7 := Or.inr ⟨base42_7,init42_7⟩
def base42_8 : Nat := baseWord 42 8
theorem init42_8 : initialOK (boxAt 42 8) (cachedGrid 42 8) base42_8 = true ∧
    basicTree 42 8 base42_8 = true := by
  have h : (initialOK (boxAt 42 8) (cachedGrid 42 8) base42_8 &&
      basicTree 42 8 base42_8) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_8 : Prepared 42 8 := Or.inr ⟨base42_8,init42_8⟩
def base42_9 : Nat := baseWord 42 9
theorem init42_9 : initialOK (boxAt 42 9) (cachedGrid 42 9) base42_9 = true ∧
    basicTree 42 9 base42_9 = true := by
  have h : (initialOK (boxAt 42 9) (cachedGrid 42 9) base42_9 &&
      basicTree 42 9 base42_9) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_9 : Prepared 42 9 := Or.inr ⟨base42_9,init42_9⟩
def base42_10 : Nat := baseWord 42 10
theorem init42_10 : initialOK (boxAt 42 10) (cachedGrid 42 10) base42_10 = true ∧
    basicTree 42 10 base42_10 = true := by
  have h : (initialOK (boxAt 42 10) (cachedGrid 42 10) base42_10 &&
      basicTree 42 10 base42_10) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_10 : Prepared 42 10 := Or.inr ⟨base42_10,init42_10⟩
def base42_11 : Nat := baseWord 42 11
theorem init42_11 : initialOK (boxAt 42 11) (cachedGrid 42 11) base42_11 = true ∧
    basicTree 42 11 base42_11 = true := by
  have h : (initialOK (boxAt 42 11) (cachedGrid 42 11) base42_11 &&
      basicTree 42 11 base42_11) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_11 : Prepared 42 11 := Or.inr ⟨base42_11,init42_11⟩
def base42_12 : Nat := baseWord 42 12
theorem init42_12 : initialOK (boxAt 42 12) (cachedGrid 42 12) base42_12 = true ∧
    basicTree 42 12 base42_12 = true := by
  have h : (initialOK (boxAt 42 12) (cachedGrid 42 12) base42_12 &&
      basicTree 42 12 base42_12) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_12 : Prepared 42 12 := Or.inr ⟨base42_12,init42_12⟩
def base42_13 : Nat := baseWord 42 13
theorem init42_13 : initialOK (boxAt 42 13) (cachedGrid 42 13) base42_13 = true ∧
    basicTree 42 13 base42_13 = true := by
  have h : (initialOK (boxAt 42 13) (cachedGrid 42 13) base42_13 &&
      basicTree 42 13 base42_13) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_13 : Prepared 42 13 := Or.inr ⟨base42_13,init42_13⟩
def base42_14 : Nat := baseWord 42 14
theorem init42_14 : initialOK (boxAt 42 14) (cachedGrid 42 14) base42_14 = true ∧
    basicTree 42 14 base42_14 = true := by
  have h : (initialOK (boxAt 42 14) (cachedGrid 42 14) base42_14 &&
      basicTree 42 14 base42_14) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_14 : Prepared 42 14 := Or.inr ⟨base42_14,init42_14⟩
def base42_15 : Nat := baseWord 42 15
theorem init42_15 : initialOK (boxAt 42 15) (cachedGrid 42 15) base42_15 = true ∧
    basicTree 42 15 base42_15 = true := by
  have h : (initialOK (boxAt 42 15) (cachedGrid 42 15) base42_15 &&
      basicTree 42 15 base42_15) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_15 : Prepared 42 15 := Or.inr ⟨base42_15,init42_15⟩

end Stage8Universal.D512
