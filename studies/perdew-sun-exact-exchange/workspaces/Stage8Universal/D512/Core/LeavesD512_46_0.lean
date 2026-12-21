import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base46_0 : Nat := baseWord 46 0
theorem init46_0 : initialOK (boxAt 46 0) (cachedGrid 46 0) base46_0 = true ∧
    basicTree 46 0 base46_0 = true := by
  have h : (initialOK (boxAt 46 0) (cachedGrid 46 0) base46_0 &&
      basicTree 46 0 base46_0) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_0 : Prepared 46 0 := Or.inr ⟨base46_0,init46_0⟩
def base46_1 : Nat := baseWord 46 1
theorem init46_1 : initialOK (boxAt 46 1) (cachedGrid 46 1) base46_1 = true ∧
    basicTree 46 1 base46_1 = true := by
  have h : (initialOK (boxAt 46 1) (cachedGrid 46 1) base46_1 &&
      basicTree 46 1 base46_1) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_1 : Prepared 46 1 := Or.inr ⟨base46_1,init46_1⟩
def base46_2 : Nat := baseWord 46 2
theorem init46_2 : initialOK (boxAt 46 2) (cachedGrid 46 2) base46_2 = true ∧
    basicTree 46 2 base46_2 = true := by
  have h : (initialOK (boxAt 46 2) (cachedGrid 46 2) base46_2 &&
      basicTree 46 2 base46_2) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_2 : Prepared 46 2 := Or.inr ⟨base46_2,init46_2⟩
def base46_3 : Nat := baseWord 46 3
theorem init46_3 : initialOK (boxAt 46 3) (cachedGrid 46 3) base46_3 = true ∧
    basicTree 46 3 base46_3 = true := by
  have h : (initialOK (boxAt 46 3) (cachedGrid 46 3) base46_3 &&
      basicTree 46 3 base46_3) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_3 : Prepared 46 3 := Or.inr ⟨base46_3,init46_3⟩
def base46_4 : Nat := baseWord 46 4
theorem init46_4 : initialOK (boxAt 46 4) (cachedGrid 46 4) base46_4 = true ∧
    basicTree 46 4 base46_4 = true := by
  have h : (initialOK (boxAt 46 4) (cachedGrid 46 4) base46_4 &&
      basicTree 46 4 base46_4) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_4 : Prepared 46 4 := Or.inr ⟨base46_4,init46_4⟩
def base46_5 : Nat := baseWord 46 5
theorem init46_5 : initialOK (boxAt 46 5) (cachedGrid 46 5) base46_5 = true ∧
    basicTree 46 5 base46_5 = true := by
  have h : (initialOK (boxAt 46 5) (cachedGrid 46 5) base46_5 &&
      basicTree 46 5 base46_5) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_5 : Prepared 46 5 := Or.inr ⟨base46_5,init46_5⟩
def base46_6 : Nat := baseWord 46 6
theorem init46_6 : initialOK (boxAt 46 6) (cachedGrid 46 6) base46_6 = true ∧
    basicTree 46 6 base46_6 = true := by
  have h : (initialOK (boxAt 46 6) (cachedGrid 46 6) base46_6 &&
      basicTree 46 6 base46_6) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_6 : Prepared 46 6 := Or.inr ⟨base46_6,init46_6⟩
def base46_7 : Nat := baseWord 46 7
theorem init46_7 : initialOK (boxAt 46 7) (cachedGrid 46 7) base46_7 = true ∧
    basicTree 46 7 base46_7 = true := by
  have h : (initialOK (boxAt 46 7) (cachedGrid 46 7) base46_7 &&
      basicTree 46 7 base46_7) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_7 : Prepared 46 7 := Or.inr ⟨base46_7,init46_7⟩
def base46_8 : Nat := baseWord 46 8
theorem init46_8 : initialOK (boxAt 46 8) (cachedGrid 46 8) base46_8 = true ∧
    basicTree 46 8 base46_8 = true := by
  have h : (initialOK (boxAt 46 8) (cachedGrid 46 8) base46_8 &&
      basicTree 46 8 base46_8) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_8 : Prepared 46 8 := Or.inr ⟨base46_8,init46_8⟩
def base46_9 : Nat := baseWord 46 9
theorem init46_9 : initialOK (boxAt 46 9) (cachedGrid 46 9) base46_9 = true ∧
    basicTree 46 9 base46_9 = true := by
  have h : (initialOK (boxAt 46 9) (cachedGrid 46 9) base46_9 &&
      basicTree 46 9 base46_9) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_9 : Prepared 46 9 := Or.inr ⟨base46_9,init46_9⟩
def base46_10 : Nat := baseWord 46 10
theorem init46_10 : initialOK (boxAt 46 10) (cachedGrid 46 10) base46_10 = true ∧
    basicTree 46 10 base46_10 = true := by
  have h : (initialOK (boxAt 46 10) (cachedGrid 46 10) base46_10 &&
      basicTree 46 10 base46_10) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_10 : Prepared 46 10 := Or.inr ⟨base46_10,init46_10⟩
def base46_11 : Nat := baseWord 46 11
theorem init46_11 : initialOK (boxAt 46 11) (cachedGrid 46 11) base46_11 = true ∧
    basicTree 46 11 base46_11 = true := by
  have h : (initialOK (boxAt 46 11) (cachedGrid 46 11) base46_11 &&
      basicTree 46 11 base46_11) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_11 : Prepared 46 11 := Or.inr ⟨base46_11,init46_11⟩
def base46_12 : Nat := baseWord 46 12
theorem init46_12 : initialOK (boxAt 46 12) (cachedGrid 46 12) base46_12 = true ∧
    basicTree 46 12 base46_12 = true := by
  have h : (initialOK (boxAt 46 12) (cachedGrid 46 12) base46_12 &&
      basicTree 46 12 base46_12) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_12 : Prepared 46 12 := Or.inr ⟨base46_12,init46_12⟩
def base46_13 : Nat := baseWord 46 13
theorem init46_13 : initialOK (boxAt 46 13) (cachedGrid 46 13) base46_13 = true ∧
    basicTree 46 13 base46_13 = true := by
  have h : (initialOK (boxAt 46 13) (cachedGrid 46 13) base46_13 &&
      basicTree 46 13 base46_13) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_13 : Prepared 46 13 := Or.inr ⟨base46_13,init46_13⟩
def base46_14 : Nat := baseWord 46 14
theorem init46_14 : initialOK (boxAt 46 14) (cachedGrid 46 14) base46_14 = true ∧
    basicTree 46 14 base46_14 = true := by
  have h : (initialOK (boxAt 46 14) (cachedGrid 46 14) base46_14 &&
      basicTree 46 14 base46_14) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_14 : Prepared 46 14 := Or.inr ⟨base46_14,init46_14⟩
def base46_15 : Nat := baseWord 46 15
theorem init46_15 : initialOK (boxAt 46 15) (cachedGrid 46 15) base46_15 = true ∧
    basicTree 46 15 base46_15 = true := by
  have h : (initialOK (boxAt 46 15) (cachedGrid 46 15) base46_15 &&
      basicTree 46 15 base46_15) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_15 : Prepared 46 15 := Or.inr ⟨base46_15,init46_15⟩

end Stage8Universal.D512
