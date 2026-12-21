import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base28_0 : Nat := baseWord 28 0
theorem init28_0 : initialOK (boxAt 28 0) (cachedGrid 28 0) base28_0 = true ∧
    basicTree 28 0 base28_0 = true := by
  have h : (initialOK (boxAt 28 0) (cachedGrid 28 0) base28_0 &&
      basicTree 28 0 base28_0) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_0 : Prepared 28 0 := Or.inr ⟨base28_0,init28_0⟩
def base28_1 : Nat := baseWord 28 1
theorem init28_1 : initialOK (boxAt 28 1) (cachedGrid 28 1) base28_1 = true ∧
    basicTree 28 1 base28_1 = true := by
  have h : (initialOK (boxAt 28 1) (cachedGrid 28 1) base28_1 &&
      basicTree 28 1 base28_1) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_1 : Prepared 28 1 := Or.inr ⟨base28_1,init28_1⟩
def base28_2 : Nat := baseWord 28 2
theorem init28_2 : initialOK (boxAt 28 2) (cachedGrid 28 2) base28_2 = true ∧
    basicTree 28 2 base28_2 = true := by
  have h : (initialOK (boxAt 28 2) (cachedGrid 28 2) base28_2 &&
      basicTree 28 2 base28_2) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_2 : Prepared 28 2 := Or.inr ⟨base28_2,init28_2⟩
def base28_3 : Nat := baseWord 28 3
theorem init28_3 : initialOK (boxAt 28 3) (cachedGrid 28 3) base28_3 = true ∧
    basicTree 28 3 base28_3 = true := by
  have h : (initialOK (boxAt 28 3) (cachedGrid 28 3) base28_3 &&
      basicTree 28 3 base28_3) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_3 : Prepared 28 3 := Or.inr ⟨base28_3,init28_3⟩
def base28_4 : Nat := baseWord 28 4
theorem init28_4 : initialOK (boxAt 28 4) (cachedGrid 28 4) base28_4 = true ∧
    basicTree 28 4 base28_4 = true := by
  have h : (initialOK (boxAt 28 4) (cachedGrid 28 4) base28_4 &&
      basicTree 28 4 base28_4) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_4 : Prepared 28 4 := Or.inr ⟨base28_4,init28_4⟩
def base28_5 : Nat := baseWord 28 5
theorem init28_5 : initialOK (boxAt 28 5) (cachedGrid 28 5) base28_5 = true ∧
    basicTree 28 5 base28_5 = true := by
  have h : (initialOK (boxAt 28 5) (cachedGrid 28 5) base28_5 &&
      basicTree 28 5 base28_5) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_5 : Prepared 28 5 := Or.inr ⟨base28_5,init28_5⟩
def base28_6 : Nat := baseWord 28 6
theorem init28_6 : initialOK (boxAt 28 6) (cachedGrid 28 6) base28_6 = true ∧
    basicTree 28 6 base28_6 = true := by
  have h : (initialOK (boxAt 28 6) (cachedGrid 28 6) base28_6 &&
      basicTree 28 6 base28_6) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_6 : Prepared 28 6 := Or.inr ⟨base28_6,init28_6⟩
def base28_7 : Nat := baseWord 28 7
theorem init28_7 : initialOK (boxAt 28 7) (cachedGrid 28 7) base28_7 = true ∧
    basicTree 28 7 base28_7 = true := by
  have h : (initialOK (boxAt 28 7) (cachedGrid 28 7) base28_7 &&
      basicTree 28 7 base28_7) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_7 : Prepared 28 7 := Or.inr ⟨base28_7,init28_7⟩
def base28_8 : Nat := baseWord 28 8
theorem init28_8 : initialOK (boxAt 28 8) (cachedGrid 28 8) base28_8 = true ∧
    basicTree 28 8 base28_8 = true := by
  have h : (initialOK (boxAt 28 8) (cachedGrid 28 8) base28_8 &&
      basicTree 28 8 base28_8) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_8 : Prepared 28 8 := Or.inr ⟨base28_8,init28_8⟩
def base28_9 : Nat := baseWord 28 9
theorem init28_9 : initialOK (boxAt 28 9) (cachedGrid 28 9) base28_9 = true ∧
    basicTree 28 9 base28_9 = true := by
  have h : (initialOK (boxAt 28 9) (cachedGrid 28 9) base28_9 &&
      basicTree 28 9 base28_9) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_9 : Prepared 28 9 := Or.inr ⟨base28_9,init28_9⟩
def base28_10 : Nat := baseWord 28 10
theorem init28_10 : initialOK (boxAt 28 10) (cachedGrid 28 10) base28_10 = true ∧
    basicTree 28 10 base28_10 = true := by
  have h : (initialOK (boxAt 28 10) (cachedGrid 28 10) base28_10 &&
      basicTree 28 10 base28_10) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_10 : Prepared 28 10 := Or.inr ⟨base28_10,init28_10⟩
def base28_11 : Nat := baseWord 28 11
theorem init28_11 : initialOK (boxAt 28 11) (cachedGrid 28 11) base28_11 = true ∧
    basicTree 28 11 base28_11 = true := by
  have h : (initialOK (boxAt 28 11) (cachedGrid 28 11) base28_11 &&
      basicTree 28 11 base28_11) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_11 : Prepared 28 11 := Or.inr ⟨base28_11,init28_11⟩
def base28_12 : Nat := baseWord 28 12
theorem init28_12 : initialOK (boxAt 28 12) (cachedGrid 28 12) base28_12 = true ∧
    basicTree 28 12 base28_12 = true := by
  have h : (initialOK (boxAt 28 12) (cachedGrid 28 12) base28_12 &&
      basicTree 28 12 base28_12) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_12 : Prepared 28 12 := Or.inr ⟨base28_12,init28_12⟩
def base28_13 : Nat := baseWord 28 13
theorem init28_13 : initialOK (boxAt 28 13) (cachedGrid 28 13) base28_13 = true ∧
    basicTree 28 13 base28_13 = true := by
  have h : (initialOK (boxAt 28 13) (cachedGrid 28 13) base28_13 &&
      basicTree 28 13 base28_13) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_13 : Prepared 28 13 := Or.inr ⟨base28_13,init28_13⟩
def base28_14 : Nat := baseWord 28 14
theorem init28_14 : initialOK (boxAt 28 14) (cachedGrid 28 14) base28_14 = true ∧
    basicTree 28 14 base28_14 = true := by
  have h : (initialOK (boxAt 28 14) (cachedGrid 28 14) base28_14 &&
      basicTree 28 14 base28_14) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_14 : Prepared 28 14 := Or.inr ⟨base28_14,init28_14⟩
def base28_15 : Nat := baseWord 28 15
theorem init28_15 : initialOK (boxAt 28 15) (cachedGrid 28 15) base28_15 = true ∧
    basicTree 28 15 base28_15 = true := by
  have h : (initialOK (boxAt 28 15) (cachedGrid 28 15) base28_15 &&
      basicTree 28 15 base28_15) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_15 : Prepared 28 15 := Or.inr ⟨base28_15,init28_15⟩

end Stage8Universal.D512
