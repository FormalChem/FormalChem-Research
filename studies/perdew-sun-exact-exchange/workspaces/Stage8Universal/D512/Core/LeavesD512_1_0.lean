import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_0 : Nat := baseWord 1 0
theorem init1_0 : initialOK (boxAt 1 0) (cachedGrid 1 0) base1_0 = true ∧
    basicTree 1 0 base1_0 = true := by
  have h : (initialOK (boxAt 1 0) (cachedGrid 1 0) base1_0 &&
      basicTree 1 0 base1_0) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_0 : Prepared 1 0 := Or.inr ⟨base1_0,init1_0⟩
def base1_1 : Nat := baseWord 1 1
theorem init1_1 : initialOK (boxAt 1 1) (cachedGrid 1 1) base1_1 = true ∧
    basicTree 1 1 base1_1 = true := by
  have h : (initialOK (boxAt 1 1) (cachedGrid 1 1) base1_1 &&
      basicTree 1 1 base1_1) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_1 : Prepared 1 1 := Or.inr ⟨base1_1,init1_1⟩
def base1_2 : Nat := baseWord 1 2
theorem init1_2 : initialOK (boxAt 1 2) (cachedGrid 1 2) base1_2 = true ∧
    basicTree 1 2 base1_2 = true := by
  have h : (initialOK (boxAt 1 2) (cachedGrid 1 2) base1_2 &&
      basicTree 1 2 base1_2) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_2 : Prepared 1 2 := Or.inr ⟨base1_2,init1_2⟩
def base1_3 : Nat := baseWord 1 3
theorem init1_3 : initialOK (boxAt 1 3) (cachedGrid 1 3) base1_3 = true ∧
    basicTree 1 3 base1_3 = true := by
  have h : (initialOK (boxAt 1 3) (cachedGrid 1 3) base1_3 &&
      basicTree 1 3 base1_3) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_3 : Prepared 1 3 := Or.inr ⟨base1_3,init1_3⟩
def base1_4 : Nat := baseWord 1 4
theorem init1_4 : initialOK (boxAt 1 4) (cachedGrid 1 4) base1_4 = true ∧
    basicTree 1 4 base1_4 = true := by
  have h : (initialOK (boxAt 1 4) (cachedGrid 1 4) base1_4 &&
      basicTree 1 4 base1_4) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_4 : Prepared 1 4 := Or.inr ⟨base1_4,init1_4⟩
def base1_5 : Nat := baseWord 1 5
theorem init1_5 : initialOK (boxAt 1 5) (cachedGrid 1 5) base1_5 = true ∧
    basicTree 1 5 base1_5 = true := by
  have h : (initialOK (boxAt 1 5) (cachedGrid 1 5) base1_5 &&
      basicTree 1 5 base1_5) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_5 : Prepared 1 5 := Or.inr ⟨base1_5,init1_5⟩
def base1_6 : Nat := baseWord 1 6
theorem init1_6 : initialOK (boxAt 1 6) (cachedGrid 1 6) base1_6 = true ∧
    basicTree 1 6 base1_6 = true := by
  have h : (initialOK (boxAt 1 6) (cachedGrid 1 6) base1_6 &&
      basicTree 1 6 base1_6) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_6 : Prepared 1 6 := Or.inr ⟨base1_6,init1_6⟩
def base1_7 : Nat := baseWord 1 7
theorem init1_7 : initialOK (boxAt 1 7) (cachedGrid 1 7) base1_7 = true ∧
    basicTree 1 7 base1_7 = true := by
  have h : (initialOK (boxAt 1 7) (cachedGrid 1 7) base1_7 &&
      basicTree 1 7 base1_7) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_7 : Prepared 1 7 := Or.inr ⟨base1_7,init1_7⟩
def base1_8 : Nat := baseWord 1 8
theorem init1_8 : initialOK (boxAt 1 8) (cachedGrid 1 8) base1_8 = true ∧
    basicTree 1 8 base1_8 = true := by
  have h : (initialOK (boxAt 1 8) (cachedGrid 1 8) base1_8 &&
      basicTree 1 8 base1_8) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_8 : Prepared 1 8 := Or.inr ⟨base1_8,init1_8⟩
def base1_9 : Nat := baseWord 1 9
theorem init1_9 : initialOK (boxAt 1 9) (cachedGrid 1 9) base1_9 = true ∧
    basicTree 1 9 base1_9 = true := by
  have h : (initialOK (boxAt 1 9) (cachedGrid 1 9) base1_9 &&
      basicTree 1 9 base1_9) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_9 : Prepared 1 9 := Or.inr ⟨base1_9,init1_9⟩
def base1_10 : Nat := baseWord 1 10
theorem init1_10 : initialOK (boxAt 1 10) (cachedGrid 1 10) base1_10 = true ∧
    basicTree 1 10 base1_10 = true := by
  have h : (initialOK (boxAt 1 10) (cachedGrid 1 10) base1_10 &&
      basicTree 1 10 base1_10) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_10 : Prepared 1 10 := Or.inr ⟨base1_10,init1_10⟩
def base1_11 : Nat := baseWord 1 11
theorem init1_11 : initialOK (boxAt 1 11) (cachedGrid 1 11) base1_11 = true ∧
    basicTree 1 11 base1_11 = true := by
  have h : (initialOK (boxAt 1 11) (cachedGrid 1 11) base1_11 &&
      basicTree 1 11 base1_11) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_11 : Prepared 1 11 := Or.inr ⟨base1_11,init1_11⟩
def base1_12 : Nat := baseWord 1 12
theorem init1_12 : initialOK (boxAt 1 12) (cachedGrid 1 12) base1_12 = true ∧
    basicTree 1 12 base1_12 = true := by
  have h : (initialOK (boxAt 1 12) (cachedGrid 1 12) base1_12 &&
      basicTree 1 12 base1_12) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_12 : Prepared 1 12 := Or.inr ⟨base1_12,init1_12⟩
def base1_13 : Nat := baseWord 1 13
theorem init1_13 : initialOK (boxAt 1 13) (cachedGrid 1 13) base1_13 = true ∧
    basicTree 1 13 base1_13 = true := by
  have h : (initialOK (boxAt 1 13) (cachedGrid 1 13) base1_13 &&
      basicTree 1 13 base1_13) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_13 : Prepared 1 13 := Or.inr ⟨base1_13,init1_13⟩
def base1_14 : Nat := baseWord 1 14
theorem init1_14 : initialOK (boxAt 1 14) (cachedGrid 1 14) base1_14 = true ∧
    basicTree 1 14 base1_14 = true := by
  have h : (initialOK (boxAt 1 14) (cachedGrid 1 14) base1_14 &&
      basicTree 1 14 base1_14) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_14 : Prepared 1 14 := Or.inr ⟨base1_14,init1_14⟩
def base1_15 : Nat := baseWord 1 15
theorem init1_15 : initialOK (boxAt 1 15) (cachedGrid 1 15) base1_15 = true ∧
    basicTree 1 15 base1_15 = true := by
  have h : (initialOK (boxAt 1 15) (cachedGrid 1 15) base1_15 &&
      basicTree 1 15 base1_15) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_15 : Prepared 1 15 := Or.inr ⟨base1_15,init1_15⟩

end Stage8Universal.D512
