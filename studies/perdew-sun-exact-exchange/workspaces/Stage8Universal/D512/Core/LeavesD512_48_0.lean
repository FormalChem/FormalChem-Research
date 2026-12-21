import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base48_0 : Nat := baseWord 48 0
theorem init48_0 : initialOK (boxAt 48 0) (cachedGrid 48 0) base48_0 = true ∧
    basicTree 48 0 base48_0 = true := by
  have h : (initialOK (boxAt 48 0) (cachedGrid 48 0) base48_0 &&
      basicTree 48 0 base48_0) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_0 : Prepared 48 0 := Or.inr ⟨base48_0,init48_0⟩
def base48_1 : Nat := baseWord 48 1
theorem init48_1 : initialOK (boxAt 48 1) (cachedGrid 48 1) base48_1 = true ∧
    basicTree 48 1 base48_1 = true := by
  have h : (initialOK (boxAt 48 1) (cachedGrid 48 1) base48_1 &&
      basicTree 48 1 base48_1) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_1 : Prepared 48 1 := Or.inr ⟨base48_1,init48_1⟩
def base48_2 : Nat := baseWord 48 2
theorem init48_2 : initialOK (boxAt 48 2) (cachedGrid 48 2) base48_2 = true ∧
    basicTree 48 2 base48_2 = true := by
  have h : (initialOK (boxAt 48 2) (cachedGrid 48 2) base48_2 &&
      basicTree 48 2 base48_2) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_2 : Prepared 48 2 := Or.inr ⟨base48_2,init48_2⟩
def base48_3 : Nat := baseWord 48 3
theorem init48_3 : initialOK (boxAt 48 3) (cachedGrid 48 3) base48_3 = true ∧
    basicTree 48 3 base48_3 = true := by
  have h : (initialOK (boxAt 48 3) (cachedGrid 48 3) base48_3 &&
      basicTree 48 3 base48_3) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_3 : Prepared 48 3 := Or.inr ⟨base48_3,init48_3⟩
def base48_4 : Nat := baseWord 48 4
theorem init48_4 : initialOK (boxAt 48 4) (cachedGrid 48 4) base48_4 = true ∧
    basicTree 48 4 base48_4 = true := by
  have h : (initialOK (boxAt 48 4) (cachedGrid 48 4) base48_4 &&
      basicTree 48 4 base48_4) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_4 : Prepared 48 4 := Or.inr ⟨base48_4,init48_4⟩
def base48_5 : Nat := baseWord 48 5
theorem init48_5 : initialOK (boxAt 48 5) (cachedGrid 48 5) base48_5 = true ∧
    basicTree 48 5 base48_5 = true := by
  have h : (initialOK (boxAt 48 5) (cachedGrid 48 5) base48_5 &&
      basicTree 48 5 base48_5) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_5 : Prepared 48 5 := Or.inr ⟨base48_5,init48_5⟩
def base48_6 : Nat := baseWord 48 6
theorem init48_6 : initialOK (boxAt 48 6) (cachedGrid 48 6) base48_6 = true ∧
    basicTree 48 6 base48_6 = true := by
  have h : (initialOK (boxAt 48 6) (cachedGrid 48 6) base48_6 &&
      basicTree 48 6 base48_6) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_6 : Prepared 48 6 := Or.inr ⟨base48_6,init48_6⟩
def base48_7 : Nat := baseWord 48 7
theorem init48_7 : initialOK (boxAt 48 7) (cachedGrid 48 7) base48_7 = true ∧
    basicTree 48 7 base48_7 = true := by
  have h : (initialOK (boxAt 48 7) (cachedGrid 48 7) base48_7 &&
      basicTree 48 7 base48_7) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_7 : Prepared 48 7 := Or.inr ⟨base48_7,init48_7⟩
def base48_8 : Nat := baseWord 48 8
theorem init48_8 : initialOK (boxAt 48 8) (cachedGrid 48 8) base48_8 = true ∧
    basicTree 48 8 base48_8 = true := by
  have h : (initialOK (boxAt 48 8) (cachedGrid 48 8) base48_8 &&
      basicTree 48 8 base48_8) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_8 : Prepared 48 8 := Or.inr ⟨base48_8,init48_8⟩
def base48_9 : Nat := baseWord 48 9
theorem init48_9 : initialOK (boxAt 48 9) (cachedGrid 48 9) base48_9 = true ∧
    basicTree 48 9 base48_9 = true := by
  have h : (initialOK (boxAt 48 9) (cachedGrid 48 9) base48_9 &&
      basicTree 48 9 base48_9) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_9 : Prepared 48 9 := Or.inr ⟨base48_9,init48_9⟩
def base48_10 : Nat := baseWord 48 10
theorem init48_10 : initialOK (boxAt 48 10) (cachedGrid 48 10) base48_10 = true ∧
    basicTree 48 10 base48_10 = true := by
  have h : (initialOK (boxAt 48 10) (cachedGrid 48 10) base48_10 &&
      basicTree 48 10 base48_10) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_10 : Prepared 48 10 := Or.inr ⟨base48_10,init48_10⟩
def base48_11 : Nat := baseWord 48 11
theorem init48_11 : initialOK (boxAt 48 11) (cachedGrid 48 11) base48_11 = true ∧
    basicTree 48 11 base48_11 = true := by
  have h : (initialOK (boxAt 48 11) (cachedGrid 48 11) base48_11 &&
      basicTree 48 11 base48_11) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_11 : Prepared 48 11 := Or.inr ⟨base48_11,init48_11⟩
def base48_12 : Nat := baseWord 48 12
theorem init48_12 : initialOK (boxAt 48 12) (cachedGrid 48 12) base48_12 = true ∧
    basicTree 48 12 base48_12 = true := by
  have h : (initialOK (boxAt 48 12) (cachedGrid 48 12) base48_12 &&
      basicTree 48 12 base48_12) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_12 : Prepared 48 12 := Or.inr ⟨base48_12,init48_12⟩
def base48_13 : Nat := baseWord 48 13
theorem init48_13 : initialOK (boxAt 48 13) (cachedGrid 48 13) base48_13 = true ∧
    basicTree 48 13 base48_13 = true := by
  have h : (initialOK (boxAt 48 13) (cachedGrid 48 13) base48_13 &&
      basicTree 48 13 base48_13) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_13 : Prepared 48 13 := Or.inr ⟨base48_13,init48_13⟩
def base48_14 : Nat := baseWord 48 14
theorem init48_14 : initialOK (boxAt 48 14) (cachedGrid 48 14) base48_14 = true ∧
    basicTree 48 14 base48_14 = true := by
  have h : (initialOK (boxAt 48 14) (cachedGrid 48 14) base48_14 &&
      basicTree 48 14 base48_14) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_14 : Prepared 48 14 := Or.inr ⟨base48_14,init48_14⟩
def base48_15 : Nat := baseWord 48 15
theorem init48_15 : initialOK (boxAt 48 15) (cachedGrid 48 15) base48_15 = true ∧
    basicTree 48 15 base48_15 = true := by
  have h : (initialOK (boxAt 48 15) (cachedGrid 48 15) base48_15 &&
      basicTree 48 15 base48_15) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_15 : Prepared 48 15 := Or.inr ⟨base48_15,init48_15⟩

end Stage8Universal.D512
