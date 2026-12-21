import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base27_0 : Nat := baseWord 27 0
theorem init27_0 : initialOK (boxAt 27 0) (cachedGrid 27 0) base27_0 = true ∧
    basicTree 27 0 base27_0 = true := by
  have h : (initialOK (boxAt 27 0) (cachedGrid 27 0) base27_0 &&
      basicTree 27 0 base27_0) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_0 : Prepared 27 0 := Or.inr ⟨base27_0,init27_0⟩
def base27_1 : Nat := baseWord 27 1
theorem init27_1 : initialOK (boxAt 27 1) (cachedGrid 27 1) base27_1 = true ∧
    basicTree 27 1 base27_1 = true := by
  have h : (initialOK (boxAt 27 1) (cachedGrid 27 1) base27_1 &&
      basicTree 27 1 base27_1) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_1 : Prepared 27 1 := Or.inr ⟨base27_1,init27_1⟩
def base27_2 : Nat := baseWord 27 2
theorem init27_2 : initialOK (boxAt 27 2) (cachedGrid 27 2) base27_2 = true ∧
    basicTree 27 2 base27_2 = true := by
  have h : (initialOK (boxAt 27 2) (cachedGrid 27 2) base27_2 &&
      basicTree 27 2 base27_2) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_2 : Prepared 27 2 := Or.inr ⟨base27_2,init27_2⟩
def base27_3 : Nat := baseWord 27 3
theorem init27_3 : initialOK (boxAt 27 3) (cachedGrid 27 3) base27_3 = true ∧
    basicTree 27 3 base27_3 = true := by
  have h : (initialOK (boxAt 27 3) (cachedGrid 27 3) base27_3 &&
      basicTree 27 3 base27_3) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_3 : Prepared 27 3 := Or.inr ⟨base27_3,init27_3⟩
def base27_4 : Nat := baseWord 27 4
theorem init27_4 : initialOK (boxAt 27 4) (cachedGrid 27 4) base27_4 = true ∧
    basicTree 27 4 base27_4 = true := by
  have h : (initialOK (boxAt 27 4) (cachedGrid 27 4) base27_4 &&
      basicTree 27 4 base27_4) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_4 : Prepared 27 4 := Or.inr ⟨base27_4,init27_4⟩
def base27_5 : Nat := baseWord 27 5
theorem init27_5 : initialOK (boxAt 27 5) (cachedGrid 27 5) base27_5 = true ∧
    basicTree 27 5 base27_5 = true := by
  have h : (initialOK (boxAt 27 5) (cachedGrid 27 5) base27_5 &&
      basicTree 27 5 base27_5) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_5 : Prepared 27 5 := Or.inr ⟨base27_5,init27_5⟩
def base27_6 : Nat := baseWord 27 6
theorem init27_6 : initialOK (boxAt 27 6) (cachedGrid 27 6) base27_6 = true ∧
    basicTree 27 6 base27_6 = true := by
  have h : (initialOK (boxAt 27 6) (cachedGrid 27 6) base27_6 &&
      basicTree 27 6 base27_6) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_6 : Prepared 27 6 := Or.inr ⟨base27_6,init27_6⟩
def base27_7 : Nat := baseWord 27 7
theorem init27_7 : initialOK (boxAt 27 7) (cachedGrid 27 7) base27_7 = true ∧
    basicTree 27 7 base27_7 = true := by
  have h : (initialOK (boxAt 27 7) (cachedGrid 27 7) base27_7 &&
      basicTree 27 7 base27_7) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_7 : Prepared 27 7 := Or.inr ⟨base27_7,init27_7⟩
def base27_8 : Nat := baseWord 27 8
theorem init27_8 : initialOK (boxAt 27 8) (cachedGrid 27 8) base27_8 = true ∧
    basicTree 27 8 base27_8 = true := by
  have h : (initialOK (boxAt 27 8) (cachedGrid 27 8) base27_8 &&
      basicTree 27 8 base27_8) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_8 : Prepared 27 8 := Or.inr ⟨base27_8,init27_8⟩
def base27_9 : Nat := baseWord 27 9
theorem init27_9 : initialOK (boxAt 27 9) (cachedGrid 27 9) base27_9 = true ∧
    basicTree 27 9 base27_9 = true := by
  have h : (initialOK (boxAt 27 9) (cachedGrid 27 9) base27_9 &&
      basicTree 27 9 base27_9) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_9 : Prepared 27 9 := Or.inr ⟨base27_9,init27_9⟩
def base27_10 : Nat := baseWord 27 10
theorem init27_10 : initialOK (boxAt 27 10) (cachedGrid 27 10) base27_10 = true ∧
    basicTree 27 10 base27_10 = true := by
  have h : (initialOK (boxAt 27 10) (cachedGrid 27 10) base27_10 &&
      basicTree 27 10 base27_10) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_10 : Prepared 27 10 := Or.inr ⟨base27_10,init27_10⟩
def base27_11 : Nat := baseWord 27 11
theorem init27_11 : initialOK (boxAt 27 11) (cachedGrid 27 11) base27_11 = true ∧
    basicTree 27 11 base27_11 = true := by
  have h : (initialOK (boxAt 27 11) (cachedGrid 27 11) base27_11 &&
      basicTree 27 11 base27_11) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_11 : Prepared 27 11 := Or.inr ⟨base27_11,init27_11⟩
def base27_12 : Nat := baseWord 27 12
theorem init27_12 : initialOK (boxAt 27 12) (cachedGrid 27 12) base27_12 = true ∧
    basicTree 27 12 base27_12 = true := by
  have h : (initialOK (boxAt 27 12) (cachedGrid 27 12) base27_12 &&
      basicTree 27 12 base27_12) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_12 : Prepared 27 12 := Or.inr ⟨base27_12,init27_12⟩
def base27_13 : Nat := baseWord 27 13
theorem init27_13 : initialOK (boxAt 27 13) (cachedGrid 27 13) base27_13 = true ∧
    basicTree 27 13 base27_13 = true := by
  have h : (initialOK (boxAt 27 13) (cachedGrid 27 13) base27_13 &&
      basicTree 27 13 base27_13) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_13 : Prepared 27 13 := Or.inr ⟨base27_13,init27_13⟩
def base27_14 : Nat := baseWord 27 14
theorem init27_14 : initialOK (boxAt 27 14) (cachedGrid 27 14) base27_14 = true ∧
    basicTree 27 14 base27_14 = true := by
  have h : (initialOK (boxAt 27 14) (cachedGrid 27 14) base27_14 &&
      basicTree 27 14 base27_14) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_14 : Prepared 27 14 := Or.inr ⟨base27_14,init27_14⟩
def base27_15 : Nat := baseWord 27 15
theorem init27_15 : initialOK (boxAt 27 15) (cachedGrid 27 15) base27_15 = true ∧
    basicTree 27 15 base27_15 = true := by
  have h : (initialOK (boxAt 27 15) (cachedGrid 27 15) base27_15 &&
      basicTree 27 15 base27_15) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_15 : Prepared 27 15 := Or.inr ⟨base27_15,init27_15⟩

end Stage8Universal.D512
