import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base85_0 : Nat := baseWord 85 0
theorem init85_0 : initialOK (boxAt 85 0) (cachedGrid 85 0) base85_0 = true ∧
    basicTree 85 0 base85_0 = true := by
  have h : (initialOK (boxAt 85 0) (cachedGrid 85 0) base85_0 &&
      basicTree 85 0 base85_0) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_0 : Prepared 85 0 := Or.inr ⟨base85_0,init85_0⟩
def base85_1 : Nat := baseWord 85 1
theorem init85_1 : initialOK (boxAt 85 1) (cachedGrid 85 1) base85_1 = true ∧
    basicTree 85 1 base85_1 = true := by
  have h : (initialOK (boxAt 85 1) (cachedGrid 85 1) base85_1 &&
      basicTree 85 1 base85_1) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_1 : Prepared 85 1 := Or.inr ⟨base85_1,init85_1⟩
def base85_2 : Nat := baseWord 85 2
theorem init85_2 : initialOK (boxAt 85 2) (cachedGrid 85 2) base85_2 = true ∧
    basicTree 85 2 base85_2 = true := by
  have h : (initialOK (boxAt 85 2) (cachedGrid 85 2) base85_2 &&
      basicTree 85 2 base85_2) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_2 : Prepared 85 2 := Or.inr ⟨base85_2,init85_2⟩
def base85_3 : Nat := baseWord 85 3
theorem init85_3 : initialOK (boxAt 85 3) (cachedGrid 85 3) base85_3 = true ∧
    basicTree 85 3 base85_3 = true := by
  have h : (initialOK (boxAt 85 3) (cachedGrid 85 3) base85_3 &&
      basicTree 85 3 base85_3) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_3 : Prepared 85 3 := Or.inr ⟨base85_3,init85_3⟩
def base85_4 : Nat := baseWord 85 4
theorem init85_4 : initialOK (boxAt 85 4) (cachedGrid 85 4) base85_4 = true ∧
    basicTree 85 4 base85_4 = true := by
  have h : (initialOK (boxAt 85 4) (cachedGrid 85 4) base85_4 &&
      basicTree 85 4 base85_4) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_4 : Prepared 85 4 := Or.inr ⟨base85_4,init85_4⟩
def base85_5 : Nat := baseWord 85 5
theorem init85_5 : initialOK (boxAt 85 5) (cachedGrid 85 5) base85_5 = true ∧
    basicTree 85 5 base85_5 = true := by
  have h : (initialOK (boxAt 85 5) (cachedGrid 85 5) base85_5 &&
      basicTree 85 5 base85_5) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_5 : Prepared 85 5 := Or.inr ⟨base85_5,init85_5⟩
def base85_6 : Nat := baseWord 85 6
theorem init85_6 : initialOK (boxAt 85 6) (cachedGrid 85 6) base85_6 = true ∧
    basicTree 85 6 base85_6 = true := by
  have h : (initialOK (boxAt 85 6) (cachedGrid 85 6) base85_6 &&
      basicTree 85 6 base85_6) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_6 : Prepared 85 6 := Or.inr ⟨base85_6,init85_6⟩
def base85_7 : Nat := baseWord 85 7
theorem init85_7 : initialOK (boxAt 85 7) (cachedGrid 85 7) base85_7 = true ∧
    basicTree 85 7 base85_7 = true := by
  have h : (initialOK (boxAt 85 7) (cachedGrid 85 7) base85_7 &&
      basicTree 85 7 base85_7) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_7 : Prepared 85 7 := Or.inr ⟨base85_7,init85_7⟩
def base85_8 : Nat := baseWord 85 8
theorem init85_8 : initialOK (boxAt 85 8) (cachedGrid 85 8) base85_8 = true ∧
    basicTree 85 8 base85_8 = true := by
  have h : (initialOK (boxAt 85 8) (cachedGrid 85 8) base85_8 &&
      basicTree 85 8 base85_8) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_8 : Prepared 85 8 := Or.inr ⟨base85_8,init85_8⟩
def base85_9 : Nat := baseWord 85 9
theorem init85_9 : initialOK (boxAt 85 9) (cachedGrid 85 9) base85_9 = true ∧
    basicTree 85 9 base85_9 = true := by
  have h : (initialOK (boxAt 85 9) (cachedGrid 85 9) base85_9 &&
      basicTree 85 9 base85_9) = true := by
    rw [basicTree, treeAt_row 85 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep85_9 : Prepared 85 9 := Or.inr ⟨base85_9,init85_9⟩
theorem prep85_10 : Prepared 85 10 := Or.inl (by decide +kernel)
theorem prep85_11 : Prepared 85 11 := Or.inl (by decide +kernel)
theorem prep85_12 : Prepared 85 12 := Or.inl (by decide +kernel)
theorem prep85_13 : Prepared 85 13 := Or.inl (by decide +kernel)
theorem prep85_14 : Prepared 85 14 := Or.inl (by decide +kernel)
theorem prep85_15 : Prepared 85 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
