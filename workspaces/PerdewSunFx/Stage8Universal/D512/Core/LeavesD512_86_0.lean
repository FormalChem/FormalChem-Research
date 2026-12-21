import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base86_0 : Nat := baseWord 86 0
theorem init86_0 : initialOK (boxAt 86 0) (cachedGrid 86 0) base86_0 = true ∧
    basicTree 86 0 base86_0 = true := by
  have h : (initialOK (boxAt 86 0) (cachedGrid 86 0) base86_0 &&
      basicTree 86 0 base86_0) = true := by
    rw [basicTree, treeAt_row 86 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep86_0 : Prepared 86 0 := Or.inr ⟨base86_0,init86_0⟩
def base86_1 : Nat := baseWord 86 1
theorem init86_1 : initialOK (boxAt 86 1) (cachedGrid 86 1) base86_1 = true ∧
    basicTree 86 1 base86_1 = true := by
  have h : (initialOK (boxAt 86 1) (cachedGrid 86 1) base86_1 &&
      basicTree 86 1 base86_1) = true := by
    rw [basicTree, treeAt_row 86 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep86_1 : Prepared 86 1 := Or.inr ⟨base86_1,init86_1⟩
def base86_2 : Nat := baseWord 86 2
theorem init86_2 : initialOK (boxAt 86 2) (cachedGrid 86 2) base86_2 = true ∧
    basicTree 86 2 base86_2 = true := by
  have h : (initialOK (boxAt 86 2) (cachedGrid 86 2) base86_2 &&
      basicTree 86 2 base86_2) = true := by
    rw [basicTree, treeAt_row 86 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep86_2 : Prepared 86 2 := Or.inr ⟨base86_2,init86_2⟩
def base86_3 : Nat := baseWord 86 3
theorem init86_3 : initialOK (boxAt 86 3) (cachedGrid 86 3) base86_3 = true ∧
    basicTree 86 3 base86_3 = true := by
  have h : (initialOK (boxAt 86 3) (cachedGrid 86 3) base86_3 &&
      basicTree 86 3 base86_3) = true := by
    rw [basicTree, treeAt_row 86 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep86_3 : Prepared 86 3 := Or.inr ⟨base86_3,init86_3⟩
def base86_4 : Nat := baseWord 86 4
theorem init86_4 : initialOK (boxAt 86 4) (cachedGrid 86 4) base86_4 = true ∧
    basicTree 86 4 base86_4 = true := by
  have h : (initialOK (boxAt 86 4) (cachedGrid 86 4) base86_4 &&
      basicTree 86 4 base86_4) = true := by
    rw [basicTree, treeAt_row 86 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep86_4 : Prepared 86 4 := Or.inr ⟨base86_4,init86_4⟩
def base86_5 : Nat := baseWord 86 5
theorem init86_5 : initialOK (boxAt 86 5) (cachedGrid 86 5) base86_5 = true ∧
    basicTree 86 5 base86_5 = true := by
  have h : (initialOK (boxAt 86 5) (cachedGrid 86 5) base86_5 &&
      basicTree 86 5 base86_5) = true := by
    rw [basicTree, treeAt_row 86 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep86_5 : Prepared 86 5 := Or.inr ⟨base86_5,init86_5⟩
def base86_6 : Nat := baseWord 86 6
theorem init86_6 : initialOK (boxAt 86 6) (cachedGrid 86 6) base86_6 = true ∧
    basicTree 86 6 base86_6 = true := by
  have h : (initialOK (boxAt 86 6) (cachedGrid 86 6) base86_6 &&
      basicTree 86 6 base86_6) = true := by
    rw [basicTree, treeAt_row 86 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep86_6 : Prepared 86 6 := Or.inr ⟨base86_6,init86_6⟩
def base86_7 : Nat := baseWord 86 7
theorem init86_7 : initialOK (boxAt 86 7) (cachedGrid 86 7) base86_7 = true ∧
    basicTree 86 7 base86_7 = true := by
  have h : (initialOK (boxAt 86 7) (cachedGrid 86 7) base86_7 &&
      basicTree 86 7 base86_7) = true := by
    rw [basicTree, treeAt_row 86 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep86_7 : Prepared 86 7 := Or.inr ⟨base86_7,init86_7⟩
def base86_8 : Nat := baseWord 86 8
theorem init86_8 : initialOK (boxAt 86 8) (cachedGrid 86 8) base86_8 = true ∧
    basicTree 86 8 base86_8 = true := by
  have h : (initialOK (boxAt 86 8) (cachedGrid 86 8) base86_8 &&
      basicTree 86 8 base86_8) = true := by
    rw [basicTree, treeAt_row 86 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep86_8 : Prepared 86 8 := Or.inr ⟨base86_8,init86_8⟩
theorem prep86_9 : Prepared 86 9 := Or.inl (by decide +kernel)
theorem prep86_10 : Prepared 86 10 := Or.inl (by decide +kernel)
theorem prep86_11 : Prepared 86 11 := Or.inl (by decide +kernel)
theorem prep86_12 : Prepared 86 12 := Or.inl (by decide +kernel)
theorem prep86_13 : Prepared 86 13 := Or.inl (by decide +kernel)
theorem prep86_14 : Prepared 86 14 := Or.inl (by decide +kernel)
theorem prep86_15 : Prepared 86 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
