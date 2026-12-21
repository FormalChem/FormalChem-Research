import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base88_0 : Nat := baseWord 88 0
theorem init88_0 : initialOK (boxAt 88 0) (cachedGrid 88 0) base88_0 = true ∧
    basicTree 88 0 base88_0 = true := by
  have h : (initialOK (boxAt 88 0) (cachedGrid 88 0) base88_0 &&
      basicTree 88 0 base88_0) = true := by
    rw [basicTree, treeAt_row 88 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep88_0 : Prepared 88 0 := Or.inr ⟨base88_0,init88_0⟩
def base88_1 : Nat := baseWord 88 1
theorem init88_1 : initialOK (boxAt 88 1) (cachedGrid 88 1) base88_1 = true ∧
    basicTree 88 1 base88_1 = true := by
  have h : (initialOK (boxAt 88 1) (cachedGrid 88 1) base88_1 &&
      basicTree 88 1 base88_1) = true := by
    rw [basicTree, treeAt_row 88 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep88_1 : Prepared 88 1 := Or.inr ⟨base88_1,init88_1⟩
def base88_2 : Nat := baseWord 88 2
theorem init88_2 : initialOK (boxAt 88 2) (cachedGrid 88 2) base88_2 = true ∧
    basicTree 88 2 base88_2 = true := by
  have h : (initialOK (boxAt 88 2) (cachedGrid 88 2) base88_2 &&
      basicTree 88 2 base88_2) = true := by
    rw [basicTree, treeAt_row 88 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep88_2 : Prepared 88 2 := Or.inr ⟨base88_2,init88_2⟩
def base88_3 : Nat := baseWord 88 3
theorem init88_3 : initialOK (boxAt 88 3) (cachedGrid 88 3) base88_3 = true ∧
    basicTree 88 3 base88_3 = true := by
  have h : (initialOK (boxAt 88 3) (cachedGrid 88 3) base88_3 &&
      basicTree 88 3 base88_3) = true := by
    rw [basicTree, treeAt_row 88 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep88_3 : Prepared 88 3 := Or.inr ⟨base88_3,init88_3⟩
def base88_4 : Nat := baseWord 88 4
theorem init88_4 : initialOK (boxAt 88 4) (cachedGrid 88 4) base88_4 = true ∧
    basicTree 88 4 base88_4 = true := by
  have h : (initialOK (boxAt 88 4) (cachedGrid 88 4) base88_4 &&
      basicTree 88 4 base88_4) = true := by
    rw [basicTree, treeAt_row 88 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep88_4 : Prepared 88 4 := Or.inr ⟨base88_4,init88_4⟩
theorem prep88_5 : Prepared 88 5 := Or.inl (by decide +kernel)
theorem prep88_6 : Prepared 88 6 := Or.inl (by decide +kernel)
theorem prep88_7 : Prepared 88 7 := Or.inl (by decide +kernel)
theorem prep88_8 : Prepared 88 8 := Or.inl (by decide +kernel)
theorem prep88_9 : Prepared 88 9 := Or.inl (by decide +kernel)
theorem prep88_10 : Prepared 88 10 := Or.inl (by decide +kernel)
theorem prep88_11 : Prepared 88 11 := Or.inl (by decide +kernel)
theorem prep88_12 : Prepared 88 12 := Or.inl (by decide +kernel)
theorem prep88_13 : Prepared 88 13 := Or.inl (by decide +kernel)
theorem prep88_14 : Prepared 88 14 := Or.inl (by decide +kernel)
theorem prep88_15 : Prepared 88 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
