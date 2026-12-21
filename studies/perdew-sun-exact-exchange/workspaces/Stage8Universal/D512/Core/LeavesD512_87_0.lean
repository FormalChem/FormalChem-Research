import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base87_0 : Nat := baseWord 87 0
theorem init87_0 : initialOK (boxAt 87 0) (cachedGrid 87 0) base87_0 = true ∧
    basicTree 87 0 base87_0 = true := by
  have h : (initialOK (boxAt 87 0) (cachedGrid 87 0) base87_0 &&
      basicTree 87 0 base87_0) = true := by
    rw [basicTree, treeAt_row 87 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep87_0 : Prepared 87 0 := Or.inr ⟨base87_0,init87_0⟩
def base87_1 : Nat := baseWord 87 1
theorem init87_1 : initialOK (boxAt 87 1) (cachedGrid 87 1) base87_1 = true ∧
    basicTree 87 1 base87_1 = true := by
  have h : (initialOK (boxAt 87 1) (cachedGrid 87 1) base87_1 &&
      basicTree 87 1 base87_1) = true := by
    rw [basicTree, treeAt_row 87 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep87_1 : Prepared 87 1 := Or.inr ⟨base87_1,init87_1⟩
def base87_2 : Nat := baseWord 87 2
theorem init87_2 : initialOK (boxAt 87 2) (cachedGrid 87 2) base87_2 = true ∧
    basicTree 87 2 base87_2 = true := by
  have h : (initialOK (boxAt 87 2) (cachedGrid 87 2) base87_2 &&
      basicTree 87 2 base87_2) = true := by
    rw [basicTree, treeAt_row 87 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep87_2 : Prepared 87 2 := Or.inr ⟨base87_2,init87_2⟩
def base87_3 : Nat := baseWord 87 3
theorem init87_3 : initialOK (boxAt 87 3) (cachedGrid 87 3) base87_3 = true ∧
    basicTree 87 3 base87_3 = true := by
  have h : (initialOK (boxAt 87 3) (cachedGrid 87 3) base87_3 &&
      basicTree 87 3 base87_3) = true := by
    rw [basicTree, treeAt_row 87 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep87_3 : Prepared 87 3 := Or.inr ⟨base87_3,init87_3⟩
def base87_4 : Nat := baseWord 87 4
theorem init87_4 : initialOK (boxAt 87 4) (cachedGrid 87 4) base87_4 = true ∧
    basicTree 87 4 base87_4 = true := by
  have h : (initialOK (boxAt 87 4) (cachedGrid 87 4) base87_4 &&
      basicTree 87 4 base87_4) = true := by
    rw [basicTree, treeAt_row 87 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep87_4 : Prepared 87 4 := Or.inr ⟨base87_4,init87_4⟩
def base87_5 : Nat := baseWord 87 5
theorem init87_5 : initialOK (boxAt 87 5) (cachedGrid 87 5) base87_5 = true ∧
    basicTree 87 5 base87_5 = true := by
  have h : (initialOK (boxAt 87 5) (cachedGrid 87 5) base87_5 &&
      basicTree 87 5 base87_5) = true := by
    rw [basicTree, treeAt_row 87 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep87_5 : Prepared 87 5 := Or.inr ⟨base87_5,init87_5⟩
def base87_6 : Nat := baseWord 87 6
theorem init87_6 : initialOK (boxAt 87 6) (cachedGrid 87 6) base87_6 = true ∧
    basicTree 87 6 base87_6 = true := by
  have h : (initialOK (boxAt 87 6) (cachedGrid 87 6) base87_6 &&
      basicTree 87 6 base87_6) = true := by
    rw [basicTree, treeAt_row 87 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep87_6 : Prepared 87 6 := Or.inr ⟨base87_6,init87_6⟩
theorem prep87_7 : Prepared 87 7 := Or.inl (by decide +kernel)
theorem prep87_8 : Prepared 87 8 := Or.inl (by decide +kernel)
theorem prep87_9 : Prepared 87 9 := Or.inl (by decide +kernel)
theorem prep87_10 : Prepared 87 10 := Or.inl (by decide +kernel)
theorem prep87_11 : Prepared 87 11 := Or.inl (by decide +kernel)
theorem prep87_12 : Prepared 87 12 := Or.inl (by decide +kernel)
theorem prep87_13 : Prepared 87 13 := Or.inl (by decide +kernel)
theorem prep87_14 : Prepared 87 14 := Or.inl (by decide +kernel)
theorem prep87_15 : Prepared 87 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
