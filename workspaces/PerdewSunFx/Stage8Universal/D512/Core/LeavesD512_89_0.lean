import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base89_0 : Nat := baseWord 89 0
theorem init89_0 : initialOK (boxAt 89 0) (cachedGrid 89 0) base89_0 = true ∧
    basicTree 89 0 base89_0 = true := by
  have h : (initialOK (boxAt 89 0) (cachedGrid 89 0) base89_0 &&
      basicTree 89 0 base89_0) = true := by
    rw [basicTree, treeAt_row 89 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep89_0 : Prepared 89 0 := Or.inr ⟨base89_0,init89_0⟩
def base89_1 : Nat := baseWord 89 1
theorem init89_1 : initialOK (boxAt 89 1) (cachedGrid 89 1) base89_1 = true ∧
    basicTree 89 1 base89_1 = true := by
  have h : (initialOK (boxAt 89 1) (cachedGrid 89 1) base89_1 &&
      basicTree 89 1 base89_1) = true := by
    rw [basicTree, treeAt_row 89 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep89_1 : Prepared 89 1 := Or.inr ⟨base89_1,init89_1⟩
def base89_2 : Nat := baseWord 89 2
theorem init89_2 : initialOK (boxAt 89 2) (cachedGrid 89 2) base89_2 = true ∧
    basicTree 89 2 base89_2 = true := by
  have h : (initialOK (boxAt 89 2) (cachedGrid 89 2) base89_2 &&
      basicTree 89 2 base89_2) = true := by
    rw [basicTree, treeAt_row 89 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep89_2 : Prepared 89 2 := Or.inr ⟨base89_2,init89_2⟩
def base89_3 : Nat := baseWord 89 3
theorem init89_3 : initialOK (boxAt 89 3) (cachedGrid 89 3) base89_3 = true ∧
    basicTree 89 3 base89_3 = true := by
  have h : (initialOK (boxAt 89 3) (cachedGrid 89 3) base89_3 &&
      basicTree 89 3 base89_3) = true := by
    rw [basicTree, treeAt_row 89 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep89_3 : Prepared 89 3 := Or.inr ⟨base89_3,init89_3⟩
theorem prep89_4 : Prepared 89 4 := Or.inl (by decide +kernel)
theorem prep89_5 : Prepared 89 5 := Or.inl (by decide +kernel)
theorem prep89_6 : Prepared 89 6 := Or.inl (by decide +kernel)
theorem prep89_7 : Prepared 89 7 := Or.inl (by decide +kernel)
theorem prep89_8 : Prepared 89 8 := Or.inl (by decide +kernel)
theorem prep89_9 : Prepared 89 9 := Or.inl (by decide +kernel)
theorem prep89_10 : Prepared 89 10 := Or.inl (by decide +kernel)
theorem prep89_11 : Prepared 89 11 := Or.inl (by decide +kernel)
theorem prep89_12 : Prepared 89 12 := Or.inl (by decide +kernel)
theorem prep89_13 : Prepared 89 13 := Or.inl (by decide +kernel)
theorem prep89_14 : Prepared 89 14 := Or.inl (by decide +kernel)
theorem prep89_15 : Prepared 89 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
