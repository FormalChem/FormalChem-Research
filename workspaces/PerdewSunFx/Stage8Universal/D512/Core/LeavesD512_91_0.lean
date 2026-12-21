import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base91_0 : Nat := baseWord 91 0
theorem init91_0 : initialOK (boxAt 91 0) (cachedGrid 91 0) base91_0 = true ∧
    basicTree 91 0 base91_0 = true := by
  have h : (initialOK (boxAt 91 0) (cachedGrid 91 0) base91_0 &&
      basicTree 91 0 base91_0) = true := by
    rw [basicTree, treeAt_row 91 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep91_0 : Prepared 91 0 := Or.inr ⟨base91_0,init91_0⟩
def base91_1 : Nat := baseWord 91 1
theorem init91_1 : initialOK (boxAt 91 1) (cachedGrid 91 1) base91_1 = true ∧
    basicTree 91 1 base91_1 = true := by
  have h : (initialOK (boxAt 91 1) (cachedGrid 91 1) base91_1 &&
      basicTree 91 1 base91_1) = true := by
    rw [basicTree, treeAt_row 91 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep91_1 : Prepared 91 1 := Or.inr ⟨base91_1,init91_1⟩
theorem prep91_2 : Prepared 91 2 := Or.inl (by decide +kernel)
theorem prep91_3 : Prepared 91 3 := Or.inl (by decide +kernel)
theorem prep91_4 : Prepared 91 4 := Or.inl (by decide +kernel)
theorem prep91_5 : Prepared 91 5 := Or.inl (by decide +kernel)
theorem prep91_6 : Prepared 91 6 := Or.inl (by decide +kernel)
theorem prep91_7 : Prepared 91 7 := Or.inl (by decide +kernel)
theorem prep91_8 : Prepared 91 8 := Or.inl (by decide +kernel)
theorem prep91_9 : Prepared 91 9 := Or.inl (by decide +kernel)
theorem prep91_10 : Prepared 91 10 := Or.inl (by decide +kernel)
theorem prep91_11 : Prepared 91 11 := Or.inl (by decide +kernel)
theorem prep91_12 : Prepared 91 12 := Or.inl (by decide +kernel)
theorem prep91_13 : Prepared 91 13 := Or.inl (by decide +kernel)
theorem prep91_14 : Prepared 91 14 := Or.inl (by decide +kernel)
theorem prep91_15 : Prepared 91 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
