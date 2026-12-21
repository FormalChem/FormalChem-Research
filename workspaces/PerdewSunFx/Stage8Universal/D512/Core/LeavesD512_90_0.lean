import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base90_0 : Nat := baseWord 90 0
theorem init90_0 : initialOK (boxAt 90 0) (cachedGrid 90 0) base90_0 = true ∧
    basicTree 90 0 base90_0 = true := by
  have h : (initialOK (boxAt 90 0) (cachedGrid 90 0) base90_0 &&
      basicTree 90 0 base90_0) = true := by
    rw [basicTree, treeAt_row 90 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep90_0 : Prepared 90 0 := Or.inr ⟨base90_0,init90_0⟩
def base90_1 : Nat := baseWord 90 1
theorem init90_1 : initialOK (boxAt 90 1) (cachedGrid 90 1) base90_1 = true ∧
    basicTree 90 1 base90_1 = true := by
  have h : (initialOK (boxAt 90 1) (cachedGrid 90 1) base90_1 &&
      basicTree 90 1 base90_1) = true := by
    rw [basicTree, treeAt_row 90 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep90_1 : Prepared 90 1 := Or.inr ⟨base90_1,init90_1⟩
def base90_2 : Nat := baseWord 90 2
theorem init90_2 : initialOK (boxAt 90 2) (cachedGrid 90 2) base90_2 = true ∧
    basicTree 90 2 base90_2 = true := by
  have h : (initialOK (boxAt 90 2) (cachedGrid 90 2) base90_2 &&
      basicTree 90 2 base90_2) = true := by
    rw [basicTree, treeAt_row 90 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep90_2 : Prepared 90 2 := Or.inr ⟨base90_2,init90_2⟩
theorem prep90_3 : Prepared 90 3 := Or.inl (by decide +kernel)
theorem prep90_4 : Prepared 90 4 := Or.inl (by decide +kernel)
theorem prep90_5 : Prepared 90 5 := Or.inl (by decide +kernel)
theorem prep90_6 : Prepared 90 6 := Or.inl (by decide +kernel)
theorem prep90_7 : Prepared 90 7 := Or.inl (by decide +kernel)
theorem prep90_8 : Prepared 90 8 := Or.inl (by decide +kernel)
theorem prep90_9 : Prepared 90 9 := Or.inl (by decide +kernel)
theorem prep90_10 : Prepared 90 10 := Or.inl (by decide +kernel)
theorem prep90_11 : Prepared 90 11 := Or.inl (by decide +kernel)
theorem prep90_12 : Prepared 90 12 := Or.inl (by decide +kernel)
theorem prep90_13 : Prepared 90 13 := Or.inl (by decide +kernel)
theorem prep90_14 : Prepared 90 14 := Or.inl (by decide +kernel)
theorem prep90_15 : Prepared 90 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
