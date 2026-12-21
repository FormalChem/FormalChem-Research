import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base74_32 : Nat := baseWord 74 32
theorem init74_32 : initialOK (boxAt 74 32) (cachedGrid 74 32) base74_32 = true ∧
    basicTree 74 32 base74_32 = true := by
  have h : (initialOK (boxAt 74 32) (cachedGrid 74 32) base74_32 &&
      basicTree 74 32 base74_32) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_32 : Prepared 74 32 := Or.inr ⟨base74_32,init74_32⟩
def base74_33 : Nat := baseWord 74 33
theorem init74_33 : initialOK (boxAt 74 33) (cachedGrid 74 33) base74_33 = true ∧
    basicTree 74 33 base74_33 = true := by
  have h : (initialOK (boxAt 74 33) (cachedGrid 74 33) base74_33 &&
      basicTree 74 33 base74_33) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_33 : Prepared 74 33 := Or.inr ⟨base74_33,init74_33⟩
def base74_34 : Nat := baseWord 74 34
theorem init74_34 : initialOK (boxAt 74 34) (cachedGrid 74 34) base74_34 = true ∧
    basicTree 74 34 base74_34 = true := by
  have h : (initialOK (boxAt 74 34) (cachedGrid 74 34) base74_34 &&
      basicTree 74 34 base74_34) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_34 : Prepared 74 34 := Or.inr ⟨base74_34,init74_34⟩
def base74_35 : Nat := baseWord 74 35
theorem init74_35 : initialOK (boxAt 74 35) (cachedGrid 74 35) base74_35 = true ∧
    basicTree 74 35 base74_35 = true := by
  have h : (initialOK (boxAt 74 35) (cachedGrid 74 35) base74_35 &&
      basicTree 74 35 base74_35) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_35 : Prepared 74 35 := Or.inr ⟨base74_35,init74_35⟩
def base74_36 : Nat := baseWord 74 36
theorem init74_36 : initialOK (boxAt 74 36) (cachedGrid 74 36) base74_36 = true ∧
    basicTree 74 36 base74_36 = true := by
  have h : (initialOK (boxAt 74 36) (cachedGrid 74 36) base74_36 &&
      basicTree 74 36 base74_36) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_36 : Prepared 74 36 := Or.inr ⟨base74_36,init74_36⟩
theorem prep74_37 : Prepared 74 37 := Or.inl (by decide +kernel)
theorem prep74_38 : Prepared 74 38 := Or.inl (by decide +kernel)
theorem prep74_39 : Prepared 74 39 := Or.inl (by decide +kernel)
theorem prep74_40 : Prepared 74 40 := Or.inl (by decide +kernel)
theorem prep74_41 : Prepared 74 41 := Or.inl (by decide +kernel)
theorem prep74_42 : Prepared 74 42 := Or.inl (by decide +kernel)
theorem prep74_43 : Prepared 74 43 := Or.inl (by decide +kernel)
theorem prep74_44 : Prepared 74 44 := Or.inl (by decide +kernel)
theorem prep74_45 : Prepared 74 45 := Or.inl (by decide +kernel)
theorem prep74_46 : Prepared 74 46 := Or.inl (by decide +kernel)
theorem prep74_47 : Prepared 74 47 := Or.inl (by decide +kernel)

end Stage8Universal.D512
