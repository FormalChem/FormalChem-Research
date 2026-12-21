import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base73_32 : Nat := baseWord 73 32
theorem init73_32 : initialOK (boxAt 73 32) (cachedGrid 73 32) base73_32 = true ∧
    basicTree 73 32 base73_32 = true := by
  have h : (initialOK (boxAt 73 32) (cachedGrid 73 32) base73_32 &&
      basicTree 73 32 base73_32) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_32 : Prepared 73 32 := Or.inr ⟨base73_32,init73_32⟩
def base73_33 : Nat := baseWord 73 33
theorem init73_33 : initialOK (boxAt 73 33) (cachedGrid 73 33) base73_33 = true ∧
    basicTree 73 33 base73_33 = true := by
  have h : (initialOK (boxAt 73 33) (cachedGrid 73 33) base73_33 &&
      basicTree 73 33 base73_33) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_33 : Prepared 73 33 := Or.inr ⟨base73_33,init73_33⟩
def base73_34 : Nat := baseWord 73 34
theorem init73_34 : initialOK (boxAt 73 34) (cachedGrid 73 34) base73_34 = true ∧
    basicTree 73 34 base73_34 = true := by
  have h : (initialOK (boxAt 73 34) (cachedGrid 73 34) base73_34 &&
      basicTree 73 34 base73_34) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_34 : Prepared 73 34 := Or.inr ⟨base73_34,init73_34⟩
def base73_35 : Nat := baseWord 73 35
theorem init73_35 : initialOK (boxAt 73 35) (cachedGrid 73 35) base73_35 = true ∧
    basicTree 73 35 base73_35 = true := by
  have h : (initialOK (boxAt 73 35) (cachedGrid 73 35) base73_35 &&
      basicTree 73 35 base73_35) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_35 : Prepared 73 35 := Or.inr ⟨base73_35,init73_35⟩
def base73_36 : Nat := baseWord 73 36
theorem init73_36 : initialOK (boxAt 73 36) (cachedGrid 73 36) base73_36 = true ∧
    basicTree 73 36 base73_36 = true := by
  have h : (initialOK (boxAt 73 36) (cachedGrid 73 36) base73_36 &&
      basicTree 73 36 base73_36) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_36 : Prepared 73 36 := Or.inr ⟨base73_36,init73_36⟩
def base73_37 : Nat := baseWord 73 37
theorem init73_37 : initialOK (boxAt 73 37) (cachedGrid 73 37) base73_37 = true ∧
    basicTree 73 37 base73_37 = true := by
  have h : (initialOK (boxAt 73 37) (cachedGrid 73 37) base73_37 &&
      basicTree 73 37 base73_37) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_37 : Prepared 73 37 := Or.inr ⟨base73_37,init73_37⟩
def base73_38 : Nat := baseWord 73 38
theorem init73_38 : initialOK (boxAt 73 38) (cachedGrid 73 38) base73_38 = true ∧
    basicTree 73 38 base73_38 = true := by
  have h : (initialOK (boxAt 73 38) (cachedGrid 73 38) base73_38 &&
      basicTree 73 38 base73_38) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_38 : Prepared 73 38 := Or.inr ⟨base73_38,init73_38⟩
def base73_39 : Nat := baseWord 73 39
theorem init73_39 : initialOK (boxAt 73 39) (cachedGrid 73 39) base73_39 = true ∧
    basicTree 73 39 base73_39 = true := by
  have h : (initialOK (boxAt 73 39) (cachedGrid 73 39) base73_39 &&
      basicTree 73 39 base73_39) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_39 : Prepared 73 39 := Or.inr ⟨base73_39,init73_39⟩
theorem prep73_40 : Prepared 73 40 := Or.inl (by decide +kernel)
theorem prep73_41 : Prepared 73 41 := Or.inl (by decide +kernel)
theorem prep73_42 : Prepared 73 42 := Or.inl (by decide +kernel)
theorem prep73_43 : Prepared 73 43 := Or.inl (by decide +kernel)
theorem prep73_44 : Prepared 73 44 := Or.inl (by decide +kernel)
theorem prep73_45 : Prepared 73 45 := Or.inl (by decide +kernel)
theorem prep73_46 : Prepared 73 46 := Or.inl (by decide +kernel)
theorem prep73_47 : Prepared 73 47 := Or.inl (by decide +kernel)

end Stage8Universal.D512
