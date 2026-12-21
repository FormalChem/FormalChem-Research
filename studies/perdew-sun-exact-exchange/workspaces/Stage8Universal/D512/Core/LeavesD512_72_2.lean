import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base72_32 : Nat := baseWord 72 32
theorem init72_32 : initialOK (boxAt 72 32) (cachedGrid 72 32) base72_32 = true ∧
    basicTree 72 32 base72_32 = true := by
  have h : (initialOK (boxAt 72 32) (cachedGrid 72 32) base72_32 &&
      basicTree 72 32 base72_32) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_32 : Prepared 72 32 := Or.inr ⟨base72_32,init72_32⟩
def base72_33 : Nat := baseWord 72 33
theorem init72_33 : initialOK (boxAt 72 33) (cachedGrid 72 33) base72_33 = true ∧
    basicTree 72 33 base72_33 = true := by
  have h : (initialOK (boxAt 72 33) (cachedGrid 72 33) base72_33 &&
      basicTree 72 33 base72_33) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_33 : Prepared 72 33 := Or.inr ⟨base72_33,init72_33⟩
def base72_34 : Nat := baseWord 72 34
theorem init72_34 : initialOK (boxAt 72 34) (cachedGrid 72 34) base72_34 = true ∧
    basicTree 72 34 base72_34 = true := by
  have h : (initialOK (boxAt 72 34) (cachedGrid 72 34) base72_34 &&
      basicTree 72 34 base72_34) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_34 : Prepared 72 34 := Or.inr ⟨base72_34,init72_34⟩
def base72_35 : Nat := baseWord 72 35
theorem init72_35 : initialOK (boxAt 72 35) (cachedGrid 72 35) base72_35 = true ∧
    basicTree 72 35 base72_35 = true := by
  have h : (initialOK (boxAt 72 35) (cachedGrid 72 35) base72_35 &&
      basicTree 72 35 base72_35) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_35 : Prepared 72 35 := Or.inr ⟨base72_35,init72_35⟩
def base72_36 : Nat := baseWord 72 36
theorem init72_36 : initialOK (boxAt 72 36) (cachedGrid 72 36) base72_36 = true ∧
    basicTree 72 36 base72_36 = true := by
  have h : (initialOK (boxAt 72 36) (cachedGrid 72 36) base72_36 &&
      basicTree 72 36 base72_36) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_36 : Prepared 72 36 := Or.inr ⟨base72_36,init72_36⟩
def base72_37 : Nat := baseWord 72 37
theorem init72_37 : initialOK (boxAt 72 37) (cachedGrid 72 37) base72_37 = true ∧
    basicTree 72 37 base72_37 = true := by
  have h : (initialOK (boxAt 72 37) (cachedGrid 72 37) base72_37 &&
      basicTree 72 37 base72_37) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_37 : Prepared 72 37 := Or.inr ⟨base72_37,init72_37⟩
def base72_38 : Nat := baseWord 72 38
theorem init72_38 : initialOK (boxAt 72 38) (cachedGrid 72 38) base72_38 = true ∧
    basicTree 72 38 base72_38 = true := by
  have h : (initialOK (boxAt 72 38) (cachedGrid 72 38) base72_38 &&
      basicTree 72 38 base72_38) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_38 : Prepared 72 38 := Or.inr ⟨base72_38,init72_38⟩
def base72_39 : Nat := baseWord 72 39
theorem init72_39 : initialOK (boxAt 72 39) (cachedGrid 72 39) base72_39 = true ∧
    basicTree 72 39 base72_39 = true := by
  have h : (initialOK (boxAt 72 39) (cachedGrid 72 39) base72_39 &&
      basicTree 72 39 base72_39) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_39 : Prepared 72 39 := Or.inr ⟨base72_39,init72_39⟩
def base72_40 : Nat := baseWord 72 40
theorem init72_40 : initialOK (boxAt 72 40) (cachedGrid 72 40) base72_40 = true ∧
    basicTree 72 40 base72_40 = true := by
  have h : (initialOK (boxAt 72 40) (cachedGrid 72 40) base72_40 &&
      basicTree 72 40 base72_40) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_40 : Prepared 72 40 := Or.inr ⟨base72_40,init72_40⟩
def base72_41 : Nat := baseWord 72 41
theorem init72_41 : initialOK (boxAt 72 41) (cachedGrid 72 41) base72_41 = true ∧
    basicTree 72 41 base72_41 = true := by
  have h : (initialOK (boxAt 72 41) (cachedGrid 72 41) base72_41 &&
      basicTree 72 41 base72_41) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_41 : Prepared 72 41 := Or.inr ⟨base72_41,init72_41⟩
theorem prep72_42 : Prepared 72 42 := Or.inl (by decide +kernel)
theorem prep72_43 : Prepared 72 43 := Or.inl (by decide +kernel)
theorem prep72_44 : Prepared 72 44 := Or.inl (by decide +kernel)
theorem prep72_45 : Prepared 72 45 := Or.inl (by decide +kernel)
theorem prep72_46 : Prepared 72 46 := Or.inl (by decide +kernel)
theorem prep72_47 : Prepared 72 47 := Or.inl (by decide +kernel)

end Stage8Universal.D512
