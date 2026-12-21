import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base71_32 : Nat := baseWord 71 32
theorem init71_32 : initialOK (boxAt 71 32) (cachedGrid 71 32) base71_32 = true ∧
    basicTree 71 32 base71_32 = true := by
  have h : (initialOK (boxAt 71 32) (cachedGrid 71 32) base71_32 &&
      basicTree 71 32 base71_32) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_32 : Prepared 71 32 := Or.inr ⟨base71_32,init71_32⟩
def base71_33 : Nat := baseWord 71 33
theorem init71_33 : initialOK (boxAt 71 33) (cachedGrid 71 33) base71_33 = true ∧
    basicTree 71 33 base71_33 = true := by
  have h : (initialOK (boxAt 71 33) (cachedGrid 71 33) base71_33 &&
      basicTree 71 33 base71_33) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_33 : Prepared 71 33 := Or.inr ⟨base71_33,init71_33⟩
def base71_34 : Nat := baseWord 71 34
theorem init71_34 : initialOK (boxAt 71 34) (cachedGrid 71 34) base71_34 = true ∧
    basicTree 71 34 base71_34 = true := by
  have h : (initialOK (boxAt 71 34) (cachedGrid 71 34) base71_34 &&
      basicTree 71 34 base71_34) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_34 : Prepared 71 34 := Or.inr ⟨base71_34,init71_34⟩
def base71_35 : Nat := baseWord 71 35
theorem init71_35 : initialOK (boxAt 71 35) (cachedGrid 71 35) base71_35 = true ∧
    basicTree 71 35 base71_35 = true := by
  have h : (initialOK (boxAt 71 35) (cachedGrid 71 35) base71_35 &&
      basicTree 71 35 base71_35) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_35 : Prepared 71 35 := Or.inr ⟨base71_35,init71_35⟩
def base71_36 : Nat := baseWord 71 36
theorem init71_36 : initialOK (boxAt 71 36) (cachedGrid 71 36) base71_36 = true ∧
    basicTree 71 36 base71_36 = true := by
  have h : (initialOK (boxAt 71 36) (cachedGrid 71 36) base71_36 &&
      basicTree 71 36 base71_36) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_36 : Prepared 71 36 := Or.inr ⟨base71_36,init71_36⟩
def base71_37 : Nat := baseWord 71 37
theorem init71_37 : initialOK (boxAt 71 37) (cachedGrid 71 37) base71_37 = true ∧
    basicTree 71 37 base71_37 = true := by
  have h : (initialOK (boxAt 71 37) (cachedGrid 71 37) base71_37 &&
      basicTree 71 37 base71_37) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_37 : Prepared 71 37 := Or.inr ⟨base71_37,init71_37⟩
def base71_38 : Nat := baseWord 71 38
theorem init71_38 : initialOK (boxAt 71 38) (cachedGrid 71 38) base71_38 = true ∧
    basicTree 71 38 base71_38 = true := by
  have h : (initialOK (boxAt 71 38) (cachedGrid 71 38) base71_38 &&
      basicTree 71 38 base71_38) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_38 : Prepared 71 38 := Or.inr ⟨base71_38,init71_38⟩
def base71_39 : Nat := baseWord 71 39
theorem init71_39 : initialOK (boxAt 71 39) (cachedGrid 71 39) base71_39 = true ∧
    basicTree 71 39 base71_39 = true := by
  have h : (initialOK (boxAt 71 39) (cachedGrid 71 39) base71_39 &&
      basicTree 71 39 base71_39) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_39 : Prepared 71 39 := Or.inr ⟨base71_39,init71_39⟩
def base71_40 : Nat := baseWord 71 40
theorem init71_40 : initialOK (boxAt 71 40) (cachedGrid 71 40) base71_40 = true ∧
    basicTree 71 40 base71_40 = true := by
  have h : (initialOK (boxAt 71 40) (cachedGrid 71 40) base71_40 &&
      basicTree 71 40 base71_40) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_40 : Prepared 71 40 := Or.inr ⟨base71_40,init71_40⟩
def base71_41 : Nat := baseWord 71 41
theorem init71_41 : initialOK (boxAt 71 41) (cachedGrid 71 41) base71_41 = true ∧
    basicTree 71 41 base71_41 = true := by
  have h : (initialOK (boxAt 71 41) (cachedGrid 71 41) base71_41 &&
      basicTree 71 41 base71_41) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_41 : Prepared 71 41 := Or.inr ⟨base71_41,init71_41⟩
def base71_42 : Nat := baseWord 71 42
theorem init71_42 : initialOK (boxAt 71 42) (cachedGrid 71 42) base71_42 = true ∧
    basicTree 71 42 base71_42 = true := by
  have h : (initialOK (boxAt 71 42) (cachedGrid 71 42) base71_42 &&
      basicTree 71 42 base71_42) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_42 : Prepared 71 42 := Or.inr ⟨base71_42,init71_42⟩
def base71_43 : Nat := baseWord 71 43
theorem init71_43 : initialOK (boxAt 71 43) (cachedGrid 71 43) base71_43 = true ∧
    basicTree 71 43 base71_43 = true := by
  have h : (initialOK (boxAt 71 43) (cachedGrid 71 43) base71_43 &&
      basicTree 71 43 base71_43) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_43 : Prepared 71 43 := Or.inr ⟨base71_43,init71_43⟩
def base71_44 : Nat := baseWord 71 44
theorem init71_44 : initialOK (boxAt 71 44) (cachedGrid 71 44) base71_44 = true ∧
    basicTree 71 44 base71_44 = true := by
  have h : (initialOK (boxAt 71 44) (cachedGrid 71 44) base71_44 &&
      basicTree 71 44 base71_44) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_44 : Prepared 71 44 := Or.inr ⟨base71_44,init71_44⟩
theorem prep71_45 : Prepared 71 45 := Or.inl (by decide +kernel)
theorem prep71_46 : Prepared 71 46 := Or.inl (by decide +kernel)
theorem prep71_47 : Prepared 71 47 := Or.inl (by decide +kernel)

end Stage8Universal.D512
