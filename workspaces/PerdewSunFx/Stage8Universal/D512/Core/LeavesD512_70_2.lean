import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base70_32 : Nat := baseWord 70 32
theorem init70_32 : initialOK (boxAt 70 32) (cachedGrid 70 32) base70_32 = true ∧
    basicTree 70 32 base70_32 = true := by
  have h : (initialOK (boxAt 70 32) (cachedGrid 70 32) base70_32 &&
      basicTree 70 32 base70_32) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_32 : Prepared 70 32 := Or.inr ⟨base70_32,init70_32⟩
def base70_33 : Nat := baseWord 70 33
theorem init70_33 : initialOK (boxAt 70 33) (cachedGrid 70 33) base70_33 = true ∧
    basicTree 70 33 base70_33 = true := by
  have h : (initialOK (boxAt 70 33) (cachedGrid 70 33) base70_33 &&
      basicTree 70 33 base70_33) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_33 : Prepared 70 33 := Or.inr ⟨base70_33,init70_33⟩
def base70_34 : Nat := baseWord 70 34
theorem init70_34 : initialOK (boxAt 70 34) (cachedGrid 70 34) base70_34 = true ∧
    basicTree 70 34 base70_34 = true := by
  have h : (initialOK (boxAt 70 34) (cachedGrid 70 34) base70_34 &&
      basicTree 70 34 base70_34) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_34 : Prepared 70 34 := Or.inr ⟨base70_34,init70_34⟩
def base70_35 : Nat := baseWord 70 35
theorem init70_35 : initialOK (boxAt 70 35) (cachedGrid 70 35) base70_35 = true ∧
    basicTree 70 35 base70_35 = true := by
  have h : (initialOK (boxAt 70 35) (cachedGrid 70 35) base70_35 &&
      basicTree 70 35 base70_35) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_35 : Prepared 70 35 := Or.inr ⟨base70_35,init70_35⟩
def base70_36 : Nat := baseWord 70 36
theorem init70_36 : initialOK (boxAt 70 36) (cachedGrid 70 36) base70_36 = true ∧
    basicTree 70 36 base70_36 = true := by
  have h : (initialOK (boxAt 70 36) (cachedGrid 70 36) base70_36 &&
      basicTree 70 36 base70_36) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_36 : Prepared 70 36 := Or.inr ⟨base70_36,init70_36⟩
def base70_37 : Nat := baseWord 70 37
theorem init70_37 : initialOK (boxAt 70 37) (cachedGrid 70 37) base70_37 = true ∧
    basicTree 70 37 base70_37 = true := by
  have h : (initialOK (boxAt 70 37) (cachedGrid 70 37) base70_37 &&
      basicTree 70 37 base70_37) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_37 : Prepared 70 37 := Or.inr ⟨base70_37,init70_37⟩
def base70_38 : Nat := baseWord 70 38
theorem init70_38 : initialOK (boxAt 70 38) (cachedGrid 70 38) base70_38 = true ∧
    basicTree 70 38 base70_38 = true := by
  have h : (initialOK (boxAt 70 38) (cachedGrid 70 38) base70_38 &&
      basicTree 70 38 base70_38) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_38 : Prepared 70 38 := Or.inr ⟨base70_38,init70_38⟩
def base70_39 : Nat := baseWord 70 39
theorem init70_39 : initialOK (boxAt 70 39) (cachedGrid 70 39) base70_39 = true ∧
    basicTree 70 39 base70_39 = true := by
  have h : (initialOK (boxAt 70 39) (cachedGrid 70 39) base70_39 &&
      basicTree 70 39 base70_39) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_39 : Prepared 70 39 := Or.inr ⟨base70_39,init70_39⟩
def base70_40 : Nat := baseWord 70 40
theorem init70_40 : initialOK (boxAt 70 40) (cachedGrid 70 40) base70_40 = true ∧
    basicTree 70 40 base70_40 = true := by
  have h : (initialOK (boxAt 70 40) (cachedGrid 70 40) base70_40 &&
      basicTree 70 40 base70_40) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_40 : Prepared 70 40 := Or.inr ⟨base70_40,init70_40⟩
def base70_41 : Nat := baseWord 70 41
theorem init70_41 : initialOK (boxAt 70 41) (cachedGrid 70 41) base70_41 = true ∧
    basicTree 70 41 base70_41 = true := by
  have h : (initialOK (boxAt 70 41) (cachedGrid 70 41) base70_41 &&
      basicTree 70 41 base70_41) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_41 : Prepared 70 41 := Or.inr ⟨base70_41,init70_41⟩
def base70_42 : Nat := baseWord 70 42
theorem init70_42 : initialOK (boxAt 70 42) (cachedGrid 70 42) base70_42 = true ∧
    basicTree 70 42 base70_42 = true := by
  have h : (initialOK (boxAt 70 42) (cachedGrid 70 42) base70_42 &&
      basicTree 70 42 base70_42) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_42 : Prepared 70 42 := Or.inr ⟨base70_42,init70_42⟩
def base70_43 : Nat := baseWord 70 43
theorem init70_43 : initialOK (boxAt 70 43) (cachedGrid 70 43) base70_43 = true ∧
    basicTree 70 43 base70_43 = true := by
  have h : (initialOK (boxAt 70 43) (cachedGrid 70 43) base70_43 &&
      basicTree 70 43 base70_43) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_43 : Prepared 70 43 := Or.inr ⟨base70_43,init70_43⟩
def base70_44 : Nat := baseWord 70 44
theorem init70_44 : initialOK (boxAt 70 44) (cachedGrid 70 44) base70_44 = true ∧
    basicTree 70 44 base70_44 = true := by
  have h : (initialOK (boxAt 70 44) (cachedGrid 70 44) base70_44 &&
      basicTree 70 44 base70_44) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_44 : Prepared 70 44 := Or.inr ⟨base70_44,init70_44⟩
def base70_45 : Nat := baseWord 70 45
theorem init70_45 : initialOK (boxAt 70 45) (cachedGrid 70 45) base70_45 = true ∧
    basicTree 70 45 base70_45 = true := by
  have h : (initialOK (boxAt 70 45) (cachedGrid 70 45) base70_45 &&
      basicTree 70 45 base70_45) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_45 : Prepared 70 45 := Or.inr ⟨base70_45,init70_45⟩
def base70_46 : Nat := baseWord 70 46
theorem init70_46 : initialOK (boxAt 70 46) (cachedGrid 70 46) base70_46 = true ∧
    basicTree 70 46 base70_46 = true := by
  have h : (initialOK (boxAt 70 46) (cachedGrid 70 46) base70_46 &&
      basicTree 70 46 base70_46) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_46 : Prepared 70 46 := Or.inr ⟨base70_46,init70_46⟩
def base70_47 : Nat := baseWord 70 47
theorem init70_47 : initialOK (boxAt 70 47) (cachedGrid 70 47) base70_47 = true ∧
    basicTree 70 47 base70_47 = true := by
  have h : (initialOK (boxAt 70 47) (cachedGrid 70 47) base70_47 &&
      basicTree 70 47 base70_47) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_47 : Prepared 70 47 := Or.inr ⟨base70_47,init70_47⟩

end Stage8Universal.D512
