import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base35_32 : Nat := baseWord 35 32
theorem init35_32 : initialOK (boxAt 35 32) (cachedGrid 35 32) base35_32 = true ∧
    basicTree 35 32 base35_32 = true := by
  have h : (initialOK (boxAt 35 32) (cachedGrid 35 32) base35_32 &&
      basicTree 35 32 base35_32) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_32 : Prepared 35 32 := Or.inr ⟨base35_32,init35_32⟩
def base35_33 : Nat := baseWord 35 33
theorem init35_33 : initialOK (boxAt 35 33) (cachedGrid 35 33) base35_33 = true ∧
    basicTree 35 33 base35_33 = true := by
  have h : (initialOK (boxAt 35 33) (cachedGrid 35 33) base35_33 &&
      basicTree 35 33 base35_33) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_33 : Prepared 35 33 := Or.inr ⟨base35_33,init35_33⟩
def base35_34 : Nat := baseWord 35 34
theorem init35_34 : initialOK (boxAt 35 34) (cachedGrid 35 34) base35_34 = true ∧
    basicTree 35 34 base35_34 = true := by
  have h : (initialOK (boxAt 35 34) (cachedGrid 35 34) base35_34 &&
      basicTree 35 34 base35_34) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_34 : Prepared 35 34 := Or.inr ⟨base35_34,init35_34⟩
def base35_35 : Nat := baseWord 35 35
theorem init35_35 : initialOK (boxAt 35 35) (cachedGrid 35 35) base35_35 = true ∧
    basicTree 35 35 base35_35 = true := by
  have h : (initialOK (boxAt 35 35) (cachedGrid 35 35) base35_35 &&
      basicTree 35 35 base35_35) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_35 : Prepared 35 35 := Or.inr ⟨base35_35,init35_35⟩
def base35_36 : Nat := baseWord 35 36
theorem init35_36 : initialOK (boxAt 35 36) (cachedGrid 35 36) base35_36 = true ∧
    basicTree 35 36 base35_36 = true := by
  have h : (initialOK (boxAt 35 36) (cachedGrid 35 36) base35_36 &&
      basicTree 35 36 base35_36) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_36 : Prepared 35 36 := Or.inr ⟨base35_36,init35_36⟩
def base35_37 : Nat := baseWord 35 37
theorem init35_37 : initialOK (boxAt 35 37) (cachedGrid 35 37) base35_37 = true ∧
    basicTree 35 37 base35_37 = true := by
  have h : (initialOK (boxAt 35 37) (cachedGrid 35 37) base35_37 &&
      basicTree 35 37 base35_37) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_37 : Prepared 35 37 := Or.inr ⟨base35_37,init35_37⟩
def base35_38 : Nat := baseWord 35 38
theorem init35_38 : initialOK (boxAt 35 38) (cachedGrid 35 38) base35_38 = true ∧
    basicTree 35 38 base35_38 = true := by
  have h : (initialOK (boxAt 35 38) (cachedGrid 35 38) base35_38 &&
      basicTree 35 38 base35_38) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_38 : Prepared 35 38 := Or.inr ⟨base35_38,init35_38⟩
def base35_39 : Nat := baseWord 35 39
theorem init35_39 : initialOK (boxAt 35 39) (cachedGrid 35 39) base35_39 = true ∧
    basicTree 35 39 base35_39 = true := by
  have h : (initialOK (boxAt 35 39) (cachedGrid 35 39) base35_39 &&
      basicTree 35 39 base35_39) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_39 : Prepared 35 39 := Or.inr ⟨base35_39,init35_39⟩
def base35_40 : Nat := baseWord 35 40
theorem init35_40 : initialOK (boxAt 35 40) (cachedGrid 35 40) base35_40 = true ∧
    basicTree 35 40 base35_40 = true := by
  have h : (initialOK (boxAt 35 40) (cachedGrid 35 40) base35_40 &&
      basicTree 35 40 base35_40) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_40 : Prepared 35 40 := Or.inr ⟨base35_40,init35_40⟩
def base35_41 : Nat := baseWord 35 41
theorem init35_41 : initialOK (boxAt 35 41) (cachedGrid 35 41) base35_41 = true ∧
    basicTree 35 41 base35_41 = true := by
  have h : (initialOK (boxAt 35 41) (cachedGrid 35 41) base35_41 &&
      basicTree 35 41 base35_41) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_41 : Prepared 35 41 := Or.inr ⟨base35_41,init35_41⟩
def base35_42 : Nat := baseWord 35 42
theorem init35_42 : initialOK (boxAt 35 42) (cachedGrid 35 42) base35_42 = true ∧
    basicTree 35 42 base35_42 = true := by
  have h : (initialOK (boxAt 35 42) (cachedGrid 35 42) base35_42 &&
      basicTree 35 42 base35_42) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_42 : Prepared 35 42 := Or.inr ⟨base35_42,init35_42⟩
def base35_43 : Nat := baseWord 35 43
theorem init35_43 : initialOK (boxAt 35 43) (cachedGrid 35 43) base35_43 = true ∧
    basicTree 35 43 base35_43 = true := by
  have h : (initialOK (boxAt 35 43) (cachedGrid 35 43) base35_43 &&
      basicTree 35 43 base35_43) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_43 : Prepared 35 43 := Or.inr ⟨base35_43,init35_43⟩
def base35_44 : Nat := baseWord 35 44
theorem init35_44 : initialOK (boxAt 35 44) (cachedGrid 35 44) base35_44 = true ∧
    basicTree 35 44 base35_44 = true := by
  have h : (initialOK (boxAt 35 44) (cachedGrid 35 44) base35_44 &&
      basicTree 35 44 base35_44) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_44 : Prepared 35 44 := Or.inr ⟨base35_44,init35_44⟩
def base35_45 : Nat := baseWord 35 45
theorem init35_45 : initialOK (boxAt 35 45) (cachedGrid 35 45) base35_45 = true ∧
    basicTree 35 45 base35_45 = true := by
  have h : (initialOK (boxAt 35 45) (cachedGrid 35 45) base35_45 &&
      basicTree 35 45 base35_45) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_45 : Prepared 35 45 := Or.inr ⟨base35_45,init35_45⟩
def base35_46 : Nat := baseWord 35 46
theorem init35_46 : initialOK (boxAt 35 46) (cachedGrid 35 46) base35_46 = true ∧
    basicTree 35 46 base35_46 = true := by
  have h : (initialOK (boxAt 35 46) (cachedGrid 35 46) base35_46 &&
      basicTree 35 46 base35_46) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_46 : Prepared 35 46 := Or.inr ⟨base35_46,init35_46⟩
def base35_47 : Nat := baseWord 35 47
theorem init35_47 : initialOK (boxAt 35 47) (cachedGrid 35 47) base35_47 = true ∧
    basicTree 35 47 base35_47 = true := by
  have h : (initialOK (boxAt 35 47) (cachedGrid 35 47) base35_47 &&
      basicTree 35 47 base35_47) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_47 : Prepared 35 47 := Or.inr ⟨base35_47,init35_47⟩

end Stage8Universal.D512
