import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base14_32 : Nat := baseWord 14 32
theorem init14_32 : initialOK (boxAt 14 32) (cachedGrid 14 32) base14_32 = true ∧
    basicTree 14 32 base14_32 = true := by
  have h : (initialOK (boxAt 14 32) (cachedGrid 14 32) base14_32 &&
      basicTree 14 32 base14_32) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_32 : Prepared 14 32 := Or.inr ⟨base14_32,init14_32⟩
def base14_33 : Nat := baseWord 14 33
theorem init14_33 : initialOK (boxAt 14 33) (cachedGrid 14 33) base14_33 = true ∧
    basicTree 14 33 base14_33 = true := by
  have h : (initialOK (boxAt 14 33) (cachedGrid 14 33) base14_33 &&
      basicTree 14 33 base14_33) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_33 : Prepared 14 33 := Or.inr ⟨base14_33,init14_33⟩
def base14_34 : Nat := baseWord 14 34
theorem init14_34 : initialOK (boxAt 14 34) (cachedGrid 14 34) base14_34 = true ∧
    basicTree 14 34 base14_34 = true := by
  have h : (initialOK (boxAt 14 34) (cachedGrid 14 34) base14_34 &&
      basicTree 14 34 base14_34) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_34 : Prepared 14 34 := Or.inr ⟨base14_34,init14_34⟩
def base14_35 : Nat := baseWord 14 35
theorem init14_35 : initialOK (boxAt 14 35) (cachedGrid 14 35) base14_35 = true ∧
    basicTree 14 35 base14_35 = true := by
  have h : (initialOK (boxAt 14 35) (cachedGrid 14 35) base14_35 &&
      basicTree 14 35 base14_35) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_35 : Prepared 14 35 := Or.inr ⟨base14_35,init14_35⟩
def base14_36 : Nat := baseWord 14 36
theorem init14_36 : initialOK (boxAt 14 36) (cachedGrid 14 36) base14_36 = true ∧
    basicTree 14 36 base14_36 = true := by
  have h : (initialOK (boxAt 14 36) (cachedGrid 14 36) base14_36 &&
      basicTree 14 36 base14_36) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_36 : Prepared 14 36 := Or.inr ⟨base14_36,init14_36⟩
def base14_37 : Nat := baseWord 14 37
theorem init14_37 : initialOK (boxAt 14 37) (cachedGrid 14 37) base14_37 = true ∧
    basicTree 14 37 base14_37 = true := by
  have h : (initialOK (boxAt 14 37) (cachedGrid 14 37) base14_37 &&
      basicTree 14 37 base14_37) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_37 : Prepared 14 37 := Or.inr ⟨base14_37,init14_37⟩
def base14_38 : Nat := baseWord 14 38
theorem init14_38 : initialOK (boxAt 14 38) (cachedGrid 14 38) base14_38 = true ∧
    basicTree 14 38 base14_38 = true := by
  have h : (initialOK (boxAt 14 38) (cachedGrid 14 38) base14_38 &&
      basicTree 14 38 base14_38) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_38 : Prepared 14 38 := Or.inr ⟨base14_38,init14_38⟩
def base14_39 : Nat := baseWord 14 39
theorem init14_39 : initialOK (boxAt 14 39) (cachedGrid 14 39) base14_39 = true ∧
    basicTree 14 39 base14_39 = true := by
  have h : (initialOK (boxAt 14 39) (cachedGrid 14 39) base14_39 &&
      basicTree 14 39 base14_39) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_39 : Prepared 14 39 := Or.inr ⟨base14_39,init14_39⟩
def base14_40 : Nat := baseWord 14 40
theorem init14_40 : initialOK (boxAt 14 40) (cachedGrid 14 40) base14_40 = true ∧
    basicTree 14 40 base14_40 = true := by
  have h : (initialOK (boxAt 14 40) (cachedGrid 14 40) base14_40 &&
      basicTree 14 40 base14_40) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_40 : Prepared 14 40 := Or.inr ⟨base14_40,init14_40⟩
def base14_41 : Nat := baseWord 14 41
theorem init14_41 : initialOK (boxAt 14 41) (cachedGrid 14 41) base14_41 = true ∧
    basicTree 14 41 base14_41 = true := by
  have h : (initialOK (boxAt 14 41) (cachedGrid 14 41) base14_41 &&
      basicTree 14 41 base14_41) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_41 : Prepared 14 41 := Or.inr ⟨base14_41,init14_41⟩
def base14_42 : Nat := baseWord 14 42
theorem init14_42 : initialOK (boxAt 14 42) (cachedGrid 14 42) base14_42 = true ∧
    basicTree 14 42 base14_42 = true := by
  have h : (initialOK (boxAt 14 42) (cachedGrid 14 42) base14_42 &&
      basicTree 14 42 base14_42) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_42 : Prepared 14 42 := Or.inr ⟨base14_42,init14_42⟩
def base14_43 : Nat := baseWord 14 43
theorem init14_43 : initialOK (boxAt 14 43) (cachedGrid 14 43) base14_43 = true ∧
    basicTree 14 43 base14_43 = true := by
  have h : (initialOK (boxAt 14 43) (cachedGrid 14 43) base14_43 &&
      basicTree 14 43 base14_43) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_43 : Prepared 14 43 := Or.inr ⟨base14_43,init14_43⟩
def base14_44 : Nat := baseWord 14 44
theorem init14_44 : initialOK (boxAt 14 44) (cachedGrid 14 44) base14_44 = true ∧
    basicTree 14 44 base14_44 = true := by
  have h : (initialOK (boxAt 14 44) (cachedGrid 14 44) base14_44 &&
      basicTree 14 44 base14_44) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_44 : Prepared 14 44 := Or.inr ⟨base14_44,init14_44⟩
def base14_45 : Nat := baseWord 14 45
theorem init14_45 : initialOK (boxAt 14 45) (cachedGrid 14 45) base14_45 = true ∧
    basicTree 14 45 base14_45 = true := by
  have h : (initialOK (boxAt 14 45) (cachedGrid 14 45) base14_45 &&
      basicTree 14 45 base14_45) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_45 : Prepared 14 45 := Or.inr ⟨base14_45,init14_45⟩
def base14_46 : Nat := baseWord 14 46
theorem init14_46 : initialOK (boxAt 14 46) (cachedGrid 14 46) base14_46 = true ∧
    basicTree 14 46 base14_46 = true := by
  have h : (initialOK (boxAt 14 46) (cachedGrid 14 46) base14_46 &&
      basicTree 14 46 base14_46) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_46 : Prepared 14 46 := Or.inr ⟨base14_46,init14_46⟩
def base14_47 : Nat := baseWord 14 47
theorem init14_47 : initialOK (boxAt 14 47) (cachedGrid 14 47) base14_47 = true ∧
    basicTree 14 47 base14_47 = true := by
  have h : (initialOK (boxAt 14 47) (cachedGrid 14 47) base14_47 &&
      basicTree 14 47 base14_47) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_47 : Prepared 14 47 := Or.inr ⟨base14_47,init14_47⟩

end Stage8Universal.D512
