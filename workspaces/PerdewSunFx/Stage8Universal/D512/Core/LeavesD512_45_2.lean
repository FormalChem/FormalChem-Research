import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base45_32 : Nat := baseWord 45 32
theorem init45_32 : initialOK (boxAt 45 32) (cachedGrid 45 32) base45_32 = true ∧
    basicTree 45 32 base45_32 = true := by
  have h : (initialOK (boxAt 45 32) (cachedGrid 45 32) base45_32 &&
      basicTree 45 32 base45_32) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_32 : Prepared 45 32 := Or.inr ⟨base45_32,init45_32⟩
def base45_33 : Nat := baseWord 45 33
theorem init45_33 : initialOK (boxAt 45 33) (cachedGrid 45 33) base45_33 = true ∧
    basicTree 45 33 base45_33 = true := by
  have h : (initialOK (boxAt 45 33) (cachedGrid 45 33) base45_33 &&
      basicTree 45 33 base45_33) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_33 : Prepared 45 33 := Or.inr ⟨base45_33,init45_33⟩
def base45_34 : Nat := baseWord 45 34
theorem init45_34 : initialOK (boxAt 45 34) (cachedGrid 45 34) base45_34 = true ∧
    basicTree 45 34 base45_34 = true := by
  have h : (initialOK (boxAt 45 34) (cachedGrid 45 34) base45_34 &&
      basicTree 45 34 base45_34) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_34 : Prepared 45 34 := Or.inr ⟨base45_34,init45_34⟩
def base45_35 : Nat := baseWord 45 35
theorem init45_35 : initialOK (boxAt 45 35) (cachedGrid 45 35) base45_35 = true ∧
    basicTree 45 35 base45_35 = true := by
  have h : (initialOK (boxAt 45 35) (cachedGrid 45 35) base45_35 &&
      basicTree 45 35 base45_35) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_35 : Prepared 45 35 := Or.inr ⟨base45_35,init45_35⟩
def base45_36 : Nat := baseWord 45 36
theorem init45_36 : initialOK (boxAt 45 36) (cachedGrid 45 36) base45_36 = true ∧
    basicTree 45 36 base45_36 = true := by
  have h : (initialOK (boxAt 45 36) (cachedGrid 45 36) base45_36 &&
      basicTree 45 36 base45_36) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_36 : Prepared 45 36 := Or.inr ⟨base45_36,init45_36⟩
def base45_37 : Nat := baseWord 45 37
theorem init45_37 : initialOK (boxAt 45 37) (cachedGrid 45 37) base45_37 = true ∧
    basicTree 45 37 base45_37 = true := by
  have h : (initialOK (boxAt 45 37) (cachedGrid 45 37) base45_37 &&
      basicTree 45 37 base45_37) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_37 : Prepared 45 37 := Or.inr ⟨base45_37,init45_37⟩
def base45_38 : Nat := baseWord 45 38
theorem init45_38 : initialOK (boxAt 45 38) (cachedGrid 45 38) base45_38 = true ∧
    basicTree 45 38 base45_38 = true := by
  have h : (initialOK (boxAt 45 38) (cachedGrid 45 38) base45_38 &&
      basicTree 45 38 base45_38) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_38 : Prepared 45 38 := Or.inr ⟨base45_38,init45_38⟩
def base45_39 : Nat := baseWord 45 39
theorem init45_39 : initialOK (boxAt 45 39) (cachedGrid 45 39) base45_39 = true ∧
    basicTree 45 39 base45_39 = true := by
  have h : (initialOK (boxAt 45 39) (cachedGrid 45 39) base45_39 &&
      basicTree 45 39 base45_39) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_39 : Prepared 45 39 := Or.inr ⟨base45_39,init45_39⟩
def base45_40 : Nat := baseWord 45 40
theorem init45_40 : initialOK (boxAt 45 40) (cachedGrid 45 40) base45_40 = true ∧
    basicTree 45 40 base45_40 = true := by
  have h : (initialOK (boxAt 45 40) (cachedGrid 45 40) base45_40 &&
      basicTree 45 40 base45_40) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_40 : Prepared 45 40 := Or.inr ⟨base45_40,init45_40⟩
def base45_41 : Nat := baseWord 45 41
theorem init45_41 : initialOK (boxAt 45 41) (cachedGrid 45 41) base45_41 = true ∧
    basicTree 45 41 base45_41 = true := by
  have h : (initialOK (boxAt 45 41) (cachedGrid 45 41) base45_41 &&
      basicTree 45 41 base45_41) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_41 : Prepared 45 41 := Or.inr ⟨base45_41,init45_41⟩
def base45_42 : Nat := baseWord 45 42
theorem init45_42 : initialOK (boxAt 45 42) (cachedGrid 45 42) base45_42 = true ∧
    basicTree 45 42 base45_42 = true := by
  have h : (initialOK (boxAt 45 42) (cachedGrid 45 42) base45_42 &&
      basicTree 45 42 base45_42) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_42 : Prepared 45 42 := Or.inr ⟨base45_42,init45_42⟩
def base45_43 : Nat := baseWord 45 43
theorem init45_43 : initialOK (boxAt 45 43) (cachedGrid 45 43) base45_43 = true ∧
    basicTree 45 43 base45_43 = true := by
  have h : (initialOK (boxAt 45 43) (cachedGrid 45 43) base45_43 &&
      basicTree 45 43 base45_43) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_43 : Prepared 45 43 := Or.inr ⟨base45_43,init45_43⟩
def base45_44 : Nat := baseWord 45 44
theorem init45_44 : initialOK (boxAt 45 44) (cachedGrid 45 44) base45_44 = true ∧
    basicTree 45 44 base45_44 = true := by
  have h : (initialOK (boxAt 45 44) (cachedGrid 45 44) base45_44 &&
      basicTree 45 44 base45_44) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_44 : Prepared 45 44 := Or.inr ⟨base45_44,init45_44⟩
def base45_45 : Nat := baseWord 45 45
theorem init45_45 : initialOK (boxAt 45 45) (cachedGrid 45 45) base45_45 = true ∧
    basicTree 45 45 base45_45 = true := by
  have h : (initialOK (boxAt 45 45) (cachedGrid 45 45) base45_45 &&
      basicTree 45 45 base45_45) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_45 : Prepared 45 45 := Or.inr ⟨base45_45,init45_45⟩
def base45_46 : Nat := baseWord 45 46
theorem init45_46 : initialOK (boxAt 45 46) (cachedGrid 45 46) base45_46 = true ∧
    basicTree 45 46 base45_46 = true := by
  have h : (initialOK (boxAt 45 46) (cachedGrid 45 46) base45_46 &&
      basicTree 45 46 base45_46) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_46 : Prepared 45 46 := Or.inr ⟨base45_46,init45_46⟩
def base45_47 : Nat := baseWord 45 47
theorem init45_47 : initialOK (boxAt 45 47) (cachedGrid 45 47) base45_47 = true ∧
    basicTree 45 47 base45_47 = true := by
  have h : (initialOK (boxAt 45 47) (cachedGrid 45 47) base45_47 &&
      basicTree 45 47 base45_47) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_47 : Prepared 45 47 := Or.inr ⟨base45_47,init45_47⟩

end Stage8Universal.D512
