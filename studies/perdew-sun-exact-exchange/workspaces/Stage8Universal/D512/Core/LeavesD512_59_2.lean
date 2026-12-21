import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base59_32 : Nat := baseWord 59 32
theorem init59_32 : initialOK (boxAt 59 32) (cachedGrid 59 32) base59_32 = true ∧
    basicTree 59 32 base59_32 = true := by
  have h : (initialOK (boxAt 59 32) (cachedGrid 59 32) base59_32 &&
      basicTree 59 32 base59_32) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_32 : Prepared 59 32 := Or.inr ⟨base59_32,init59_32⟩
def base59_33 : Nat := baseWord 59 33
theorem init59_33 : initialOK (boxAt 59 33) (cachedGrid 59 33) base59_33 = true ∧
    basicTree 59 33 base59_33 = true := by
  have h : (initialOK (boxAt 59 33) (cachedGrid 59 33) base59_33 &&
      basicTree 59 33 base59_33) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_33 : Prepared 59 33 := Or.inr ⟨base59_33,init59_33⟩
def base59_34 : Nat := baseWord 59 34
theorem init59_34 : initialOK (boxAt 59 34) (cachedGrid 59 34) base59_34 = true ∧
    basicTree 59 34 base59_34 = true := by
  have h : (initialOK (boxAt 59 34) (cachedGrid 59 34) base59_34 &&
      basicTree 59 34 base59_34) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_34 : Prepared 59 34 := Or.inr ⟨base59_34,init59_34⟩
def base59_35 : Nat := baseWord 59 35
theorem init59_35 : initialOK (boxAt 59 35) (cachedGrid 59 35) base59_35 = true ∧
    basicTree 59 35 base59_35 = true := by
  have h : (initialOK (boxAt 59 35) (cachedGrid 59 35) base59_35 &&
      basicTree 59 35 base59_35) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_35 : Prepared 59 35 := Or.inr ⟨base59_35,init59_35⟩
def base59_36 : Nat := baseWord 59 36
theorem init59_36 : initialOK (boxAt 59 36) (cachedGrid 59 36) base59_36 = true ∧
    basicTree 59 36 base59_36 = true := by
  have h : (initialOK (boxAt 59 36) (cachedGrid 59 36) base59_36 &&
      basicTree 59 36 base59_36) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_36 : Prepared 59 36 := Or.inr ⟨base59_36,init59_36⟩
def base59_37 : Nat := baseWord 59 37
theorem init59_37 : initialOK (boxAt 59 37) (cachedGrid 59 37) base59_37 = true ∧
    basicTree 59 37 base59_37 = true := by
  have h : (initialOK (boxAt 59 37) (cachedGrid 59 37) base59_37 &&
      basicTree 59 37 base59_37) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_37 : Prepared 59 37 := Or.inr ⟨base59_37,init59_37⟩
def base59_38 : Nat := baseWord 59 38
theorem init59_38 : initialOK (boxAt 59 38) (cachedGrid 59 38) base59_38 = true ∧
    basicTree 59 38 base59_38 = true := by
  have h : (initialOK (boxAt 59 38) (cachedGrid 59 38) base59_38 &&
      basicTree 59 38 base59_38) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_38 : Prepared 59 38 := Or.inr ⟨base59_38,init59_38⟩
def base59_39 : Nat := baseWord 59 39
theorem init59_39 : initialOK (boxAt 59 39) (cachedGrid 59 39) base59_39 = true ∧
    basicTree 59 39 base59_39 = true := by
  have h : (initialOK (boxAt 59 39) (cachedGrid 59 39) base59_39 &&
      basicTree 59 39 base59_39) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_39 : Prepared 59 39 := Or.inr ⟨base59_39,init59_39⟩
def base59_40 : Nat := baseWord 59 40
theorem init59_40 : initialOK (boxAt 59 40) (cachedGrid 59 40) base59_40 = true ∧
    basicTree 59 40 base59_40 = true := by
  have h : (initialOK (boxAt 59 40) (cachedGrid 59 40) base59_40 &&
      basicTree 59 40 base59_40) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_40 : Prepared 59 40 := Or.inr ⟨base59_40,init59_40⟩
def base59_41 : Nat := baseWord 59 41
theorem init59_41 : initialOK (boxAt 59 41) (cachedGrid 59 41) base59_41 = true ∧
    basicTree 59 41 base59_41 = true := by
  have h : (initialOK (boxAt 59 41) (cachedGrid 59 41) base59_41 &&
      basicTree 59 41 base59_41) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_41 : Prepared 59 41 := Or.inr ⟨base59_41,init59_41⟩
def base59_42 : Nat := baseWord 59 42
theorem init59_42 : initialOK (boxAt 59 42) (cachedGrid 59 42) base59_42 = true ∧
    basicTree 59 42 base59_42 = true := by
  have h : (initialOK (boxAt 59 42) (cachedGrid 59 42) base59_42 &&
      basicTree 59 42 base59_42) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_42 : Prepared 59 42 := Or.inr ⟨base59_42,init59_42⟩
def base59_43 : Nat := baseWord 59 43
theorem init59_43 : initialOK (boxAt 59 43) (cachedGrid 59 43) base59_43 = true ∧
    basicTree 59 43 base59_43 = true := by
  have h : (initialOK (boxAt 59 43) (cachedGrid 59 43) base59_43 &&
      basicTree 59 43 base59_43) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_43 : Prepared 59 43 := Or.inr ⟨base59_43,init59_43⟩
def base59_44 : Nat := baseWord 59 44
theorem init59_44 : initialOK (boxAt 59 44) (cachedGrid 59 44) base59_44 = true ∧
    basicTree 59 44 base59_44 = true := by
  have h : (initialOK (boxAt 59 44) (cachedGrid 59 44) base59_44 &&
      basicTree 59 44 base59_44) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_44 : Prepared 59 44 := Or.inr ⟨base59_44,init59_44⟩
def base59_45 : Nat := baseWord 59 45
theorem init59_45 : initialOK (boxAt 59 45) (cachedGrid 59 45) base59_45 = true ∧
    basicTree 59 45 base59_45 = true := by
  have h : (initialOK (boxAt 59 45) (cachedGrid 59 45) base59_45 &&
      basicTree 59 45 base59_45) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_45 : Prepared 59 45 := Or.inr ⟨base59_45,init59_45⟩
def base59_46 : Nat := baseWord 59 46
theorem init59_46 : initialOK (boxAt 59 46) (cachedGrid 59 46) base59_46 = true ∧
    basicTree 59 46 base59_46 = true := by
  have h : (initialOK (boxAt 59 46) (cachedGrid 59 46) base59_46 &&
      basicTree 59 46 base59_46) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_46 : Prepared 59 46 := Or.inr ⟨base59_46,init59_46⟩
def base59_47 : Nat := baseWord 59 47
theorem init59_47 : initialOK (boxAt 59 47) (cachedGrid 59 47) base59_47 = true ∧
    basicTree 59 47 base59_47 = true := by
  have h : (initialOK (boxAt 59 47) (cachedGrid 59 47) base59_47 &&
      basicTree 59 47 base59_47) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_47 : Prepared 59 47 := Or.inr ⟨base59_47,init59_47⟩

end Stage8Universal.D512
