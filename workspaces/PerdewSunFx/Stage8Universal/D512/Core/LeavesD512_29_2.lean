import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base29_32 : Nat := baseWord 29 32
theorem init29_32 : initialOK (boxAt 29 32) (cachedGrid 29 32) base29_32 = true ∧
    basicTree 29 32 base29_32 = true := by
  have h : (initialOK (boxAt 29 32) (cachedGrid 29 32) base29_32 &&
      basicTree 29 32 base29_32) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_32 : Prepared 29 32 := Or.inr ⟨base29_32,init29_32⟩
def base29_33 : Nat := baseWord 29 33
theorem init29_33 : initialOK (boxAt 29 33) (cachedGrid 29 33) base29_33 = true ∧
    basicTree 29 33 base29_33 = true := by
  have h : (initialOK (boxAt 29 33) (cachedGrid 29 33) base29_33 &&
      basicTree 29 33 base29_33) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_33 : Prepared 29 33 := Or.inr ⟨base29_33,init29_33⟩
def base29_34 : Nat := baseWord 29 34
theorem init29_34 : initialOK (boxAt 29 34) (cachedGrid 29 34) base29_34 = true ∧
    basicTree 29 34 base29_34 = true := by
  have h : (initialOK (boxAt 29 34) (cachedGrid 29 34) base29_34 &&
      basicTree 29 34 base29_34) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_34 : Prepared 29 34 := Or.inr ⟨base29_34,init29_34⟩
def base29_35 : Nat := baseWord 29 35
theorem init29_35 : initialOK (boxAt 29 35) (cachedGrid 29 35) base29_35 = true ∧
    basicTree 29 35 base29_35 = true := by
  have h : (initialOK (boxAt 29 35) (cachedGrid 29 35) base29_35 &&
      basicTree 29 35 base29_35) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_35 : Prepared 29 35 := Or.inr ⟨base29_35,init29_35⟩
def base29_36 : Nat := baseWord 29 36
theorem init29_36 : initialOK (boxAt 29 36) (cachedGrid 29 36) base29_36 = true ∧
    basicTree 29 36 base29_36 = true := by
  have h : (initialOK (boxAt 29 36) (cachedGrid 29 36) base29_36 &&
      basicTree 29 36 base29_36) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_36 : Prepared 29 36 := Or.inr ⟨base29_36,init29_36⟩
def base29_37 : Nat := baseWord 29 37
theorem init29_37 : initialOK (boxAt 29 37) (cachedGrid 29 37) base29_37 = true ∧
    basicTree 29 37 base29_37 = true := by
  have h : (initialOK (boxAt 29 37) (cachedGrid 29 37) base29_37 &&
      basicTree 29 37 base29_37) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_37 : Prepared 29 37 := Or.inr ⟨base29_37,init29_37⟩
def base29_38 : Nat := baseWord 29 38
theorem init29_38 : initialOK (boxAt 29 38) (cachedGrid 29 38) base29_38 = true ∧
    basicTree 29 38 base29_38 = true := by
  have h : (initialOK (boxAt 29 38) (cachedGrid 29 38) base29_38 &&
      basicTree 29 38 base29_38) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_38 : Prepared 29 38 := Or.inr ⟨base29_38,init29_38⟩
def base29_39 : Nat := baseWord 29 39
theorem init29_39 : initialOK (boxAt 29 39) (cachedGrid 29 39) base29_39 = true ∧
    basicTree 29 39 base29_39 = true := by
  have h : (initialOK (boxAt 29 39) (cachedGrid 29 39) base29_39 &&
      basicTree 29 39 base29_39) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_39 : Prepared 29 39 := Or.inr ⟨base29_39,init29_39⟩
def base29_40 : Nat := baseWord 29 40
theorem init29_40 : initialOK (boxAt 29 40) (cachedGrid 29 40) base29_40 = true ∧
    basicTree 29 40 base29_40 = true := by
  have h : (initialOK (boxAt 29 40) (cachedGrid 29 40) base29_40 &&
      basicTree 29 40 base29_40) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_40 : Prepared 29 40 := Or.inr ⟨base29_40,init29_40⟩
def base29_41 : Nat := baseWord 29 41
theorem init29_41 : initialOK (boxAt 29 41) (cachedGrid 29 41) base29_41 = true ∧
    basicTree 29 41 base29_41 = true := by
  have h : (initialOK (boxAt 29 41) (cachedGrid 29 41) base29_41 &&
      basicTree 29 41 base29_41) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_41 : Prepared 29 41 := Or.inr ⟨base29_41,init29_41⟩
def base29_42 : Nat := baseWord 29 42
theorem init29_42 : initialOK (boxAt 29 42) (cachedGrid 29 42) base29_42 = true ∧
    basicTree 29 42 base29_42 = true := by
  have h : (initialOK (boxAt 29 42) (cachedGrid 29 42) base29_42 &&
      basicTree 29 42 base29_42) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_42 : Prepared 29 42 := Or.inr ⟨base29_42,init29_42⟩
def base29_43 : Nat := baseWord 29 43
theorem init29_43 : initialOK (boxAt 29 43) (cachedGrid 29 43) base29_43 = true ∧
    basicTree 29 43 base29_43 = true := by
  have h : (initialOK (boxAt 29 43) (cachedGrid 29 43) base29_43 &&
      basicTree 29 43 base29_43) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_43 : Prepared 29 43 := Or.inr ⟨base29_43,init29_43⟩
def base29_44 : Nat := baseWord 29 44
theorem init29_44 : initialOK (boxAt 29 44) (cachedGrid 29 44) base29_44 = true ∧
    basicTree 29 44 base29_44 = true := by
  have h : (initialOK (boxAt 29 44) (cachedGrid 29 44) base29_44 &&
      basicTree 29 44 base29_44) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_44 : Prepared 29 44 := Or.inr ⟨base29_44,init29_44⟩
def base29_45 : Nat := baseWord 29 45
theorem init29_45 : initialOK (boxAt 29 45) (cachedGrid 29 45) base29_45 = true ∧
    basicTree 29 45 base29_45 = true := by
  have h : (initialOK (boxAt 29 45) (cachedGrid 29 45) base29_45 &&
      basicTree 29 45 base29_45) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_45 : Prepared 29 45 := Or.inr ⟨base29_45,init29_45⟩
def base29_46 : Nat := baseWord 29 46
theorem init29_46 : initialOK (boxAt 29 46) (cachedGrid 29 46) base29_46 = true ∧
    basicTree 29 46 base29_46 = true := by
  have h : (initialOK (boxAt 29 46) (cachedGrid 29 46) base29_46 &&
      basicTree 29 46 base29_46) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_46 : Prepared 29 46 := Or.inr ⟨base29_46,init29_46⟩
def base29_47 : Nat := baseWord 29 47
theorem init29_47 : initialOK (boxAt 29 47) (cachedGrid 29 47) base29_47 = true ∧
    basicTree 29 47 base29_47 = true := by
  have h : (initialOK (boxAt 29 47) (cachedGrid 29 47) base29_47 &&
      basicTree 29 47 base29_47) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_47 : Prepared 29 47 := Or.inr ⟨base29_47,init29_47⟩

end Stage8Universal.D512
