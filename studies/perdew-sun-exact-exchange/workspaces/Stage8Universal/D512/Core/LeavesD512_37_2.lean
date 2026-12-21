import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base37_32 : Nat := baseWord 37 32
theorem init37_32 : initialOK (boxAt 37 32) (cachedGrid 37 32) base37_32 = true ∧
    basicTree 37 32 base37_32 = true := by
  have h : (initialOK (boxAt 37 32) (cachedGrid 37 32) base37_32 &&
      basicTree 37 32 base37_32) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_32 : Prepared 37 32 := Or.inr ⟨base37_32,init37_32⟩
def base37_33 : Nat := baseWord 37 33
theorem init37_33 : initialOK (boxAt 37 33) (cachedGrid 37 33) base37_33 = true ∧
    basicTree 37 33 base37_33 = true := by
  have h : (initialOK (boxAt 37 33) (cachedGrid 37 33) base37_33 &&
      basicTree 37 33 base37_33) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_33 : Prepared 37 33 := Or.inr ⟨base37_33,init37_33⟩
def base37_34 : Nat := baseWord 37 34
theorem init37_34 : initialOK (boxAt 37 34) (cachedGrid 37 34) base37_34 = true ∧
    basicTree 37 34 base37_34 = true := by
  have h : (initialOK (boxAt 37 34) (cachedGrid 37 34) base37_34 &&
      basicTree 37 34 base37_34) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_34 : Prepared 37 34 := Or.inr ⟨base37_34,init37_34⟩
def base37_35 : Nat := baseWord 37 35
theorem init37_35 : initialOK (boxAt 37 35) (cachedGrid 37 35) base37_35 = true ∧
    basicTree 37 35 base37_35 = true := by
  have h : (initialOK (boxAt 37 35) (cachedGrid 37 35) base37_35 &&
      basicTree 37 35 base37_35) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_35 : Prepared 37 35 := Or.inr ⟨base37_35,init37_35⟩
def base37_36 : Nat := baseWord 37 36
theorem init37_36 : initialOK (boxAt 37 36) (cachedGrid 37 36) base37_36 = true ∧
    basicTree 37 36 base37_36 = true := by
  have h : (initialOK (boxAt 37 36) (cachedGrid 37 36) base37_36 &&
      basicTree 37 36 base37_36) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_36 : Prepared 37 36 := Or.inr ⟨base37_36,init37_36⟩
def base37_37 : Nat := baseWord 37 37
theorem init37_37 : initialOK (boxAt 37 37) (cachedGrid 37 37) base37_37 = true ∧
    basicTree 37 37 base37_37 = true := by
  have h : (initialOK (boxAt 37 37) (cachedGrid 37 37) base37_37 &&
      basicTree 37 37 base37_37) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_37 : Prepared 37 37 := Or.inr ⟨base37_37,init37_37⟩
def base37_38 : Nat := baseWord 37 38
theorem init37_38 : initialOK (boxAt 37 38) (cachedGrid 37 38) base37_38 = true ∧
    basicTree 37 38 base37_38 = true := by
  have h : (initialOK (boxAt 37 38) (cachedGrid 37 38) base37_38 &&
      basicTree 37 38 base37_38) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_38 : Prepared 37 38 := Or.inr ⟨base37_38,init37_38⟩
def base37_39 : Nat := baseWord 37 39
theorem init37_39 : initialOK (boxAt 37 39) (cachedGrid 37 39) base37_39 = true ∧
    basicTree 37 39 base37_39 = true := by
  have h : (initialOK (boxAt 37 39) (cachedGrid 37 39) base37_39 &&
      basicTree 37 39 base37_39) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_39 : Prepared 37 39 := Or.inr ⟨base37_39,init37_39⟩
def base37_40 : Nat := baseWord 37 40
theorem init37_40 : initialOK (boxAt 37 40) (cachedGrid 37 40) base37_40 = true ∧
    basicTree 37 40 base37_40 = true := by
  have h : (initialOK (boxAt 37 40) (cachedGrid 37 40) base37_40 &&
      basicTree 37 40 base37_40) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_40 : Prepared 37 40 := Or.inr ⟨base37_40,init37_40⟩
def base37_41 : Nat := baseWord 37 41
theorem init37_41 : initialOK (boxAt 37 41) (cachedGrid 37 41) base37_41 = true ∧
    basicTree 37 41 base37_41 = true := by
  have h : (initialOK (boxAt 37 41) (cachedGrid 37 41) base37_41 &&
      basicTree 37 41 base37_41) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_41 : Prepared 37 41 := Or.inr ⟨base37_41,init37_41⟩
def base37_42 : Nat := baseWord 37 42
theorem init37_42 : initialOK (boxAt 37 42) (cachedGrid 37 42) base37_42 = true ∧
    basicTree 37 42 base37_42 = true := by
  have h : (initialOK (boxAt 37 42) (cachedGrid 37 42) base37_42 &&
      basicTree 37 42 base37_42) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_42 : Prepared 37 42 := Or.inr ⟨base37_42,init37_42⟩
def base37_43 : Nat := baseWord 37 43
theorem init37_43 : initialOK (boxAt 37 43) (cachedGrid 37 43) base37_43 = true ∧
    basicTree 37 43 base37_43 = true := by
  have h : (initialOK (boxAt 37 43) (cachedGrid 37 43) base37_43 &&
      basicTree 37 43 base37_43) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_43 : Prepared 37 43 := Or.inr ⟨base37_43,init37_43⟩
def base37_44 : Nat := baseWord 37 44
theorem init37_44 : initialOK (boxAt 37 44) (cachedGrid 37 44) base37_44 = true ∧
    basicTree 37 44 base37_44 = true := by
  have h : (initialOK (boxAt 37 44) (cachedGrid 37 44) base37_44 &&
      basicTree 37 44 base37_44) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_44 : Prepared 37 44 := Or.inr ⟨base37_44,init37_44⟩
def base37_45 : Nat := baseWord 37 45
theorem init37_45 : initialOK (boxAt 37 45) (cachedGrid 37 45) base37_45 = true ∧
    basicTree 37 45 base37_45 = true := by
  have h : (initialOK (boxAt 37 45) (cachedGrid 37 45) base37_45 &&
      basicTree 37 45 base37_45) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_45 : Prepared 37 45 := Or.inr ⟨base37_45,init37_45⟩
def base37_46 : Nat := baseWord 37 46
theorem init37_46 : initialOK (boxAt 37 46) (cachedGrid 37 46) base37_46 = true ∧
    basicTree 37 46 base37_46 = true := by
  have h : (initialOK (boxAt 37 46) (cachedGrid 37 46) base37_46 &&
      basicTree 37 46 base37_46) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_46 : Prepared 37 46 := Or.inr ⟨base37_46,init37_46⟩
def base37_47 : Nat := baseWord 37 47
theorem init37_47 : initialOK (boxAt 37 47) (cachedGrid 37 47) base37_47 = true ∧
    basicTree 37 47 base37_47 = true := by
  have h : (initialOK (boxAt 37 47) (cachedGrid 37 47) base37_47 &&
      basicTree 37 47 base37_47) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_47 : Prepared 37 47 := Or.inr ⟨base37_47,init37_47⟩

end Stage8Universal.D512
