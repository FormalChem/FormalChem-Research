import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base33_32 : Nat := baseWord 33 32
theorem init33_32 : initialOK (boxAt 33 32) (cachedGrid 33 32) base33_32 = true ∧
    basicTree 33 32 base33_32 = true := by
  have h : (initialOK (boxAt 33 32) (cachedGrid 33 32) base33_32 &&
      basicTree 33 32 base33_32) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_32 : Prepared 33 32 := Or.inr ⟨base33_32,init33_32⟩
def base33_33 : Nat := baseWord 33 33
theorem init33_33 : initialOK (boxAt 33 33) (cachedGrid 33 33) base33_33 = true ∧
    basicTree 33 33 base33_33 = true := by
  have h : (initialOK (boxAt 33 33) (cachedGrid 33 33) base33_33 &&
      basicTree 33 33 base33_33) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_33 : Prepared 33 33 := Or.inr ⟨base33_33,init33_33⟩
def base33_34 : Nat := baseWord 33 34
theorem init33_34 : initialOK (boxAt 33 34) (cachedGrid 33 34) base33_34 = true ∧
    basicTree 33 34 base33_34 = true := by
  have h : (initialOK (boxAt 33 34) (cachedGrid 33 34) base33_34 &&
      basicTree 33 34 base33_34) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_34 : Prepared 33 34 := Or.inr ⟨base33_34,init33_34⟩
def base33_35 : Nat := baseWord 33 35
theorem init33_35 : initialOK (boxAt 33 35) (cachedGrid 33 35) base33_35 = true ∧
    basicTree 33 35 base33_35 = true := by
  have h : (initialOK (boxAt 33 35) (cachedGrid 33 35) base33_35 &&
      basicTree 33 35 base33_35) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_35 : Prepared 33 35 := Or.inr ⟨base33_35,init33_35⟩
def base33_36 : Nat := baseWord 33 36
theorem init33_36 : initialOK (boxAt 33 36) (cachedGrid 33 36) base33_36 = true ∧
    basicTree 33 36 base33_36 = true := by
  have h : (initialOK (boxAt 33 36) (cachedGrid 33 36) base33_36 &&
      basicTree 33 36 base33_36) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_36 : Prepared 33 36 := Or.inr ⟨base33_36,init33_36⟩
def base33_37 : Nat := baseWord 33 37
theorem init33_37 : initialOK (boxAt 33 37) (cachedGrid 33 37) base33_37 = true ∧
    basicTree 33 37 base33_37 = true := by
  have h : (initialOK (boxAt 33 37) (cachedGrid 33 37) base33_37 &&
      basicTree 33 37 base33_37) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_37 : Prepared 33 37 := Or.inr ⟨base33_37,init33_37⟩
def base33_38 : Nat := baseWord 33 38
theorem init33_38 : initialOK (boxAt 33 38) (cachedGrid 33 38) base33_38 = true ∧
    basicTree 33 38 base33_38 = true := by
  have h : (initialOK (boxAt 33 38) (cachedGrid 33 38) base33_38 &&
      basicTree 33 38 base33_38) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_38 : Prepared 33 38 := Or.inr ⟨base33_38,init33_38⟩
def base33_39 : Nat := baseWord 33 39
theorem init33_39 : initialOK (boxAt 33 39) (cachedGrid 33 39) base33_39 = true ∧
    basicTree 33 39 base33_39 = true := by
  have h : (initialOK (boxAt 33 39) (cachedGrid 33 39) base33_39 &&
      basicTree 33 39 base33_39) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_39 : Prepared 33 39 := Or.inr ⟨base33_39,init33_39⟩
def base33_40 : Nat := baseWord 33 40
theorem init33_40 : initialOK (boxAt 33 40) (cachedGrid 33 40) base33_40 = true ∧
    basicTree 33 40 base33_40 = true := by
  have h : (initialOK (boxAt 33 40) (cachedGrid 33 40) base33_40 &&
      basicTree 33 40 base33_40) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_40 : Prepared 33 40 := Or.inr ⟨base33_40,init33_40⟩
def base33_41 : Nat := baseWord 33 41
theorem init33_41 : initialOK (boxAt 33 41) (cachedGrid 33 41) base33_41 = true ∧
    basicTree 33 41 base33_41 = true := by
  have h : (initialOK (boxAt 33 41) (cachedGrid 33 41) base33_41 &&
      basicTree 33 41 base33_41) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_41 : Prepared 33 41 := Or.inr ⟨base33_41,init33_41⟩
def base33_42 : Nat := baseWord 33 42
theorem init33_42 : initialOK (boxAt 33 42) (cachedGrid 33 42) base33_42 = true ∧
    basicTree 33 42 base33_42 = true := by
  have h : (initialOK (boxAt 33 42) (cachedGrid 33 42) base33_42 &&
      basicTree 33 42 base33_42) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_42 : Prepared 33 42 := Or.inr ⟨base33_42,init33_42⟩
def base33_43 : Nat := baseWord 33 43
theorem init33_43 : initialOK (boxAt 33 43) (cachedGrid 33 43) base33_43 = true ∧
    basicTree 33 43 base33_43 = true := by
  have h : (initialOK (boxAt 33 43) (cachedGrid 33 43) base33_43 &&
      basicTree 33 43 base33_43) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_43 : Prepared 33 43 := Or.inr ⟨base33_43,init33_43⟩
def base33_44 : Nat := baseWord 33 44
theorem init33_44 : initialOK (boxAt 33 44) (cachedGrid 33 44) base33_44 = true ∧
    basicTree 33 44 base33_44 = true := by
  have h : (initialOK (boxAt 33 44) (cachedGrid 33 44) base33_44 &&
      basicTree 33 44 base33_44) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_44 : Prepared 33 44 := Or.inr ⟨base33_44,init33_44⟩
def base33_45 : Nat := baseWord 33 45
theorem init33_45 : initialOK (boxAt 33 45) (cachedGrid 33 45) base33_45 = true ∧
    basicTree 33 45 base33_45 = true := by
  have h : (initialOK (boxAt 33 45) (cachedGrid 33 45) base33_45 &&
      basicTree 33 45 base33_45) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_45 : Prepared 33 45 := Or.inr ⟨base33_45,init33_45⟩
def base33_46 : Nat := baseWord 33 46
theorem init33_46 : initialOK (boxAt 33 46) (cachedGrid 33 46) base33_46 = true ∧
    basicTree 33 46 base33_46 = true := by
  have h : (initialOK (boxAt 33 46) (cachedGrid 33 46) base33_46 &&
      basicTree 33 46 base33_46) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_46 : Prepared 33 46 := Or.inr ⟨base33_46,init33_46⟩
def base33_47 : Nat := baseWord 33 47
theorem init33_47 : initialOK (boxAt 33 47) (cachedGrid 33 47) base33_47 = true ∧
    basicTree 33 47 base33_47 = true := by
  have h : (initialOK (boxAt 33 47) (cachedGrid 33 47) base33_47 &&
      basicTree 33 47 base33_47) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_47 : Prepared 33 47 := Or.inr ⟨base33_47,init33_47⟩

end Stage8Universal.D512
