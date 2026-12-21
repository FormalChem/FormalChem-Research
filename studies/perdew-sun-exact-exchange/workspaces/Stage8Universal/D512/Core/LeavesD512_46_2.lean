import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base46_32 : Nat := baseWord 46 32
theorem init46_32 : initialOK (boxAt 46 32) (cachedGrid 46 32) base46_32 = true ∧
    basicTree 46 32 base46_32 = true := by
  have h : (initialOK (boxAt 46 32) (cachedGrid 46 32) base46_32 &&
      basicTree 46 32 base46_32) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_32 : Prepared 46 32 := Or.inr ⟨base46_32,init46_32⟩
def base46_33 : Nat := baseWord 46 33
theorem init46_33 : initialOK (boxAt 46 33) (cachedGrid 46 33) base46_33 = true ∧
    basicTree 46 33 base46_33 = true := by
  have h : (initialOK (boxAt 46 33) (cachedGrid 46 33) base46_33 &&
      basicTree 46 33 base46_33) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_33 : Prepared 46 33 := Or.inr ⟨base46_33,init46_33⟩
def base46_34 : Nat := baseWord 46 34
theorem init46_34 : initialOK (boxAt 46 34) (cachedGrid 46 34) base46_34 = true ∧
    basicTree 46 34 base46_34 = true := by
  have h : (initialOK (boxAt 46 34) (cachedGrid 46 34) base46_34 &&
      basicTree 46 34 base46_34) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_34 : Prepared 46 34 := Or.inr ⟨base46_34,init46_34⟩
def base46_35 : Nat := baseWord 46 35
theorem init46_35 : initialOK (boxAt 46 35) (cachedGrid 46 35) base46_35 = true ∧
    basicTree 46 35 base46_35 = true := by
  have h : (initialOK (boxAt 46 35) (cachedGrid 46 35) base46_35 &&
      basicTree 46 35 base46_35) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_35 : Prepared 46 35 := Or.inr ⟨base46_35,init46_35⟩
def base46_36 : Nat := baseWord 46 36
theorem init46_36 : initialOK (boxAt 46 36) (cachedGrid 46 36) base46_36 = true ∧
    basicTree 46 36 base46_36 = true := by
  have h : (initialOK (boxAt 46 36) (cachedGrid 46 36) base46_36 &&
      basicTree 46 36 base46_36) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_36 : Prepared 46 36 := Or.inr ⟨base46_36,init46_36⟩
def base46_37 : Nat := baseWord 46 37
theorem init46_37 : initialOK (boxAt 46 37) (cachedGrid 46 37) base46_37 = true ∧
    basicTree 46 37 base46_37 = true := by
  have h : (initialOK (boxAt 46 37) (cachedGrid 46 37) base46_37 &&
      basicTree 46 37 base46_37) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_37 : Prepared 46 37 := Or.inr ⟨base46_37,init46_37⟩
def base46_38 : Nat := baseWord 46 38
theorem init46_38 : initialOK (boxAt 46 38) (cachedGrid 46 38) base46_38 = true ∧
    basicTree 46 38 base46_38 = true := by
  have h : (initialOK (boxAt 46 38) (cachedGrid 46 38) base46_38 &&
      basicTree 46 38 base46_38) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_38 : Prepared 46 38 := Or.inr ⟨base46_38,init46_38⟩
def base46_39 : Nat := baseWord 46 39
theorem init46_39 : initialOK (boxAt 46 39) (cachedGrid 46 39) base46_39 = true ∧
    basicTree 46 39 base46_39 = true := by
  have h : (initialOK (boxAt 46 39) (cachedGrid 46 39) base46_39 &&
      basicTree 46 39 base46_39) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_39 : Prepared 46 39 := Or.inr ⟨base46_39,init46_39⟩
def base46_40 : Nat := baseWord 46 40
theorem init46_40 : initialOK (boxAt 46 40) (cachedGrid 46 40) base46_40 = true ∧
    basicTree 46 40 base46_40 = true := by
  have h : (initialOK (boxAt 46 40) (cachedGrid 46 40) base46_40 &&
      basicTree 46 40 base46_40) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_40 : Prepared 46 40 := Or.inr ⟨base46_40,init46_40⟩
def base46_41 : Nat := baseWord 46 41
theorem init46_41 : initialOK (boxAt 46 41) (cachedGrid 46 41) base46_41 = true ∧
    basicTree 46 41 base46_41 = true := by
  have h : (initialOK (boxAt 46 41) (cachedGrid 46 41) base46_41 &&
      basicTree 46 41 base46_41) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_41 : Prepared 46 41 := Or.inr ⟨base46_41,init46_41⟩
def base46_42 : Nat := baseWord 46 42
theorem init46_42 : initialOK (boxAt 46 42) (cachedGrid 46 42) base46_42 = true ∧
    basicTree 46 42 base46_42 = true := by
  have h : (initialOK (boxAt 46 42) (cachedGrid 46 42) base46_42 &&
      basicTree 46 42 base46_42) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_42 : Prepared 46 42 := Or.inr ⟨base46_42,init46_42⟩
def base46_43 : Nat := baseWord 46 43
theorem init46_43 : initialOK (boxAt 46 43) (cachedGrid 46 43) base46_43 = true ∧
    basicTree 46 43 base46_43 = true := by
  have h : (initialOK (boxAt 46 43) (cachedGrid 46 43) base46_43 &&
      basicTree 46 43 base46_43) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_43 : Prepared 46 43 := Or.inr ⟨base46_43,init46_43⟩
def base46_44 : Nat := baseWord 46 44
theorem init46_44 : initialOK (boxAt 46 44) (cachedGrid 46 44) base46_44 = true ∧
    basicTree 46 44 base46_44 = true := by
  have h : (initialOK (boxAt 46 44) (cachedGrid 46 44) base46_44 &&
      basicTree 46 44 base46_44) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_44 : Prepared 46 44 := Or.inr ⟨base46_44,init46_44⟩
def base46_45 : Nat := baseWord 46 45
theorem init46_45 : initialOK (boxAt 46 45) (cachedGrid 46 45) base46_45 = true ∧
    basicTree 46 45 base46_45 = true := by
  have h : (initialOK (boxAt 46 45) (cachedGrid 46 45) base46_45 &&
      basicTree 46 45 base46_45) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_45 : Prepared 46 45 := Or.inr ⟨base46_45,init46_45⟩
def base46_46 : Nat := baseWord 46 46
theorem init46_46 : initialOK (boxAt 46 46) (cachedGrid 46 46) base46_46 = true ∧
    basicTree 46 46 base46_46 = true := by
  have h : (initialOK (boxAt 46 46) (cachedGrid 46 46) base46_46 &&
      basicTree 46 46 base46_46) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_46 : Prepared 46 46 := Or.inr ⟨base46_46,init46_46⟩
def base46_47 : Nat := baseWord 46 47
theorem init46_47 : initialOK (boxAt 46 47) (cachedGrid 46 47) base46_47 = true ∧
    basicTree 46 47 base46_47 = true := by
  have h : (initialOK (boxAt 46 47) (cachedGrid 46 47) base46_47 &&
      basicTree 46 47 base46_47) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_47 : Prepared 46 47 := Or.inr ⟨base46_47,init46_47⟩

end Stage8Universal.D512
