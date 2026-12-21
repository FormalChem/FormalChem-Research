import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base36_32 : Nat := baseWord 36 32
theorem init36_32 : initialOK (boxAt 36 32) (cachedGrid 36 32) base36_32 = true ∧
    basicTree 36 32 base36_32 = true := by
  have h : (initialOK (boxAt 36 32) (cachedGrid 36 32) base36_32 &&
      basicTree 36 32 base36_32) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_32 : Prepared 36 32 := Or.inr ⟨base36_32,init36_32⟩
def base36_33 : Nat := baseWord 36 33
theorem init36_33 : initialOK (boxAt 36 33) (cachedGrid 36 33) base36_33 = true ∧
    basicTree 36 33 base36_33 = true := by
  have h : (initialOK (boxAt 36 33) (cachedGrid 36 33) base36_33 &&
      basicTree 36 33 base36_33) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_33 : Prepared 36 33 := Or.inr ⟨base36_33,init36_33⟩
def base36_34 : Nat := baseWord 36 34
theorem init36_34 : initialOK (boxAt 36 34) (cachedGrid 36 34) base36_34 = true ∧
    basicTree 36 34 base36_34 = true := by
  have h : (initialOK (boxAt 36 34) (cachedGrid 36 34) base36_34 &&
      basicTree 36 34 base36_34) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_34 : Prepared 36 34 := Or.inr ⟨base36_34,init36_34⟩
def base36_35 : Nat := baseWord 36 35
theorem init36_35 : initialOK (boxAt 36 35) (cachedGrid 36 35) base36_35 = true ∧
    basicTree 36 35 base36_35 = true := by
  have h : (initialOK (boxAt 36 35) (cachedGrid 36 35) base36_35 &&
      basicTree 36 35 base36_35) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_35 : Prepared 36 35 := Or.inr ⟨base36_35,init36_35⟩
def base36_36 : Nat := baseWord 36 36
theorem init36_36 : initialOK (boxAt 36 36) (cachedGrid 36 36) base36_36 = true ∧
    basicTree 36 36 base36_36 = true := by
  have h : (initialOK (boxAt 36 36) (cachedGrid 36 36) base36_36 &&
      basicTree 36 36 base36_36) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_36 : Prepared 36 36 := Or.inr ⟨base36_36,init36_36⟩
def base36_37 : Nat := baseWord 36 37
theorem init36_37 : initialOK (boxAt 36 37) (cachedGrid 36 37) base36_37 = true ∧
    basicTree 36 37 base36_37 = true := by
  have h : (initialOK (boxAt 36 37) (cachedGrid 36 37) base36_37 &&
      basicTree 36 37 base36_37) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_37 : Prepared 36 37 := Or.inr ⟨base36_37,init36_37⟩
def base36_38 : Nat := baseWord 36 38
theorem init36_38 : initialOK (boxAt 36 38) (cachedGrid 36 38) base36_38 = true ∧
    basicTree 36 38 base36_38 = true := by
  have h : (initialOK (boxAt 36 38) (cachedGrid 36 38) base36_38 &&
      basicTree 36 38 base36_38) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_38 : Prepared 36 38 := Or.inr ⟨base36_38,init36_38⟩
def base36_39 : Nat := baseWord 36 39
theorem init36_39 : initialOK (boxAt 36 39) (cachedGrid 36 39) base36_39 = true ∧
    basicTree 36 39 base36_39 = true := by
  have h : (initialOK (boxAt 36 39) (cachedGrid 36 39) base36_39 &&
      basicTree 36 39 base36_39) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_39 : Prepared 36 39 := Or.inr ⟨base36_39,init36_39⟩
def base36_40 : Nat := baseWord 36 40
theorem init36_40 : initialOK (boxAt 36 40) (cachedGrid 36 40) base36_40 = true ∧
    basicTree 36 40 base36_40 = true := by
  have h : (initialOK (boxAt 36 40) (cachedGrid 36 40) base36_40 &&
      basicTree 36 40 base36_40) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_40 : Prepared 36 40 := Or.inr ⟨base36_40,init36_40⟩
def base36_41 : Nat := baseWord 36 41
theorem init36_41 : initialOK (boxAt 36 41) (cachedGrid 36 41) base36_41 = true ∧
    basicTree 36 41 base36_41 = true := by
  have h : (initialOK (boxAt 36 41) (cachedGrid 36 41) base36_41 &&
      basicTree 36 41 base36_41) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_41 : Prepared 36 41 := Or.inr ⟨base36_41,init36_41⟩
def base36_42 : Nat := baseWord 36 42
theorem init36_42 : initialOK (boxAt 36 42) (cachedGrid 36 42) base36_42 = true ∧
    basicTree 36 42 base36_42 = true := by
  have h : (initialOK (boxAt 36 42) (cachedGrid 36 42) base36_42 &&
      basicTree 36 42 base36_42) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_42 : Prepared 36 42 := Or.inr ⟨base36_42,init36_42⟩
def base36_43 : Nat := baseWord 36 43
theorem init36_43 : initialOK (boxAt 36 43) (cachedGrid 36 43) base36_43 = true ∧
    basicTree 36 43 base36_43 = true := by
  have h : (initialOK (boxAt 36 43) (cachedGrid 36 43) base36_43 &&
      basicTree 36 43 base36_43) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_43 : Prepared 36 43 := Or.inr ⟨base36_43,init36_43⟩
def base36_44 : Nat := baseWord 36 44
theorem init36_44 : initialOK (boxAt 36 44) (cachedGrid 36 44) base36_44 = true ∧
    basicTree 36 44 base36_44 = true := by
  have h : (initialOK (boxAt 36 44) (cachedGrid 36 44) base36_44 &&
      basicTree 36 44 base36_44) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_44 : Prepared 36 44 := Or.inr ⟨base36_44,init36_44⟩
def base36_45 : Nat := baseWord 36 45
theorem init36_45 : initialOK (boxAt 36 45) (cachedGrid 36 45) base36_45 = true ∧
    basicTree 36 45 base36_45 = true := by
  have h : (initialOK (boxAt 36 45) (cachedGrid 36 45) base36_45 &&
      basicTree 36 45 base36_45) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_45 : Prepared 36 45 := Or.inr ⟨base36_45,init36_45⟩
def base36_46 : Nat := baseWord 36 46
theorem init36_46 : initialOK (boxAt 36 46) (cachedGrid 36 46) base36_46 = true ∧
    basicTree 36 46 base36_46 = true := by
  have h : (initialOK (boxAt 36 46) (cachedGrid 36 46) base36_46 &&
      basicTree 36 46 base36_46) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_46 : Prepared 36 46 := Or.inr ⟨base36_46,init36_46⟩
def base36_47 : Nat := baseWord 36 47
theorem init36_47 : initialOK (boxAt 36 47) (cachedGrid 36 47) base36_47 = true ∧
    basicTree 36 47 base36_47 = true := by
  have h : (initialOK (boxAt 36 47) (cachedGrid 36 47) base36_47 &&
      basicTree 36 47 base36_47) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_47 : Prepared 36 47 := Or.inr ⟨base36_47,init36_47⟩

end Stage8Universal.D512
