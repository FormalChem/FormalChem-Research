import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_32 : Nat := baseWord 21 32
theorem init21_32 : initialOK (boxAt 21 32) (cachedGrid 21 32) base21_32 = true ∧
    basicTree 21 32 base21_32 = true := by
  have h : (initialOK (boxAt 21 32) (cachedGrid 21 32) base21_32 &&
      basicTree 21 32 base21_32) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_32 : Prepared 21 32 := Or.inr ⟨base21_32,init21_32⟩
def base21_33 : Nat := baseWord 21 33
theorem init21_33 : initialOK (boxAt 21 33) (cachedGrid 21 33) base21_33 = true ∧
    basicTree 21 33 base21_33 = true := by
  have h : (initialOK (boxAt 21 33) (cachedGrid 21 33) base21_33 &&
      basicTree 21 33 base21_33) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_33 : Prepared 21 33 := Or.inr ⟨base21_33,init21_33⟩
def base21_34 : Nat := baseWord 21 34
theorem init21_34 : initialOK (boxAt 21 34) (cachedGrid 21 34) base21_34 = true ∧
    basicTree 21 34 base21_34 = true := by
  have h : (initialOK (boxAt 21 34) (cachedGrid 21 34) base21_34 &&
      basicTree 21 34 base21_34) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_34 : Prepared 21 34 := Or.inr ⟨base21_34,init21_34⟩
def base21_35 : Nat := baseWord 21 35
theorem init21_35 : initialOK (boxAt 21 35) (cachedGrid 21 35) base21_35 = true ∧
    basicTree 21 35 base21_35 = true := by
  have h : (initialOK (boxAt 21 35) (cachedGrid 21 35) base21_35 &&
      basicTree 21 35 base21_35) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_35 : Prepared 21 35 := Or.inr ⟨base21_35,init21_35⟩
def base21_36 : Nat := baseWord 21 36
theorem init21_36 : initialOK (boxAt 21 36) (cachedGrid 21 36) base21_36 = true ∧
    basicTree 21 36 base21_36 = true := by
  have h : (initialOK (boxAt 21 36) (cachedGrid 21 36) base21_36 &&
      basicTree 21 36 base21_36) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_36 : Prepared 21 36 := Or.inr ⟨base21_36,init21_36⟩
def base21_37 : Nat := baseWord 21 37
theorem init21_37 : initialOK (boxAt 21 37) (cachedGrid 21 37) base21_37 = true ∧
    basicTree 21 37 base21_37 = true := by
  have h : (initialOK (boxAt 21 37) (cachedGrid 21 37) base21_37 &&
      basicTree 21 37 base21_37) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_37 : Prepared 21 37 := Or.inr ⟨base21_37,init21_37⟩
def base21_38 : Nat := baseWord 21 38
theorem init21_38 : initialOK (boxAt 21 38) (cachedGrid 21 38) base21_38 = true ∧
    basicTree 21 38 base21_38 = true := by
  have h : (initialOK (boxAt 21 38) (cachedGrid 21 38) base21_38 &&
      basicTree 21 38 base21_38) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_38 : Prepared 21 38 := Or.inr ⟨base21_38,init21_38⟩
def base21_39 : Nat := baseWord 21 39
theorem init21_39 : initialOK (boxAt 21 39) (cachedGrid 21 39) base21_39 = true ∧
    basicTree 21 39 base21_39 = true := by
  have h : (initialOK (boxAt 21 39) (cachedGrid 21 39) base21_39 &&
      basicTree 21 39 base21_39) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_39 : Prepared 21 39 := Or.inr ⟨base21_39,init21_39⟩
def base21_40 : Nat := baseWord 21 40
theorem init21_40 : initialOK (boxAt 21 40) (cachedGrid 21 40) base21_40 = true ∧
    basicTree 21 40 base21_40 = true := by
  have h : (initialOK (boxAt 21 40) (cachedGrid 21 40) base21_40 &&
      basicTree 21 40 base21_40) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_40 : Prepared 21 40 := Or.inr ⟨base21_40,init21_40⟩
def base21_41 : Nat := baseWord 21 41
theorem init21_41 : initialOK (boxAt 21 41) (cachedGrid 21 41) base21_41 = true ∧
    basicTree 21 41 base21_41 = true := by
  have h : (initialOK (boxAt 21 41) (cachedGrid 21 41) base21_41 &&
      basicTree 21 41 base21_41) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_41 : Prepared 21 41 := Or.inr ⟨base21_41,init21_41⟩
def base21_42 : Nat := baseWord 21 42
theorem init21_42 : initialOK (boxAt 21 42) (cachedGrid 21 42) base21_42 = true ∧
    basicTree 21 42 base21_42 = true := by
  have h : (initialOK (boxAt 21 42) (cachedGrid 21 42) base21_42 &&
      basicTree 21 42 base21_42) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_42 : Prepared 21 42 := Or.inr ⟨base21_42,init21_42⟩
def base21_43 : Nat := baseWord 21 43
theorem init21_43 : initialOK (boxAt 21 43) (cachedGrid 21 43) base21_43 = true ∧
    basicTree 21 43 base21_43 = true := by
  have h : (initialOK (boxAt 21 43) (cachedGrid 21 43) base21_43 &&
      basicTree 21 43 base21_43) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_43 : Prepared 21 43 := Or.inr ⟨base21_43,init21_43⟩
def base21_44 : Nat := baseWord 21 44
theorem init21_44 : initialOK (boxAt 21 44) (cachedGrid 21 44) base21_44 = true ∧
    basicTree 21 44 base21_44 = true := by
  have h : (initialOK (boxAt 21 44) (cachedGrid 21 44) base21_44 &&
      basicTree 21 44 base21_44) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_44 : Prepared 21 44 := Or.inr ⟨base21_44,init21_44⟩
def base21_45 : Nat := baseWord 21 45
theorem init21_45 : initialOK (boxAt 21 45) (cachedGrid 21 45) base21_45 = true ∧
    basicTree 21 45 base21_45 = true := by
  have h : (initialOK (boxAt 21 45) (cachedGrid 21 45) base21_45 &&
      basicTree 21 45 base21_45) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_45 : Prepared 21 45 := Or.inr ⟨base21_45,init21_45⟩
def base21_46 : Nat := baseWord 21 46
theorem init21_46 : initialOK (boxAt 21 46) (cachedGrid 21 46) base21_46 = true ∧
    basicTree 21 46 base21_46 = true := by
  have h : (initialOK (boxAt 21 46) (cachedGrid 21 46) base21_46 &&
      basicTree 21 46 base21_46) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_46 : Prepared 21 46 := Or.inr ⟨base21_46,init21_46⟩
def base21_47 : Nat := baseWord 21 47
theorem init21_47 : initialOK (boxAt 21 47) (cachedGrid 21 47) base21_47 = true ∧
    basicTree 21 47 base21_47 = true := by
  have h : (initialOK (boxAt 21 47) (cachedGrid 21 47) base21_47 &&
      basicTree 21 47 base21_47) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_47 : Prepared 21 47 := Or.inr ⟨base21_47,init21_47⟩

end Stage8Universal.D512
