import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_32 : Nat := baseWord 1 32
theorem init1_32 : initialOK (boxAt 1 32) (cachedGrid 1 32) base1_32 = true ∧
    basicTree 1 32 base1_32 = true := by
  have h : (initialOK (boxAt 1 32) (cachedGrid 1 32) base1_32 &&
      basicTree 1 32 base1_32) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_32 : Prepared 1 32 := Or.inr ⟨base1_32,init1_32⟩
def base1_33 : Nat := baseWord 1 33
theorem init1_33 : initialOK (boxAt 1 33) (cachedGrid 1 33) base1_33 = true ∧
    basicTree 1 33 base1_33 = true := by
  have h : (initialOK (boxAt 1 33) (cachedGrid 1 33) base1_33 &&
      basicTree 1 33 base1_33) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_33 : Prepared 1 33 := Or.inr ⟨base1_33,init1_33⟩
def base1_34 : Nat := baseWord 1 34
theorem init1_34 : initialOK (boxAt 1 34) (cachedGrid 1 34) base1_34 = true ∧
    basicTree 1 34 base1_34 = true := by
  have h : (initialOK (boxAt 1 34) (cachedGrid 1 34) base1_34 &&
      basicTree 1 34 base1_34) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_34 : Prepared 1 34 := Or.inr ⟨base1_34,init1_34⟩
def base1_35 : Nat := baseWord 1 35
theorem init1_35 : initialOK (boxAt 1 35) (cachedGrid 1 35) base1_35 = true ∧
    basicTree 1 35 base1_35 = true := by
  have h : (initialOK (boxAt 1 35) (cachedGrid 1 35) base1_35 &&
      basicTree 1 35 base1_35) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_35 : Prepared 1 35 := Or.inr ⟨base1_35,init1_35⟩
def base1_36 : Nat := baseWord 1 36
theorem init1_36 : initialOK (boxAt 1 36) (cachedGrid 1 36) base1_36 = true ∧
    basicTree 1 36 base1_36 = true := by
  have h : (initialOK (boxAt 1 36) (cachedGrid 1 36) base1_36 &&
      basicTree 1 36 base1_36) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_36 : Prepared 1 36 := Or.inr ⟨base1_36,init1_36⟩
def base1_37 : Nat := baseWord 1 37
theorem init1_37 : initialOK (boxAt 1 37) (cachedGrid 1 37) base1_37 = true ∧
    basicTree 1 37 base1_37 = true := by
  have h : (initialOK (boxAt 1 37) (cachedGrid 1 37) base1_37 &&
      basicTree 1 37 base1_37) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_37 : Prepared 1 37 := Or.inr ⟨base1_37,init1_37⟩
def base1_38 : Nat := baseWord 1 38
theorem init1_38 : initialOK (boxAt 1 38) (cachedGrid 1 38) base1_38 = true ∧
    basicTree 1 38 base1_38 = true := by
  have h : (initialOK (boxAt 1 38) (cachedGrid 1 38) base1_38 &&
      basicTree 1 38 base1_38) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_38 : Prepared 1 38 := Or.inr ⟨base1_38,init1_38⟩
def base1_39 : Nat := baseWord 1 39
theorem init1_39 : initialOK (boxAt 1 39) (cachedGrid 1 39) base1_39 = true ∧
    basicTree 1 39 base1_39 = true := by
  have h : (initialOK (boxAt 1 39) (cachedGrid 1 39) base1_39 &&
      basicTree 1 39 base1_39) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_39 : Prepared 1 39 := Or.inr ⟨base1_39,init1_39⟩
def base1_40 : Nat := baseWord 1 40
theorem init1_40 : initialOK (boxAt 1 40) (cachedGrid 1 40) base1_40 = true ∧
    basicTree 1 40 base1_40 = true := by
  have h : (initialOK (boxAt 1 40) (cachedGrid 1 40) base1_40 &&
      basicTree 1 40 base1_40) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_40 : Prepared 1 40 := Or.inr ⟨base1_40,init1_40⟩
def base1_41 : Nat := baseWord 1 41
theorem init1_41 : initialOK (boxAt 1 41) (cachedGrid 1 41) base1_41 = true ∧
    basicTree 1 41 base1_41 = true := by
  have h : (initialOK (boxAt 1 41) (cachedGrid 1 41) base1_41 &&
      basicTree 1 41 base1_41) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_41 : Prepared 1 41 := Or.inr ⟨base1_41,init1_41⟩
def base1_42 : Nat := baseWord 1 42
theorem init1_42 : initialOK (boxAt 1 42) (cachedGrid 1 42) base1_42 = true ∧
    basicTree 1 42 base1_42 = true := by
  have h : (initialOK (boxAt 1 42) (cachedGrid 1 42) base1_42 &&
      basicTree 1 42 base1_42) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_42 : Prepared 1 42 := Or.inr ⟨base1_42,init1_42⟩
def base1_43 : Nat := baseWord 1 43
theorem init1_43 : initialOK (boxAt 1 43) (cachedGrid 1 43) base1_43 = true ∧
    basicTree 1 43 base1_43 = true := by
  have h : (initialOK (boxAt 1 43) (cachedGrid 1 43) base1_43 &&
      basicTree 1 43 base1_43) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_43 : Prepared 1 43 := Or.inr ⟨base1_43,init1_43⟩
def base1_44 : Nat := baseWord 1 44
theorem init1_44 : initialOK (boxAt 1 44) (cachedGrid 1 44) base1_44 = true ∧
    basicTree 1 44 base1_44 = true := by
  have h : (initialOK (boxAt 1 44) (cachedGrid 1 44) base1_44 &&
      basicTree 1 44 base1_44) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_44 : Prepared 1 44 := Or.inr ⟨base1_44,init1_44⟩
def base1_45 : Nat := baseWord 1 45
theorem init1_45 : initialOK (boxAt 1 45) (cachedGrid 1 45) base1_45 = true ∧
    basicTree 1 45 base1_45 = true := by
  have h : (initialOK (boxAt 1 45) (cachedGrid 1 45) base1_45 &&
      basicTree 1 45 base1_45) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_45 : Prepared 1 45 := Or.inr ⟨base1_45,init1_45⟩
def base1_46 : Nat := baseWord 1 46
theorem init1_46 : initialOK (boxAt 1 46) (cachedGrid 1 46) base1_46 = true ∧
    basicTree 1 46 base1_46 = true := by
  have h : (initialOK (boxAt 1 46) (cachedGrid 1 46) base1_46 &&
      basicTree 1 46 base1_46) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_46 : Prepared 1 46 := Or.inr ⟨base1_46,init1_46⟩
def base1_47 : Nat := baseWord 1 47
theorem init1_47 : initialOK (boxAt 1 47) (cachedGrid 1 47) base1_47 = true ∧
    basicTree 1 47 base1_47 = true := by
  have h : (initialOK (boxAt 1 47) (cachedGrid 1 47) base1_47 &&
      basicTree 1 47 base1_47) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_47 : Prepared 1 47 := Or.inr ⟨base1_47,init1_47⟩

end Stage8Universal.D512
