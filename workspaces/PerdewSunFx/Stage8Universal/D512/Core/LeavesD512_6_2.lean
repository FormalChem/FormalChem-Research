import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_32 : Nat := baseWord 6 32
theorem init6_32 : initialOK (boxAt 6 32) (cachedGrid 6 32) base6_32 = true ∧
    basicTree 6 32 base6_32 = true := by
  have h : (initialOK (boxAt 6 32) (cachedGrid 6 32) base6_32 &&
      basicTree 6 32 base6_32) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_32 : Prepared 6 32 := Or.inr ⟨base6_32,init6_32⟩
def base6_33 : Nat := baseWord 6 33
theorem init6_33 : initialOK (boxAt 6 33) (cachedGrid 6 33) base6_33 = true ∧
    basicTree 6 33 base6_33 = true := by
  have h : (initialOK (boxAt 6 33) (cachedGrid 6 33) base6_33 &&
      basicTree 6 33 base6_33) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_33 : Prepared 6 33 := Or.inr ⟨base6_33,init6_33⟩
def base6_34 : Nat := baseWord 6 34
theorem init6_34 : initialOK (boxAt 6 34) (cachedGrid 6 34) base6_34 = true ∧
    basicTree 6 34 base6_34 = true := by
  have h : (initialOK (boxAt 6 34) (cachedGrid 6 34) base6_34 &&
      basicTree 6 34 base6_34) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_34 : Prepared 6 34 := Or.inr ⟨base6_34,init6_34⟩
def base6_35 : Nat := baseWord 6 35
theorem init6_35 : initialOK (boxAt 6 35) (cachedGrid 6 35) base6_35 = true ∧
    basicTree 6 35 base6_35 = true := by
  have h : (initialOK (boxAt 6 35) (cachedGrid 6 35) base6_35 &&
      basicTree 6 35 base6_35) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_35 : Prepared 6 35 := Or.inr ⟨base6_35,init6_35⟩
def base6_36 : Nat := baseWord 6 36
theorem init6_36 : initialOK (boxAt 6 36) (cachedGrid 6 36) base6_36 = true ∧
    basicTree 6 36 base6_36 = true := by
  have h : (initialOK (boxAt 6 36) (cachedGrid 6 36) base6_36 &&
      basicTree 6 36 base6_36) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_36 : Prepared 6 36 := Or.inr ⟨base6_36,init6_36⟩
def base6_37 : Nat := baseWord 6 37
theorem init6_37 : initialOK (boxAt 6 37) (cachedGrid 6 37) base6_37 = true ∧
    basicTree 6 37 base6_37 = true := by
  have h : (initialOK (boxAt 6 37) (cachedGrid 6 37) base6_37 &&
      basicTree 6 37 base6_37) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_37 : Prepared 6 37 := Or.inr ⟨base6_37,init6_37⟩
def base6_38 : Nat := baseWord 6 38
theorem init6_38 : initialOK (boxAt 6 38) (cachedGrid 6 38) base6_38 = true ∧
    basicTree 6 38 base6_38 = true := by
  have h : (initialOK (boxAt 6 38) (cachedGrid 6 38) base6_38 &&
      basicTree 6 38 base6_38) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_38 : Prepared 6 38 := Or.inr ⟨base6_38,init6_38⟩
def base6_39 : Nat := baseWord 6 39
theorem init6_39 : initialOK (boxAt 6 39) (cachedGrid 6 39) base6_39 = true ∧
    basicTree 6 39 base6_39 = true := by
  have h : (initialOK (boxAt 6 39) (cachedGrid 6 39) base6_39 &&
      basicTree 6 39 base6_39) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_39 : Prepared 6 39 := Or.inr ⟨base6_39,init6_39⟩
def base6_40 : Nat := baseWord 6 40
theorem init6_40 : initialOK (boxAt 6 40) (cachedGrid 6 40) base6_40 = true ∧
    basicTree 6 40 base6_40 = true := by
  have h : (initialOK (boxAt 6 40) (cachedGrid 6 40) base6_40 &&
      basicTree 6 40 base6_40) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_40 : Prepared 6 40 := Or.inr ⟨base6_40,init6_40⟩
def base6_41 : Nat := baseWord 6 41
theorem init6_41 : initialOK (boxAt 6 41) (cachedGrid 6 41) base6_41 = true ∧
    basicTree 6 41 base6_41 = true := by
  have h : (initialOK (boxAt 6 41) (cachedGrid 6 41) base6_41 &&
      basicTree 6 41 base6_41) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_41 : Prepared 6 41 := Or.inr ⟨base6_41,init6_41⟩
def base6_42 : Nat := baseWord 6 42
theorem init6_42 : initialOK (boxAt 6 42) (cachedGrid 6 42) base6_42 = true ∧
    basicTree 6 42 base6_42 = true := by
  have h : (initialOK (boxAt 6 42) (cachedGrid 6 42) base6_42 &&
      basicTree 6 42 base6_42) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_42 : Prepared 6 42 := Or.inr ⟨base6_42,init6_42⟩
def base6_43 : Nat := baseWord 6 43
theorem init6_43 : initialOK (boxAt 6 43) (cachedGrid 6 43) base6_43 = true ∧
    basicTree 6 43 base6_43 = true := by
  have h : (initialOK (boxAt 6 43) (cachedGrid 6 43) base6_43 &&
      basicTree 6 43 base6_43) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_43 : Prepared 6 43 := Or.inr ⟨base6_43,init6_43⟩
def base6_44 : Nat := baseWord 6 44
theorem init6_44 : initialOK (boxAt 6 44) (cachedGrid 6 44) base6_44 = true ∧
    basicTree 6 44 base6_44 = true := by
  have h : (initialOK (boxAt 6 44) (cachedGrid 6 44) base6_44 &&
      basicTree 6 44 base6_44) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_44 : Prepared 6 44 := Or.inr ⟨base6_44,init6_44⟩
def base6_45 : Nat := baseWord 6 45
theorem init6_45 : initialOK (boxAt 6 45) (cachedGrid 6 45) base6_45 = true ∧
    basicTree 6 45 base6_45 = true := by
  have h : (initialOK (boxAt 6 45) (cachedGrid 6 45) base6_45 &&
      basicTree 6 45 base6_45) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_45 : Prepared 6 45 := Or.inr ⟨base6_45,init6_45⟩
def base6_46 : Nat := baseWord 6 46
theorem init6_46 : initialOK (boxAt 6 46) (cachedGrid 6 46) base6_46 = true ∧
    basicTree 6 46 base6_46 = true := by
  have h : (initialOK (boxAt 6 46) (cachedGrid 6 46) base6_46 &&
      basicTree 6 46 base6_46) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_46 : Prepared 6 46 := Or.inr ⟨base6_46,init6_46⟩
def base6_47 : Nat := baseWord 6 47
theorem init6_47 : initialOK (boxAt 6 47) (cachedGrid 6 47) base6_47 = true ∧
    basicTree 6 47 base6_47 = true := by
  have h : (initialOK (boxAt 6 47) (cachedGrid 6 47) base6_47 &&
      basicTree 6 47 base6_47) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_47 : Prepared 6 47 := Or.inr ⟨base6_47,init6_47⟩

end Stage8Universal.D512
