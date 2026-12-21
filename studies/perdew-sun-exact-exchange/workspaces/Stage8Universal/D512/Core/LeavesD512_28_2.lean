import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base28_32 : Nat := baseWord 28 32
theorem init28_32 : initialOK (boxAt 28 32) (cachedGrid 28 32) base28_32 = true ∧
    basicTree 28 32 base28_32 = true := by
  have h : (initialOK (boxAt 28 32) (cachedGrid 28 32) base28_32 &&
      basicTree 28 32 base28_32) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_32 : Prepared 28 32 := Or.inr ⟨base28_32,init28_32⟩
def base28_33 : Nat := baseWord 28 33
theorem init28_33 : initialOK (boxAt 28 33) (cachedGrid 28 33) base28_33 = true ∧
    basicTree 28 33 base28_33 = true := by
  have h : (initialOK (boxAt 28 33) (cachedGrid 28 33) base28_33 &&
      basicTree 28 33 base28_33) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_33 : Prepared 28 33 := Or.inr ⟨base28_33,init28_33⟩
def base28_34 : Nat := baseWord 28 34
theorem init28_34 : initialOK (boxAt 28 34) (cachedGrid 28 34) base28_34 = true ∧
    basicTree 28 34 base28_34 = true := by
  have h : (initialOK (boxAt 28 34) (cachedGrid 28 34) base28_34 &&
      basicTree 28 34 base28_34) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_34 : Prepared 28 34 := Or.inr ⟨base28_34,init28_34⟩
def base28_35 : Nat := baseWord 28 35
theorem init28_35 : initialOK (boxAt 28 35) (cachedGrid 28 35) base28_35 = true ∧
    basicTree 28 35 base28_35 = true := by
  have h : (initialOK (boxAt 28 35) (cachedGrid 28 35) base28_35 &&
      basicTree 28 35 base28_35) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_35 : Prepared 28 35 := Or.inr ⟨base28_35,init28_35⟩
def base28_36 : Nat := baseWord 28 36
theorem init28_36 : initialOK (boxAt 28 36) (cachedGrid 28 36) base28_36 = true ∧
    basicTree 28 36 base28_36 = true := by
  have h : (initialOK (boxAt 28 36) (cachedGrid 28 36) base28_36 &&
      basicTree 28 36 base28_36) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_36 : Prepared 28 36 := Or.inr ⟨base28_36,init28_36⟩
def base28_37 : Nat := baseWord 28 37
theorem init28_37 : initialOK (boxAt 28 37) (cachedGrid 28 37) base28_37 = true ∧
    basicTree 28 37 base28_37 = true := by
  have h : (initialOK (boxAt 28 37) (cachedGrid 28 37) base28_37 &&
      basicTree 28 37 base28_37) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_37 : Prepared 28 37 := Or.inr ⟨base28_37,init28_37⟩
def base28_38 : Nat := baseWord 28 38
theorem init28_38 : initialOK (boxAt 28 38) (cachedGrid 28 38) base28_38 = true ∧
    basicTree 28 38 base28_38 = true := by
  have h : (initialOK (boxAt 28 38) (cachedGrid 28 38) base28_38 &&
      basicTree 28 38 base28_38) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_38 : Prepared 28 38 := Or.inr ⟨base28_38,init28_38⟩
def base28_39 : Nat := baseWord 28 39
theorem init28_39 : initialOK (boxAt 28 39) (cachedGrid 28 39) base28_39 = true ∧
    basicTree 28 39 base28_39 = true := by
  have h : (initialOK (boxAt 28 39) (cachedGrid 28 39) base28_39 &&
      basicTree 28 39 base28_39) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_39 : Prepared 28 39 := Or.inr ⟨base28_39,init28_39⟩
def base28_40 : Nat := baseWord 28 40
theorem init28_40 : initialOK (boxAt 28 40) (cachedGrid 28 40) base28_40 = true ∧
    basicTree 28 40 base28_40 = true := by
  have h : (initialOK (boxAt 28 40) (cachedGrid 28 40) base28_40 &&
      basicTree 28 40 base28_40) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_40 : Prepared 28 40 := Or.inr ⟨base28_40,init28_40⟩
def base28_41 : Nat := baseWord 28 41
theorem init28_41 : initialOK (boxAt 28 41) (cachedGrid 28 41) base28_41 = true ∧
    basicTree 28 41 base28_41 = true := by
  have h : (initialOK (boxAt 28 41) (cachedGrid 28 41) base28_41 &&
      basicTree 28 41 base28_41) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_41 : Prepared 28 41 := Or.inr ⟨base28_41,init28_41⟩
def base28_42 : Nat := baseWord 28 42
theorem init28_42 : initialOK (boxAt 28 42) (cachedGrid 28 42) base28_42 = true ∧
    basicTree 28 42 base28_42 = true := by
  have h : (initialOK (boxAt 28 42) (cachedGrid 28 42) base28_42 &&
      basicTree 28 42 base28_42) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_42 : Prepared 28 42 := Or.inr ⟨base28_42,init28_42⟩
def base28_43 : Nat := baseWord 28 43
theorem init28_43 : initialOK (boxAt 28 43) (cachedGrid 28 43) base28_43 = true ∧
    basicTree 28 43 base28_43 = true := by
  have h : (initialOK (boxAt 28 43) (cachedGrid 28 43) base28_43 &&
      basicTree 28 43 base28_43) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_43 : Prepared 28 43 := Or.inr ⟨base28_43,init28_43⟩
def base28_44 : Nat := baseWord 28 44
theorem init28_44 : initialOK (boxAt 28 44) (cachedGrid 28 44) base28_44 = true ∧
    basicTree 28 44 base28_44 = true := by
  have h : (initialOK (boxAt 28 44) (cachedGrid 28 44) base28_44 &&
      basicTree 28 44 base28_44) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_44 : Prepared 28 44 := Or.inr ⟨base28_44,init28_44⟩
def base28_45 : Nat := baseWord 28 45
theorem init28_45 : initialOK (boxAt 28 45) (cachedGrid 28 45) base28_45 = true ∧
    basicTree 28 45 base28_45 = true := by
  have h : (initialOK (boxAt 28 45) (cachedGrid 28 45) base28_45 &&
      basicTree 28 45 base28_45) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_45 : Prepared 28 45 := Or.inr ⟨base28_45,init28_45⟩
def base28_46 : Nat := baseWord 28 46
theorem init28_46 : initialOK (boxAt 28 46) (cachedGrid 28 46) base28_46 = true ∧
    basicTree 28 46 base28_46 = true := by
  have h : (initialOK (boxAt 28 46) (cachedGrid 28 46) base28_46 &&
      basicTree 28 46 base28_46) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_46 : Prepared 28 46 := Or.inr ⟨base28_46,init28_46⟩
def base28_47 : Nat := baseWord 28 47
theorem init28_47 : initialOK (boxAt 28 47) (cachedGrid 28 47) base28_47 = true ∧
    basicTree 28 47 base28_47 = true := by
  have h : (initialOK (boxAt 28 47) (cachedGrid 28 47) base28_47 &&
      basicTree 28 47 base28_47) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_47 : Prepared 28 47 := Or.inr ⟨base28_47,init28_47⟩

end Stage8Universal.D512
