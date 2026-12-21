import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_32 : Nat := baseWord 7 32
theorem init7_32 : initialOK (boxAt 7 32) (cachedGrid 7 32) base7_32 = true ∧
    basicTree 7 32 base7_32 = true := by
  have h : (initialOK (boxAt 7 32) (cachedGrid 7 32) base7_32 &&
      basicTree 7 32 base7_32) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_32 : Prepared 7 32 := Or.inr ⟨base7_32,init7_32⟩
def base7_33 : Nat := baseWord 7 33
theorem init7_33 : initialOK (boxAt 7 33) (cachedGrid 7 33) base7_33 = true ∧
    basicTree 7 33 base7_33 = true := by
  have h : (initialOK (boxAt 7 33) (cachedGrid 7 33) base7_33 &&
      basicTree 7 33 base7_33) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_33 : Prepared 7 33 := Or.inr ⟨base7_33,init7_33⟩
def base7_34 : Nat := baseWord 7 34
theorem init7_34 : initialOK (boxAt 7 34) (cachedGrid 7 34) base7_34 = true ∧
    basicTree 7 34 base7_34 = true := by
  have h : (initialOK (boxAt 7 34) (cachedGrid 7 34) base7_34 &&
      basicTree 7 34 base7_34) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_34 : Prepared 7 34 := Or.inr ⟨base7_34,init7_34⟩
def base7_35 : Nat := baseWord 7 35
theorem init7_35 : initialOK (boxAt 7 35) (cachedGrid 7 35) base7_35 = true ∧
    basicTree 7 35 base7_35 = true := by
  have h : (initialOK (boxAt 7 35) (cachedGrid 7 35) base7_35 &&
      basicTree 7 35 base7_35) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_35 : Prepared 7 35 := Or.inr ⟨base7_35,init7_35⟩
def base7_36 : Nat := baseWord 7 36
theorem init7_36 : initialOK (boxAt 7 36) (cachedGrid 7 36) base7_36 = true ∧
    basicTree 7 36 base7_36 = true := by
  have h : (initialOK (boxAt 7 36) (cachedGrid 7 36) base7_36 &&
      basicTree 7 36 base7_36) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_36 : Prepared 7 36 := Or.inr ⟨base7_36,init7_36⟩
def base7_37 : Nat := baseWord 7 37
theorem init7_37 : initialOK (boxAt 7 37) (cachedGrid 7 37) base7_37 = true ∧
    basicTree 7 37 base7_37 = true := by
  have h : (initialOK (boxAt 7 37) (cachedGrid 7 37) base7_37 &&
      basicTree 7 37 base7_37) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_37 : Prepared 7 37 := Or.inr ⟨base7_37,init7_37⟩
def base7_38 : Nat := baseWord 7 38
theorem init7_38 : initialOK (boxAt 7 38) (cachedGrid 7 38) base7_38 = true ∧
    basicTree 7 38 base7_38 = true := by
  have h : (initialOK (boxAt 7 38) (cachedGrid 7 38) base7_38 &&
      basicTree 7 38 base7_38) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_38 : Prepared 7 38 := Or.inr ⟨base7_38,init7_38⟩
def base7_39 : Nat := baseWord 7 39
theorem init7_39 : initialOK (boxAt 7 39) (cachedGrid 7 39) base7_39 = true ∧
    basicTree 7 39 base7_39 = true := by
  have h : (initialOK (boxAt 7 39) (cachedGrid 7 39) base7_39 &&
      basicTree 7 39 base7_39) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_39 : Prepared 7 39 := Or.inr ⟨base7_39,init7_39⟩
def base7_40 : Nat := baseWord 7 40
theorem init7_40 : initialOK (boxAt 7 40) (cachedGrid 7 40) base7_40 = true ∧
    basicTree 7 40 base7_40 = true := by
  have h : (initialOK (boxAt 7 40) (cachedGrid 7 40) base7_40 &&
      basicTree 7 40 base7_40) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_40 : Prepared 7 40 := Or.inr ⟨base7_40,init7_40⟩
def base7_41 : Nat := baseWord 7 41
theorem init7_41 : initialOK (boxAt 7 41) (cachedGrid 7 41) base7_41 = true ∧
    basicTree 7 41 base7_41 = true := by
  have h : (initialOK (boxAt 7 41) (cachedGrid 7 41) base7_41 &&
      basicTree 7 41 base7_41) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_41 : Prepared 7 41 := Or.inr ⟨base7_41,init7_41⟩
def base7_42 : Nat := baseWord 7 42
theorem init7_42 : initialOK (boxAt 7 42) (cachedGrid 7 42) base7_42 = true ∧
    basicTree 7 42 base7_42 = true := by
  have h : (initialOK (boxAt 7 42) (cachedGrid 7 42) base7_42 &&
      basicTree 7 42 base7_42) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_42 : Prepared 7 42 := Or.inr ⟨base7_42,init7_42⟩
def base7_43 : Nat := baseWord 7 43
theorem init7_43 : initialOK (boxAt 7 43) (cachedGrid 7 43) base7_43 = true ∧
    basicTree 7 43 base7_43 = true := by
  have h : (initialOK (boxAt 7 43) (cachedGrid 7 43) base7_43 &&
      basicTree 7 43 base7_43) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_43 : Prepared 7 43 := Or.inr ⟨base7_43,init7_43⟩
def base7_44 : Nat := baseWord 7 44
theorem init7_44 : initialOK (boxAt 7 44) (cachedGrid 7 44) base7_44 = true ∧
    basicTree 7 44 base7_44 = true := by
  have h : (initialOK (boxAt 7 44) (cachedGrid 7 44) base7_44 &&
      basicTree 7 44 base7_44) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_44 : Prepared 7 44 := Or.inr ⟨base7_44,init7_44⟩
def base7_45 : Nat := baseWord 7 45
theorem init7_45 : initialOK (boxAt 7 45) (cachedGrid 7 45) base7_45 = true ∧
    basicTree 7 45 base7_45 = true := by
  have h : (initialOK (boxAt 7 45) (cachedGrid 7 45) base7_45 &&
      basicTree 7 45 base7_45) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_45 : Prepared 7 45 := Or.inr ⟨base7_45,init7_45⟩
def base7_46 : Nat := baseWord 7 46
theorem init7_46 : initialOK (boxAt 7 46) (cachedGrid 7 46) base7_46 = true ∧
    basicTree 7 46 base7_46 = true := by
  have h : (initialOK (boxAt 7 46) (cachedGrid 7 46) base7_46 &&
      basicTree 7 46 base7_46) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_46 : Prepared 7 46 := Or.inr ⟨base7_46,init7_46⟩
def base7_47 : Nat := baseWord 7 47
theorem init7_47 : initialOK (boxAt 7 47) (cachedGrid 7 47) base7_47 = true ∧
    basicTree 7 47 base7_47 = true := by
  have h : (initialOK (boxAt 7 47) (cachedGrid 7 47) base7_47 &&
      basicTree 7 47 base7_47) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_47 : Prepared 7 47 := Or.inr ⟨base7_47,init7_47⟩

end Stage8Universal.D512
