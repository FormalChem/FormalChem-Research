import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_32 : Nat := baseWord 3 32
theorem init3_32 : initialOK (boxAt 3 32) (cachedGrid 3 32) base3_32 = true ∧
    basicTree 3 32 base3_32 = true := by
  have h : (initialOK (boxAt 3 32) (cachedGrid 3 32) base3_32 &&
      basicTree 3 32 base3_32) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_32 : Prepared 3 32 := Or.inr ⟨base3_32,init3_32⟩
def base3_33 : Nat := baseWord 3 33
theorem init3_33 : initialOK (boxAt 3 33) (cachedGrid 3 33) base3_33 = true ∧
    basicTree 3 33 base3_33 = true := by
  have h : (initialOK (boxAt 3 33) (cachedGrid 3 33) base3_33 &&
      basicTree 3 33 base3_33) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_33 : Prepared 3 33 := Or.inr ⟨base3_33,init3_33⟩
def base3_34 : Nat := baseWord 3 34
theorem init3_34 : initialOK (boxAt 3 34) (cachedGrid 3 34) base3_34 = true ∧
    basicTree 3 34 base3_34 = true := by
  have h : (initialOK (boxAt 3 34) (cachedGrid 3 34) base3_34 &&
      basicTree 3 34 base3_34) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_34 : Prepared 3 34 := Or.inr ⟨base3_34,init3_34⟩
def base3_35 : Nat := baseWord 3 35
theorem init3_35 : initialOK (boxAt 3 35) (cachedGrid 3 35) base3_35 = true ∧
    basicTree 3 35 base3_35 = true := by
  have h : (initialOK (boxAt 3 35) (cachedGrid 3 35) base3_35 &&
      basicTree 3 35 base3_35) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_35 : Prepared 3 35 := Or.inr ⟨base3_35,init3_35⟩
def base3_36 : Nat := baseWord 3 36
theorem init3_36 : initialOK (boxAt 3 36) (cachedGrid 3 36) base3_36 = true ∧
    basicTree 3 36 base3_36 = true := by
  have h : (initialOK (boxAt 3 36) (cachedGrid 3 36) base3_36 &&
      basicTree 3 36 base3_36) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_36 : Prepared 3 36 := Or.inr ⟨base3_36,init3_36⟩
def base3_37 : Nat := baseWord 3 37
theorem init3_37 : initialOK (boxAt 3 37) (cachedGrid 3 37) base3_37 = true ∧
    basicTree 3 37 base3_37 = true := by
  have h : (initialOK (boxAt 3 37) (cachedGrid 3 37) base3_37 &&
      basicTree 3 37 base3_37) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_37 : Prepared 3 37 := Or.inr ⟨base3_37,init3_37⟩
def base3_38 : Nat := baseWord 3 38
theorem init3_38 : initialOK (boxAt 3 38) (cachedGrid 3 38) base3_38 = true ∧
    basicTree 3 38 base3_38 = true := by
  have h : (initialOK (boxAt 3 38) (cachedGrid 3 38) base3_38 &&
      basicTree 3 38 base3_38) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_38 : Prepared 3 38 := Or.inr ⟨base3_38,init3_38⟩
def base3_39 : Nat := baseWord 3 39
theorem init3_39 : initialOK (boxAt 3 39) (cachedGrid 3 39) base3_39 = true ∧
    basicTree 3 39 base3_39 = true := by
  have h : (initialOK (boxAt 3 39) (cachedGrid 3 39) base3_39 &&
      basicTree 3 39 base3_39) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_39 : Prepared 3 39 := Or.inr ⟨base3_39,init3_39⟩
def base3_40 : Nat := baseWord 3 40
theorem init3_40 : initialOK (boxAt 3 40) (cachedGrid 3 40) base3_40 = true ∧
    basicTree 3 40 base3_40 = true := by
  have h : (initialOK (boxAt 3 40) (cachedGrid 3 40) base3_40 &&
      basicTree 3 40 base3_40) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_40 : Prepared 3 40 := Or.inr ⟨base3_40,init3_40⟩
def base3_41 : Nat := baseWord 3 41
theorem init3_41 : initialOK (boxAt 3 41) (cachedGrid 3 41) base3_41 = true ∧
    basicTree 3 41 base3_41 = true := by
  have h : (initialOK (boxAt 3 41) (cachedGrid 3 41) base3_41 &&
      basicTree 3 41 base3_41) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_41 : Prepared 3 41 := Or.inr ⟨base3_41,init3_41⟩
def base3_42 : Nat := baseWord 3 42
theorem init3_42 : initialOK (boxAt 3 42) (cachedGrid 3 42) base3_42 = true ∧
    basicTree 3 42 base3_42 = true := by
  have h : (initialOK (boxAt 3 42) (cachedGrid 3 42) base3_42 &&
      basicTree 3 42 base3_42) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_42 : Prepared 3 42 := Or.inr ⟨base3_42,init3_42⟩
def base3_43 : Nat := baseWord 3 43
theorem init3_43 : initialOK (boxAt 3 43) (cachedGrid 3 43) base3_43 = true ∧
    basicTree 3 43 base3_43 = true := by
  have h : (initialOK (boxAt 3 43) (cachedGrid 3 43) base3_43 &&
      basicTree 3 43 base3_43) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_43 : Prepared 3 43 := Or.inr ⟨base3_43,init3_43⟩
def base3_44 : Nat := baseWord 3 44
theorem init3_44 : initialOK (boxAt 3 44) (cachedGrid 3 44) base3_44 = true ∧
    basicTree 3 44 base3_44 = true := by
  have h : (initialOK (boxAt 3 44) (cachedGrid 3 44) base3_44 &&
      basicTree 3 44 base3_44) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_44 : Prepared 3 44 := Or.inr ⟨base3_44,init3_44⟩
def base3_45 : Nat := baseWord 3 45
theorem init3_45 : initialOK (boxAt 3 45) (cachedGrid 3 45) base3_45 = true ∧
    basicTree 3 45 base3_45 = true := by
  have h : (initialOK (boxAt 3 45) (cachedGrid 3 45) base3_45 &&
      basicTree 3 45 base3_45) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_45 : Prepared 3 45 := Or.inr ⟨base3_45,init3_45⟩
def base3_46 : Nat := baseWord 3 46
theorem init3_46 : initialOK (boxAt 3 46) (cachedGrid 3 46) base3_46 = true ∧
    basicTree 3 46 base3_46 = true := by
  have h : (initialOK (boxAt 3 46) (cachedGrid 3 46) base3_46 &&
      basicTree 3 46 base3_46) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_46 : Prepared 3 46 := Or.inr ⟨base3_46,init3_46⟩
def base3_47 : Nat := baseWord 3 47
theorem init3_47 : initialOK (boxAt 3 47) (cachedGrid 3 47) base3_47 = true ∧
    basicTree 3 47 base3_47 = true := by
  have h : (initialOK (boxAt 3 47) (cachedGrid 3 47) base3_47 &&
      basicTree 3 47 base3_47) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_47 : Prepared 3 47 := Or.inr ⟨base3_47,init3_47⟩

end Stage8Universal.D512
