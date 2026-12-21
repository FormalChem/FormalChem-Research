import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_32 : Nat := baseWord 18 32
theorem init18_32 : initialOK (boxAt 18 32) (cachedGrid 18 32) base18_32 = true ∧
    basicTree 18 32 base18_32 = true := by
  have h : (initialOK (boxAt 18 32) (cachedGrid 18 32) base18_32 &&
      basicTree 18 32 base18_32) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_32 : Prepared 18 32 := Or.inr ⟨base18_32,init18_32⟩
def base18_33 : Nat := baseWord 18 33
theorem init18_33 : initialOK (boxAt 18 33) (cachedGrid 18 33) base18_33 = true ∧
    basicTree 18 33 base18_33 = true := by
  have h : (initialOK (boxAt 18 33) (cachedGrid 18 33) base18_33 &&
      basicTree 18 33 base18_33) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_33 : Prepared 18 33 := Or.inr ⟨base18_33,init18_33⟩
def base18_34 : Nat := baseWord 18 34
theorem init18_34 : initialOK (boxAt 18 34) (cachedGrid 18 34) base18_34 = true ∧
    basicTree 18 34 base18_34 = true := by
  have h : (initialOK (boxAt 18 34) (cachedGrid 18 34) base18_34 &&
      basicTree 18 34 base18_34) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_34 : Prepared 18 34 := Or.inr ⟨base18_34,init18_34⟩
def base18_35 : Nat := baseWord 18 35
theorem init18_35 : initialOK (boxAt 18 35) (cachedGrid 18 35) base18_35 = true ∧
    basicTree 18 35 base18_35 = true := by
  have h : (initialOK (boxAt 18 35) (cachedGrid 18 35) base18_35 &&
      basicTree 18 35 base18_35) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_35 : Prepared 18 35 := Or.inr ⟨base18_35,init18_35⟩
def base18_36 : Nat := baseWord 18 36
theorem init18_36 : initialOK (boxAt 18 36) (cachedGrid 18 36) base18_36 = true ∧
    basicTree 18 36 base18_36 = true := by
  have h : (initialOK (boxAt 18 36) (cachedGrid 18 36) base18_36 &&
      basicTree 18 36 base18_36) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_36 : Prepared 18 36 := Or.inr ⟨base18_36,init18_36⟩
def base18_37 : Nat := baseWord 18 37
theorem init18_37 : initialOK (boxAt 18 37) (cachedGrid 18 37) base18_37 = true ∧
    basicTree 18 37 base18_37 = true := by
  have h : (initialOK (boxAt 18 37) (cachedGrid 18 37) base18_37 &&
      basicTree 18 37 base18_37) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_37 : Prepared 18 37 := Or.inr ⟨base18_37,init18_37⟩
def base18_38 : Nat := baseWord 18 38
theorem init18_38 : initialOK (boxAt 18 38) (cachedGrid 18 38) base18_38 = true ∧
    basicTree 18 38 base18_38 = true := by
  have h : (initialOK (boxAt 18 38) (cachedGrid 18 38) base18_38 &&
      basicTree 18 38 base18_38) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_38 : Prepared 18 38 := Or.inr ⟨base18_38,init18_38⟩
def base18_39 : Nat := baseWord 18 39
theorem init18_39 : initialOK (boxAt 18 39) (cachedGrid 18 39) base18_39 = true ∧
    basicTree 18 39 base18_39 = true := by
  have h : (initialOK (boxAt 18 39) (cachedGrid 18 39) base18_39 &&
      basicTree 18 39 base18_39) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_39 : Prepared 18 39 := Or.inr ⟨base18_39,init18_39⟩
def base18_40 : Nat := baseWord 18 40
theorem init18_40 : initialOK (boxAt 18 40) (cachedGrid 18 40) base18_40 = true ∧
    basicTree 18 40 base18_40 = true := by
  have h : (initialOK (boxAt 18 40) (cachedGrid 18 40) base18_40 &&
      basicTree 18 40 base18_40) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_40 : Prepared 18 40 := Or.inr ⟨base18_40,init18_40⟩
def base18_41 : Nat := baseWord 18 41
theorem init18_41 : initialOK (boxAt 18 41) (cachedGrid 18 41) base18_41 = true ∧
    basicTree 18 41 base18_41 = true := by
  have h : (initialOK (boxAt 18 41) (cachedGrid 18 41) base18_41 &&
      basicTree 18 41 base18_41) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_41 : Prepared 18 41 := Or.inr ⟨base18_41,init18_41⟩
def base18_42 : Nat := baseWord 18 42
theorem init18_42 : initialOK (boxAt 18 42) (cachedGrid 18 42) base18_42 = true ∧
    basicTree 18 42 base18_42 = true := by
  have h : (initialOK (boxAt 18 42) (cachedGrid 18 42) base18_42 &&
      basicTree 18 42 base18_42) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_42 : Prepared 18 42 := Or.inr ⟨base18_42,init18_42⟩
def base18_43 : Nat := baseWord 18 43
theorem init18_43 : initialOK (boxAt 18 43) (cachedGrid 18 43) base18_43 = true ∧
    basicTree 18 43 base18_43 = true := by
  have h : (initialOK (boxAt 18 43) (cachedGrid 18 43) base18_43 &&
      basicTree 18 43 base18_43) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_43 : Prepared 18 43 := Or.inr ⟨base18_43,init18_43⟩
def base18_44 : Nat := baseWord 18 44
theorem init18_44 : initialOK (boxAt 18 44) (cachedGrid 18 44) base18_44 = true ∧
    basicTree 18 44 base18_44 = true := by
  have h : (initialOK (boxAt 18 44) (cachedGrid 18 44) base18_44 &&
      basicTree 18 44 base18_44) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_44 : Prepared 18 44 := Or.inr ⟨base18_44,init18_44⟩
def base18_45 : Nat := baseWord 18 45
theorem init18_45 : initialOK (boxAt 18 45) (cachedGrid 18 45) base18_45 = true ∧
    basicTree 18 45 base18_45 = true := by
  have h : (initialOK (boxAt 18 45) (cachedGrid 18 45) base18_45 &&
      basicTree 18 45 base18_45) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_45 : Prepared 18 45 := Or.inr ⟨base18_45,init18_45⟩
def base18_46 : Nat := baseWord 18 46
theorem init18_46 : initialOK (boxAt 18 46) (cachedGrid 18 46) base18_46 = true ∧
    basicTree 18 46 base18_46 = true := by
  have h : (initialOK (boxAt 18 46) (cachedGrid 18 46) base18_46 &&
      basicTree 18 46 base18_46) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_46 : Prepared 18 46 := Or.inr ⟨base18_46,init18_46⟩
def base18_47 : Nat := baseWord 18 47
theorem init18_47 : initialOK (boxAt 18 47) (cachedGrid 18 47) base18_47 = true ∧
    basicTree 18 47 base18_47 = true := by
  have h : (initialOK (boxAt 18 47) (cachedGrid 18 47) base18_47 &&
      basicTree 18 47 base18_47) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_47 : Prepared 18 47 := Or.inr ⟨base18_47,init18_47⟩

end Stage8Universal.D512
