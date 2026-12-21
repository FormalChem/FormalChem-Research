import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base31_32 : Nat := baseWord 31 32
theorem init31_32 : initialOK (boxAt 31 32) (cachedGrid 31 32) base31_32 = true ∧
    basicTree 31 32 base31_32 = true := by
  have h : (initialOK (boxAt 31 32) (cachedGrid 31 32) base31_32 &&
      basicTree 31 32 base31_32) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_32 : Prepared 31 32 := Or.inr ⟨base31_32,init31_32⟩
def base31_33 : Nat := baseWord 31 33
theorem init31_33 : initialOK (boxAt 31 33) (cachedGrid 31 33) base31_33 = true ∧
    basicTree 31 33 base31_33 = true := by
  have h : (initialOK (boxAt 31 33) (cachedGrid 31 33) base31_33 &&
      basicTree 31 33 base31_33) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_33 : Prepared 31 33 := Or.inr ⟨base31_33,init31_33⟩
def base31_34 : Nat := baseWord 31 34
theorem init31_34 : initialOK (boxAt 31 34) (cachedGrid 31 34) base31_34 = true ∧
    basicTree 31 34 base31_34 = true := by
  have h : (initialOK (boxAt 31 34) (cachedGrid 31 34) base31_34 &&
      basicTree 31 34 base31_34) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_34 : Prepared 31 34 := Or.inr ⟨base31_34,init31_34⟩
def base31_35 : Nat := baseWord 31 35
theorem init31_35 : initialOK (boxAt 31 35) (cachedGrid 31 35) base31_35 = true ∧
    basicTree 31 35 base31_35 = true := by
  have h : (initialOK (boxAt 31 35) (cachedGrid 31 35) base31_35 &&
      basicTree 31 35 base31_35) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_35 : Prepared 31 35 := Or.inr ⟨base31_35,init31_35⟩
def base31_36 : Nat := baseWord 31 36
theorem init31_36 : initialOK (boxAt 31 36) (cachedGrid 31 36) base31_36 = true ∧
    basicTree 31 36 base31_36 = true := by
  have h : (initialOK (boxAt 31 36) (cachedGrid 31 36) base31_36 &&
      basicTree 31 36 base31_36) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_36 : Prepared 31 36 := Or.inr ⟨base31_36,init31_36⟩
def base31_37 : Nat := baseWord 31 37
theorem init31_37 : initialOK (boxAt 31 37) (cachedGrid 31 37) base31_37 = true ∧
    basicTree 31 37 base31_37 = true := by
  have h : (initialOK (boxAt 31 37) (cachedGrid 31 37) base31_37 &&
      basicTree 31 37 base31_37) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_37 : Prepared 31 37 := Or.inr ⟨base31_37,init31_37⟩
def base31_38 : Nat := baseWord 31 38
theorem init31_38 : initialOK (boxAt 31 38) (cachedGrid 31 38) base31_38 = true ∧
    basicTree 31 38 base31_38 = true := by
  have h : (initialOK (boxAt 31 38) (cachedGrid 31 38) base31_38 &&
      basicTree 31 38 base31_38) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_38 : Prepared 31 38 := Or.inr ⟨base31_38,init31_38⟩
def base31_39 : Nat := baseWord 31 39
theorem init31_39 : initialOK (boxAt 31 39) (cachedGrid 31 39) base31_39 = true ∧
    basicTree 31 39 base31_39 = true := by
  have h : (initialOK (boxAt 31 39) (cachedGrid 31 39) base31_39 &&
      basicTree 31 39 base31_39) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_39 : Prepared 31 39 := Or.inr ⟨base31_39,init31_39⟩
def base31_40 : Nat := baseWord 31 40
theorem init31_40 : initialOK (boxAt 31 40) (cachedGrid 31 40) base31_40 = true ∧
    basicTree 31 40 base31_40 = true := by
  have h : (initialOK (boxAt 31 40) (cachedGrid 31 40) base31_40 &&
      basicTree 31 40 base31_40) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_40 : Prepared 31 40 := Or.inr ⟨base31_40,init31_40⟩
def base31_41 : Nat := baseWord 31 41
theorem init31_41 : initialOK (boxAt 31 41) (cachedGrid 31 41) base31_41 = true ∧
    basicTree 31 41 base31_41 = true := by
  have h : (initialOK (boxAt 31 41) (cachedGrid 31 41) base31_41 &&
      basicTree 31 41 base31_41) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_41 : Prepared 31 41 := Or.inr ⟨base31_41,init31_41⟩
def base31_42 : Nat := baseWord 31 42
theorem init31_42 : initialOK (boxAt 31 42) (cachedGrid 31 42) base31_42 = true ∧
    basicTree 31 42 base31_42 = true := by
  have h : (initialOK (boxAt 31 42) (cachedGrid 31 42) base31_42 &&
      basicTree 31 42 base31_42) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_42 : Prepared 31 42 := Or.inr ⟨base31_42,init31_42⟩
def base31_43 : Nat := baseWord 31 43
theorem init31_43 : initialOK (boxAt 31 43) (cachedGrid 31 43) base31_43 = true ∧
    basicTree 31 43 base31_43 = true := by
  have h : (initialOK (boxAt 31 43) (cachedGrid 31 43) base31_43 &&
      basicTree 31 43 base31_43) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_43 : Prepared 31 43 := Or.inr ⟨base31_43,init31_43⟩
def base31_44 : Nat := baseWord 31 44
theorem init31_44 : initialOK (boxAt 31 44) (cachedGrid 31 44) base31_44 = true ∧
    basicTree 31 44 base31_44 = true := by
  have h : (initialOK (boxAt 31 44) (cachedGrid 31 44) base31_44 &&
      basicTree 31 44 base31_44) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_44 : Prepared 31 44 := Or.inr ⟨base31_44,init31_44⟩
def base31_45 : Nat := baseWord 31 45
theorem init31_45 : initialOK (boxAt 31 45) (cachedGrid 31 45) base31_45 = true ∧
    basicTree 31 45 base31_45 = true := by
  have h : (initialOK (boxAt 31 45) (cachedGrid 31 45) base31_45 &&
      basicTree 31 45 base31_45) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_45 : Prepared 31 45 := Or.inr ⟨base31_45,init31_45⟩
def base31_46 : Nat := baseWord 31 46
theorem init31_46 : initialOK (boxAt 31 46) (cachedGrid 31 46) base31_46 = true ∧
    basicTree 31 46 base31_46 = true := by
  have h : (initialOK (boxAt 31 46) (cachedGrid 31 46) base31_46 &&
      basicTree 31 46 base31_46) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_46 : Prepared 31 46 := Or.inr ⟨base31_46,init31_46⟩
def base31_47 : Nat := baseWord 31 47
theorem init31_47 : initialOK (boxAt 31 47) (cachedGrid 31 47) base31_47 = true ∧
    basicTree 31 47 base31_47 = true := by
  have h : (initialOK (boxAt 31 47) (cachedGrid 31 47) base31_47 &&
      basicTree 31 47 base31_47) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_47 : Prepared 31 47 := Or.inr ⟨base31_47,init31_47⟩

end Stage8Universal.D512
