import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base27_32 : Nat := baseWord 27 32
theorem init27_32 : initialOK (boxAt 27 32) (cachedGrid 27 32) base27_32 = true ∧
    basicTree 27 32 base27_32 = true := by
  have h : (initialOK (boxAt 27 32) (cachedGrid 27 32) base27_32 &&
      basicTree 27 32 base27_32) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_32 : Prepared 27 32 := Or.inr ⟨base27_32,init27_32⟩
def base27_33 : Nat := baseWord 27 33
theorem init27_33 : initialOK (boxAt 27 33) (cachedGrid 27 33) base27_33 = true ∧
    basicTree 27 33 base27_33 = true := by
  have h : (initialOK (boxAt 27 33) (cachedGrid 27 33) base27_33 &&
      basicTree 27 33 base27_33) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_33 : Prepared 27 33 := Or.inr ⟨base27_33,init27_33⟩
def base27_34 : Nat := baseWord 27 34
theorem init27_34 : initialOK (boxAt 27 34) (cachedGrid 27 34) base27_34 = true ∧
    basicTree 27 34 base27_34 = true := by
  have h : (initialOK (boxAt 27 34) (cachedGrid 27 34) base27_34 &&
      basicTree 27 34 base27_34) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_34 : Prepared 27 34 := Or.inr ⟨base27_34,init27_34⟩
def base27_35 : Nat := baseWord 27 35
theorem init27_35 : initialOK (boxAt 27 35) (cachedGrid 27 35) base27_35 = true ∧
    basicTree 27 35 base27_35 = true := by
  have h : (initialOK (boxAt 27 35) (cachedGrid 27 35) base27_35 &&
      basicTree 27 35 base27_35) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_35 : Prepared 27 35 := Or.inr ⟨base27_35,init27_35⟩
def base27_36 : Nat := baseWord 27 36
theorem init27_36 : initialOK (boxAt 27 36) (cachedGrid 27 36) base27_36 = true ∧
    basicTree 27 36 base27_36 = true := by
  have h : (initialOK (boxAt 27 36) (cachedGrid 27 36) base27_36 &&
      basicTree 27 36 base27_36) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_36 : Prepared 27 36 := Or.inr ⟨base27_36,init27_36⟩
def base27_37 : Nat := baseWord 27 37
theorem init27_37 : initialOK (boxAt 27 37) (cachedGrid 27 37) base27_37 = true ∧
    basicTree 27 37 base27_37 = true := by
  have h : (initialOK (boxAt 27 37) (cachedGrid 27 37) base27_37 &&
      basicTree 27 37 base27_37) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_37 : Prepared 27 37 := Or.inr ⟨base27_37,init27_37⟩
def base27_38 : Nat := baseWord 27 38
theorem init27_38 : initialOK (boxAt 27 38) (cachedGrid 27 38) base27_38 = true ∧
    basicTree 27 38 base27_38 = true := by
  have h : (initialOK (boxAt 27 38) (cachedGrid 27 38) base27_38 &&
      basicTree 27 38 base27_38) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_38 : Prepared 27 38 := Or.inr ⟨base27_38,init27_38⟩
def base27_39 : Nat := baseWord 27 39
theorem init27_39 : initialOK (boxAt 27 39) (cachedGrid 27 39) base27_39 = true ∧
    basicTree 27 39 base27_39 = true := by
  have h : (initialOK (boxAt 27 39) (cachedGrid 27 39) base27_39 &&
      basicTree 27 39 base27_39) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_39 : Prepared 27 39 := Or.inr ⟨base27_39,init27_39⟩
def base27_40 : Nat := baseWord 27 40
theorem init27_40 : initialOK (boxAt 27 40) (cachedGrid 27 40) base27_40 = true ∧
    basicTree 27 40 base27_40 = true := by
  have h : (initialOK (boxAt 27 40) (cachedGrid 27 40) base27_40 &&
      basicTree 27 40 base27_40) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_40 : Prepared 27 40 := Or.inr ⟨base27_40,init27_40⟩
def base27_41 : Nat := baseWord 27 41
theorem init27_41 : initialOK (boxAt 27 41) (cachedGrid 27 41) base27_41 = true ∧
    basicTree 27 41 base27_41 = true := by
  have h : (initialOK (boxAt 27 41) (cachedGrid 27 41) base27_41 &&
      basicTree 27 41 base27_41) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_41 : Prepared 27 41 := Or.inr ⟨base27_41,init27_41⟩
def base27_42 : Nat := baseWord 27 42
theorem init27_42 : initialOK (boxAt 27 42) (cachedGrid 27 42) base27_42 = true ∧
    basicTree 27 42 base27_42 = true := by
  have h : (initialOK (boxAt 27 42) (cachedGrid 27 42) base27_42 &&
      basicTree 27 42 base27_42) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_42 : Prepared 27 42 := Or.inr ⟨base27_42,init27_42⟩
def base27_43 : Nat := baseWord 27 43
theorem init27_43 : initialOK (boxAt 27 43) (cachedGrid 27 43) base27_43 = true ∧
    basicTree 27 43 base27_43 = true := by
  have h : (initialOK (boxAt 27 43) (cachedGrid 27 43) base27_43 &&
      basicTree 27 43 base27_43) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_43 : Prepared 27 43 := Or.inr ⟨base27_43,init27_43⟩
def base27_44 : Nat := baseWord 27 44
theorem init27_44 : initialOK (boxAt 27 44) (cachedGrid 27 44) base27_44 = true ∧
    basicTree 27 44 base27_44 = true := by
  have h : (initialOK (boxAt 27 44) (cachedGrid 27 44) base27_44 &&
      basicTree 27 44 base27_44) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_44 : Prepared 27 44 := Or.inr ⟨base27_44,init27_44⟩
def base27_45 : Nat := baseWord 27 45
theorem init27_45 : initialOK (boxAt 27 45) (cachedGrid 27 45) base27_45 = true ∧
    basicTree 27 45 base27_45 = true := by
  have h : (initialOK (boxAt 27 45) (cachedGrid 27 45) base27_45 &&
      basicTree 27 45 base27_45) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_45 : Prepared 27 45 := Or.inr ⟨base27_45,init27_45⟩
def base27_46 : Nat := baseWord 27 46
theorem init27_46 : initialOK (boxAt 27 46) (cachedGrid 27 46) base27_46 = true ∧
    basicTree 27 46 base27_46 = true := by
  have h : (initialOK (boxAt 27 46) (cachedGrid 27 46) base27_46 &&
      basicTree 27 46 base27_46) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_46 : Prepared 27 46 := Or.inr ⟨base27_46,init27_46⟩
def base27_47 : Nat := baseWord 27 47
theorem init27_47 : initialOK (boxAt 27 47) (cachedGrid 27 47) base27_47 = true ∧
    basicTree 27 47 base27_47 = true := by
  have h : (initialOK (boxAt 27 47) (cachedGrid 27 47) base27_47 &&
      basicTree 27 47 base27_47) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_47 : Prepared 27 47 := Or.inr ⟨base27_47,init27_47⟩

end Stage8Universal.D512
