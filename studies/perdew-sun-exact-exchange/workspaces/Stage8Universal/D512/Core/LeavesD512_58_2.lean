import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base58_32 : Nat := baseWord 58 32
theorem init58_32 : initialOK (boxAt 58 32) (cachedGrid 58 32) base58_32 = true ∧
    basicTree 58 32 base58_32 = true := by
  have h : (initialOK (boxAt 58 32) (cachedGrid 58 32) base58_32 &&
      basicTree 58 32 base58_32) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_32 : Prepared 58 32 := Or.inr ⟨base58_32,init58_32⟩
def base58_33 : Nat := baseWord 58 33
theorem init58_33 : initialOK (boxAt 58 33) (cachedGrid 58 33) base58_33 = true ∧
    basicTree 58 33 base58_33 = true := by
  have h : (initialOK (boxAt 58 33) (cachedGrid 58 33) base58_33 &&
      basicTree 58 33 base58_33) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_33 : Prepared 58 33 := Or.inr ⟨base58_33,init58_33⟩
def base58_34 : Nat := baseWord 58 34
theorem init58_34 : initialOK (boxAt 58 34) (cachedGrid 58 34) base58_34 = true ∧
    basicTree 58 34 base58_34 = true := by
  have h : (initialOK (boxAt 58 34) (cachedGrid 58 34) base58_34 &&
      basicTree 58 34 base58_34) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_34 : Prepared 58 34 := Or.inr ⟨base58_34,init58_34⟩
def base58_35 : Nat := baseWord 58 35
theorem init58_35 : initialOK (boxAt 58 35) (cachedGrid 58 35) base58_35 = true ∧
    basicTree 58 35 base58_35 = true := by
  have h : (initialOK (boxAt 58 35) (cachedGrid 58 35) base58_35 &&
      basicTree 58 35 base58_35) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_35 : Prepared 58 35 := Or.inr ⟨base58_35,init58_35⟩
def base58_36 : Nat := baseWord 58 36
theorem init58_36 : initialOK (boxAt 58 36) (cachedGrid 58 36) base58_36 = true ∧
    basicTree 58 36 base58_36 = true := by
  have h : (initialOK (boxAt 58 36) (cachedGrid 58 36) base58_36 &&
      basicTree 58 36 base58_36) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_36 : Prepared 58 36 := Or.inr ⟨base58_36,init58_36⟩
def base58_37 : Nat := baseWord 58 37
theorem init58_37 : initialOK (boxAt 58 37) (cachedGrid 58 37) base58_37 = true ∧
    basicTree 58 37 base58_37 = true := by
  have h : (initialOK (boxAt 58 37) (cachedGrid 58 37) base58_37 &&
      basicTree 58 37 base58_37) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_37 : Prepared 58 37 := Or.inr ⟨base58_37,init58_37⟩
def base58_38 : Nat := baseWord 58 38
theorem init58_38 : initialOK (boxAt 58 38) (cachedGrid 58 38) base58_38 = true ∧
    basicTree 58 38 base58_38 = true := by
  have h : (initialOK (boxAt 58 38) (cachedGrid 58 38) base58_38 &&
      basicTree 58 38 base58_38) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_38 : Prepared 58 38 := Or.inr ⟨base58_38,init58_38⟩
def base58_39 : Nat := baseWord 58 39
theorem init58_39 : initialOK (boxAt 58 39) (cachedGrid 58 39) base58_39 = true ∧
    basicTree 58 39 base58_39 = true := by
  have h : (initialOK (boxAt 58 39) (cachedGrid 58 39) base58_39 &&
      basicTree 58 39 base58_39) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_39 : Prepared 58 39 := Or.inr ⟨base58_39,init58_39⟩
def base58_40 : Nat := baseWord 58 40
theorem init58_40 : initialOK (boxAt 58 40) (cachedGrid 58 40) base58_40 = true ∧
    basicTree 58 40 base58_40 = true := by
  have h : (initialOK (boxAt 58 40) (cachedGrid 58 40) base58_40 &&
      basicTree 58 40 base58_40) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_40 : Prepared 58 40 := Or.inr ⟨base58_40,init58_40⟩
def base58_41 : Nat := baseWord 58 41
theorem init58_41 : initialOK (boxAt 58 41) (cachedGrid 58 41) base58_41 = true ∧
    basicTree 58 41 base58_41 = true := by
  have h : (initialOK (boxAt 58 41) (cachedGrid 58 41) base58_41 &&
      basicTree 58 41 base58_41) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_41 : Prepared 58 41 := Or.inr ⟨base58_41,init58_41⟩
def base58_42 : Nat := baseWord 58 42
theorem init58_42 : initialOK (boxAt 58 42) (cachedGrid 58 42) base58_42 = true ∧
    basicTree 58 42 base58_42 = true := by
  have h : (initialOK (boxAt 58 42) (cachedGrid 58 42) base58_42 &&
      basicTree 58 42 base58_42) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_42 : Prepared 58 42 := Or.inr ⟨base58_42,init58_42⟩
def base58_43 : Nat := baseWord 58 43
theorem init58_43 : initialOK (boxAt 58 43) (cachedGrid 58 43) base58_43 = true ∧
    basicTree 58 43 base58_43 = true := by
  have h : (initialOK (boxAt 58 43) (cachedGrid 58 43) base58_43 &&
      basicTree 58 43 base58_43) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_43 : Prepared 58 43 := Or.inr ⟨base58_43,init58_43⟩
def base58_44 : Nat := baseWord 58 44
theorem init58_44 : initialOK (boxAt 58 44) (cachedGrid 58 44) base58_44 = true ∧
    basicTree 58 44 base58_44 = true := by
  have h : (initialOK (boxAt 58 44) (cachedGrid 58 44) base58_44 &&
      basicTree 58 44 base58_44) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_44 : Prepared 58 44 := Or.inr ⟨base58_44,init58_44⟩
def base58_45 : Nat := baseWord 58 45
theorem init58_45 : initialOK (boxAt 58 45) (cachedGrid 58 45) base58_45 = true ∧
    basicTree 58 45 base58_45 = true := by
  have h : (initialOK (boxAt 58 45) (cachedGrid 58 45) base58_45 &&
      basicTree 58 45 base58_45) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_45 : Prepared 58 45 := Or.inr ⟨base58_45,init58_45⟩
def base58_46 : Nat := baseWord 58 46
theorem init58_46 : initialOK (boxAt 58 46) (cachedGrid 58 46) base58_46 = true ∧
    basicTree 58 46 base58_46 = true := by
  have h : (initialOK (boxAt 58 46) (cachedGrid 58 46) base58_46 &&
      basicTree 58 46 base58_46) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_46 : Prepared 58 46 := Or.inr ⟨base58_46,init58_46⟩
def base58_47 : Nat := baseWord 58 47
theorem init58_47 : initialOK (boxAt 58 47) (cachedGrid 58 47) base58_47 = true ∧
    basicTree 58 47 base58_47 = true := by
  have h : (initialOK (boxAt 58 47) (cachedGrid 58 47) base58_47 &&
      basicTree 58 47 base58_47) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_47 : Prepared 58 47 := Or.inr ⟨base58_47,init58_47⟩

end Stage8Universal.D512
