import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base32_32 : Nat := baseWord 32 32
theorem init32_32 : initialOK (boxAt 32 32) (cachedGrid 32 32) base32_32 = true ∧
    basicTree 32 32 base32_32 = true := by
  have h : (initialOK (boxAt 32 32) (cachedGrid 32 32) base32_32 &&
      basicTree 32 32 base32_32) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_32 : Prepared 32 32 := Or.inr ⟨base32_32,init32_32⟩
def base32_33 : Nat := baseWord 32 33
theorem init32_33 : initialOK (boxAt 32 33) (cachedGrid 32 33) base32_33 = true ∧
    basicTree 32 33 base32_33 = true := by
  have h : (initialOK (boxAt 32 33) (cachedGrid 32 33) base32_33 &&
      basicTree 32 33 base32_33) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_33 : Prepared 32 33 := Or.inr ⟨base32_33,init32_33⟩
def base32_34 : Nat := baseWord 32 34
theorem init32_34 : initialOK (boxAt 32 34) (cachedGrid 32 34) base32_34 = true ∧
    basicTree 32 34 base32_34 = true := by
  have h : (initialOK (boxAt 32 34) (cachedGrid 32 34) base32_34 &&
      basicTree 32 34 base32_34) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_34 : Prepared 32 34 := Or.inr ⟨base32_34,init32_34⟩
def base32_35 : Nat := baseWord 32 35
theorem init32_35 : initialOK (boxAt 32 35) (cachedGrid 32 35) base32_35 = true ∧
    basicTree 32 35 base32_35 = true := by
  have h : (initialOK (boxAt 32 35) (cachedGrid 32 35) base32_35 &&
      basicTree 32 35 base32_35) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_35 : Prepared 32 35 := Or.inr ⟨base32_35,init32_35⟩
def base32_36 : Nat := baseWord 32 36
theorem init32_36 : initialOK (boxAt 32 36) (cachedGrid 32 36) base32_36 = true ∧
    basicTree 32 36 base32_36 = true := by
  have h : (initialOK (boxAt 32 36) (cachedGrid 32 36) base32_36 &&
      basicTree 32 36 base32_36) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_36 : Prepared 32 36 := Or.inr ⟨base32_36,init32_36⟩
def base32_37 : Nat := baseWord 32 37
theorem init32_37 : initialOK (boxAt 32 37) (cachedGrid 32 37) base32_37 = true ∧
    basicTree 32 37 base32_37 = true := by
  have h : (initialOK (boxAt 32 37) (cachedGrid 32 37) base32_37 &&
      basicTree 32 37 base32_37) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_37 : Prepared 32 37 := Or.inr ⟨base32_37,init32_37⟩
def base32_38 : Nat := baseWord 32 38
theorem init32_38 : initialOK (boxAt 32 38) (cachedGrid 32 38) base32_38 = true ∧
    basicTree 32 38 base32_38 = true := by
  have h : (initialOK (boxAt 32 38) (cachedGrid 32 38) base32_38 &&
      basicTree 32 38 base32_38) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_38 : Prepared 32 38 := Or.inr ⟨base32_38,init32_38⟩
def base32_39 : Nat := baseWord 32 39
theorem init32_39 : initialOK (boxAt 32 39) (cachedGrid 32 39) base32_39 = true ∧
    basicTree 32 39 base32_39 = true := by
  have h : (initialOK (boxAt 32 39) (cachedGrid 32 39) base32_39 &&
      basicTree 32 39 base32_39) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_39 : Prepared 32 39 := Or.inr ⟨base32_39,init32_39⟩
def base32_40 : Nat := baseWord 32 40
theorem init32_40 : initialOK (boxAt 32 40) (cachedGrid 32 40) base32_40 = true ∧
    basicTree 32 40 base32_40 = true := by
  have h : (initialOK (boxAt 32 40) (cachedGrid 32 40) base32_40 &&
      basicTree 32 40 base32_40) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_40 : Prepared 32 40 := Or.inr ⟨base32_40,init32_40⟩
def base32_41 : Nat := baseWord 32 41
theorem init32_41 : initialOK (boxAt 32 41) (cachedGrid 32 41) base32_41 = true ∧
    basicTree 32 41 base32_41 = true := by
  have h : (initialOK (boxAt 32 41) (cachedGrid 32 41) base32_41 &&
      basicTree 32 41 base32_41) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_41 : Prepared 32 41 := Or.inr ⟨base32_41,init32_41⟩
def base32_42 : Nat := baseWord 32 42
theorem init32_42 : initialOK (boxAt 32 42) (cachedGrid 32 42) base32_42 = true ∧
    basicTree 32 42 base32_42 = true := by
  have h : (initialOK (boxAt 32 42) (cachedGrid 32 42) base32_42 &&
      basicTree 32 42 base32_42) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_42 : Prepared 32 42 := Or.inr ⟨base32_42,init32_42⟩
def base32_43 : Nat := baseWord 32 43
theorem init32_43 : initialOK (boxAt 32 43) (cachedGrid 32 43) base32_43 = true ∧
    basicTree 32 43 base32_43 = true := by
  have h : (initialOK (boxAt 32 43) (cachedGrid 32 43) base32_43 &&
      basicTree 32 43 base32_43) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_43 : Prepared 32 43 := Or.inr ⟨base32_43,init32_43⟩
def base32_44 : Nat := baseWord 32 44
theorem init32_44 : initialOK (boxAt 32 44) (cachedGrid 32 44) base32_44 = true ∧
    basicTree 32 44 base32_44 = true := by
  have h : (initialOK (boxAt 32 44) (cachedGrid 32 44) base32_44 &&
      basicTree 32 44 base32_44) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_44 : Prepared 32 44 := Or.inr ⟨base32_44,init32_44⟩
def base32_45 : Nat := baseWord 32 45
theorem init32_45 : initialOK (boxAt 32 45) (cachedGrid 32 45) base32_45 = true ∧
    basicTree 32 45 base32_45 = true := by
  have h : (initialOK (boxAt 32 45) (cachedGrid 32 45) base32_45 &&
      basicTree 32 45 base32_45) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_45 : Prepared 32 45 := Or.inr ⟨base32_45,init32_45⟩
def base32_46 : Nat := baseWord 32 46
theorem init32_46 : initialOK (boxAt 32 46) (cachedGrid 32 46) base32_46 = true ∧
    basicTree 32 46 base32_46 = true := by
  have h : (initialOK (boxAt 32 46) (cachedGrid 32 46) base32_46 &&
      basicTree 32 46 base32_46) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_46 : Prepared 32 46 := Or.inr ⟨base32_46,init32_46⟩
def base32_47 : Nat := baseWord 32 47
theorem init32_47 : initialOK (boxAt 32 47) (cachedGrid 32 47) base32_47 = true ∧
    basicTree 32 47 base32_47 = true := by
  have h : (initialOK (boxAt 32 47) (cachedGrid 32 47) base32_47 &&
      basicTree 32 47 base32_47) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_47 : Prepared 32 47 := Or.inr ⟨base32_47,init32_47⟩

end Stage8Universal.D512
