import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base35_48 : Nat := baseWord 35 48
theorem init35_48 : initialOK (boxAt 35 48) (cachedGrid 35 48) base35_48 = true ∧
    basicTree 35 48 base35_48 = true := by
  have h : (initialOK (boxAt 35 48) (cachedGrid 35 48) base35_48 &&
      basicTree 35 48 base35_48) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_48 : Prepared 35 48 := Or.inr ⟨base35_48,init35_48⟩
def base35_49 : Nat := baseWord 35 49
theorem init35_49 : initialOK (boxAt 35 49) (cachedGrid 35 49) base35_49 = true ∧
    basicTree 35 49 base35_49 = true := by
  have h : (initialOK (boxAt 35 49) (cachedGrid 35 49) base35_49 &&
      basicTree 35 49 base35_49) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_49 : Prepared 35 49 := Or.inr ⟨base35_49,init35_49⟩
def base35_50 : Nat := baseWord 35 50
theorem init35_50 : initialOK (boxAt 35 50) (cachedGrid 35 50) base35_50 = true ∧
    basicTree 35 50 base35_50 = true := by
  have h : (initialOK (boxAt 35 50) (cachedGrid 35 50) base35_50 &&
      basicTree 35 50 base35_50) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_50 : Prepared 35 50 := Or.inr ⟨base35_50,init35_50⟩
def base35_51 : Nat := baseWord 35 51
theorem init35_51 : initialOK (boxAt 35 51) (cachedGrid 35 51) base35_51 = true ∧
    basicTree 35 51 base35_51 = true := by
  have h : (initialOK (boxAt 35 51) (cachedGrid 35 51) base35_51 &&
      basicTree 35 51 base35_51) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_51 : Prepared 35 51 := Or.inr ⟨base35_51,init35_51⟩
def base35_52 : Nat := baseWord 35 52
theorem init35_52 : initialOK (boxAt 35 52) (cachedGrid 35 52) base35_52 = true ∧
    basicTree 35 52 base35_52 = true := by
  have h : (initialOK (boxAt 35 52) (cachedGrid 35 52) base35_52 &&
      basicTree 35 52 base35_52) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_52 : Prepared 35 52 := Or.inr ⟨base35_52,init35_52⟩
def base35_53 : Nat := baseWord 35 53
theorem init35_53 : initialOK (boxAt 35 53) (cachedGrid 35 53) base35_53 = true ∧
    basicTree 35 53 base35_53 = true := by
  have h : (initialOK (boxAt 35 53) (cachedGrid 35 53) base35_53 &&
      basicTree 35 53 base35_53) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_53 : Prepared 35 53 := Or.inr ⟨base35_53,init35_53⟩
def base35_54 : Nat := baseWord 35 54
theorem init35_54 : initialOK (boxAt 35 54) (cachedGrid 35 54) base35_54 = true ∧
    basicTree 35 54 base35_54 = true := by
  have h : (initialOK (boxAt 35 54) (cachedGrid 35 54) base35_54 &&
      basicTree 35 54 base35_54) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_54 : Prepared 35 54 := Or.inr ⟨base35_54,init35_54⟩
def base35_55 : Nat := baseWord 35 55
theorem init35_55 : initialOK (boxAt 35 55) (cachedGrid 35 55) base35_55 = true ∧
    basicTree 35 55 base35_55 = true := by
  have h : (initialOK (boxAt 35 55) (cachedGrid 35 55) base35_55 &&
      basicTree 35 55 base35_55) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_55 : Prepared 35 55 := Or.inr ⟨base35_55,init35_55⟩
def base35_56 : Nat := baseWord 35 56
theorem init35_56 : initialOK (boxAt 35 56) (cachedGrid 35 56) base35_56 = true ∧
    basicTree 35 56 base35_56 = true := by
  have h : (initialOK (boxAt 35 56) (cachedGrid 35 56) base35_56 &&
      basicTree 35 56 base35_56) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_56 : Prepared 35 56 := Or.inr ⟨base35_56,init35_56⟩
def base35_57 : Nat := baseWord 35 57
theorem init35_57 : initialOK (boxAt 35 57) (cachedGrid 35 57) base35_57 = true ∧
    basicTree 35 57 base35_57 = true := by
  have h : (initialOK (boxAt 35 57) (cachedGrid 35 57) base35_57 &&
      basicTree 35 57 base35_57) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_57 : Prepared 35 57 := Or.inr ⟨base35_57,init35_57⟩
def base35_58 : Nat := baseWord 35 58
theorem init35_58 : initialOK (boxAt 35 58) (cachedGrid 35 58) base35_58 = true ∧
    basicTree 35 58 base35_58 = true := by
  have h : (initialOK (boxAt 35 58) (cachedGrid 35 58) base35_58 &&
      basicTree 35 58 base35_58) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_58 : Prepared 35 58 := Or.inr ⟨base35_58,init35_58⟩
def base35_59 : Nat := baseWord 35 59
theorem init35_59 : initialOK (boxAt 35 59) (cachedGrid 35 59) base35_59 = true ∧
    basicTree 35 59 base35_59 = true := by
  have h : (initialOK (boxAt 35 59) (cachedGrid 35 59) base35_59 &&
      basicTree 35 59 base35_59) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_59 : Prepared 35 59 := Or.inr ⟨base35_59,init35_59⟩
def base35_60 : Nat := baseWord 35 60
theorem init35_60 : initialOK (boxAt 35 60) (cachedGrid 35 60) base35_60 = true ∧
    basicTree 35 60 base35_60 = true := by
  have h : (initialOK (boxAt 35 60) (cachedGrid 35 60) base35_60 &&
      basicTree 35 60 base35_60) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_60 : Prepared 35 60 := Or.inr ⟨base35_60,init35_60⟩
def base35_61 : Nat := baseWord 35 61
theorem init35_61 : initialOK (boxAt 35 61) (cachedGrid 35 61) base35_61 = true ∧
    basicTree 35 61 base35_61 = true := by
  have h : (initialOK (boxAt 35 61) (cachedGrid 35 61) base35_61 &&
      basicTree 35 61 base35_61) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_61 : Prepared 35 61 := Or.inr ⟨base35_61,init35_61⟩
def base35_62 : Nat := baseWord 35 62
theorem init35_62 : initialOK (boxAt 35 62) (cachedGrid 35 62) base35_62 = true ∧
    basicTree 35 62 base35_62 = true := by
  have h : (initialOK (boxAt 35 62) (cachedGrid 35 62) base35_62 &&
      basicTree 35 62 base35_62) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_62 : Prepared 35 62 := Or.inr ⟨base35_62,init35_62⟩
def base35_63 : Nat := baseWord 35 63
theorem init35_63 : initialOK (boxAt 35 63) (cachedGrid 35 63) base35_63 = true ∧
    basicTree 35 63 base35_63 = true := by
  have h : (initialOK (boxAt 35 63) (cachedGrid 35 63) base35_63 &&
      basicTree 35 63 base35_63) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_63 : Prepared 35 63 := Or.inr ⟨base35_63,init35_63⟩

end Stage8Universal.D512
