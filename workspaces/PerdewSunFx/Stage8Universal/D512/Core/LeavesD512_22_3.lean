import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_48 : Nat := baseWord 22 48
theorem init22_48 : initialOK (boxAt 22 48) (cachedGrid 22 48) base22_48 = true ∧
    basicTree 22 48 base22_48 = true := by
  have h : (initialOK (boxAt 22 48) (cachedGrid 22 48) base22_48 &&
      basicTree 22 48 base22_48) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_48 : Prepared 22 48 := Or.inr ⟨base22_48,init22_48⟩
def base22_49 : Nat := baseWord 22 49
theorem init22_49 : initialOK (boxAt 22 49) (cachedGrid 22 49) base22_49 = true ∧
    basicTree 22 49 base22_49 = true := by
  have h : (initialOK (boxAt 22 49) (cachedGrid 22 49) base22_49 &&
      basicTree 22 49 base22_49) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_49 : Prepared 22 49 := Or.inr ⟨base22_49,init22_49⟩
def base22_50 : Nat := baseWord 22 50
theorem init22_50 : initialOK (boxAt 22 50) (cachedGrid 22 50) base22_50 = true ∧
    basicTree 22 50 base22_50 = true := by
  have h : (initialOK (boxAt 22 50) (cachedGrid 22 50) base22_50 &&
      basicTree 22 50 base22_50) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_50 : Prepared 22 50 := Or.inr ⟨base22_50,init22_50⟩
def base22_51 : Nat := baseWord 22 51
theorem init22_51 : initialOK (boxAt 22 51) (cachedGrid 22 51) base22_51 = true ∧
    basicTree 22 51 base22_51 = true := by
  have h : (initialOK (boxAt 22 51) (cachedGrid 22 51) base22_51 &&
      basicTree 22 51 base22_51) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_51 : Prepared 22 51 := Or.inr ⟨base22_51,init22_51⟩
def base22_52 : Nat := baseWord 22 52
theorem init22_52 : initialOK (boxAt 22 52) (cachedGrid 22 52) base22_52 = true ∧
    basicTree 22 52 base22_52 = true := by
  have h : (initialOK (boxAt 22 52) (cachedGrid 22 52) base22_52 &&
      basicTree 22 52 base22_52) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_52 : Prepared 22 52 := Or.inr ⟨base22_52,init22_52⟩
def base22_53 : Nat := baseWord 22 53
theorem init22_53 : initialOK (boxAt 22 53) (cachedGrid 22 53) base22_53 = true ∧
    basicTree 22 53 base22_53 = true := by
  have h : (initialOK (boxAt 22 53) (cachedGrid 22 53) base22_53 &&
      basicTree 22 53 base22_53) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_53 : Prepared 22 53 := Or.inr ⟨base22_53,init22_53⟩
def base22_54 : Nat := baseWord 22 54
theorem init22_54 : initialOK (boxAt 22 54) (cachedGrid 22 54) base22_54 = true ∧
    basicTree 22 54 base22_54 = true := by
  have h : (initialOK (boxAt 22 54) (cachedGrid 22 54) base22_54 &&
      basicTree 22 54 base22_54) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_54 : Prepared 22 54 := Or.inr ⟨base22_54,init22_54⟩
def base22_55 : Nat := baseWord 22 55
theorem init22_55 : initialOK (boxAt 22 55) (cachedGrid 22 55) base22_55 = true ∧
    basicTree 22 55 base22_55 = true := by
  have h : (initialOK (boxAt 22 55) (cachedGrid 22 55) base22_55 &&
      basicTree 22 55 base22_55) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_55 : Prepared 22 55 := Or.inr ⟨base22_55,init22_55⟩
def base22_56 : Nat := baseWord 22 56
theorem init22_56 : initialOK (boxAt 22 56) (cachedGrid 22 56) base22_56 = true ∧
    basicTree 22 56 base22_56 = true := by
  have h : (initialOK (boxAt 22 56) (cachedGrid 22 56) base22_56 &&
      basicTree 22 56 base22_56) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_56 : Prepared 22 56 := Or.inr ⟨base22_56,init22_56⟩
def base22_57 : Nat := baseWord 22 57
theorem init22_57 : initialOK (boxAt 22 57) (cachedGrid 22 57) base22_57 = true ∧
    basicTree 22 57 base22_57 = true := by
  have h : (initialOK (boxAt 22 57) (cachedGrid 22 57) base22_57 &&
      basicTree 22 57 base22_57) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_57 : Prepared 22 57 := Or.inr ⟨base22_57,init22_57⟩
def base22_58 : Nat := baseWord 22 58
theorem init22_58 : initialOK (boxAt 22 58) (cachedGrid 22 58) base22_58 = true ∧
    basicTree 22 58 base22_58 = true := by
  have h : (initialOK (boxAt 22 58) (cachedGrid 22 58) base22_58 &&
      basicTree 22 58 base22_58) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_58 : Prepared 22 58 := Or.inr ⟨base22_58,init22_58⟩
def base22_59 : Nat := baseWord 22 59
theorem init22_59 : initialOK (boxAt 22 59) (cachedGrid 22 59) base22_59 = true ∧
    basicTree 22 59 base22_59 = true := by
  have h : (initialOK (boxAt 22 59) (cachedGrid 22 59) base22_59 &&
      basicTree 22 59 base22_59) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_59 : Prepared 22 59 := Or.inr ⟨base22_59,init22_59⟩
def base22_60 : Nat := baseWord 22 60
theorem init22_60 : initialOK (boxAt 22 60) (cachedGrid 22 60) base22_60 = true ∧
    basicTree 22 60 base22_60 = true := by
  have h : (initialOK (boxAt 22 60) (cachedGrid 22 60) base22_60 &&
      basicTree 22 60 base22_60) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_60 : Prepared 22 60 := Or.inr ⟨base22_60,init22_60⟩
def base22_61 : Nat := baseWord 22 61
theorem init22_61 : initialOK (boxAt 22 61) (cachedGrid 22 61) base22_61 = true ∧
    basicTree 22 61 base22_61 = true := by
  have h : (initialOK (boxAt 22 61) (cachedGrid 22 61) base22_61 &&
      basicTree 22 61 base22_61) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_61 : Prepared 22 61 := Or.inr ⟨base22_61,init22_61⟩
def base22_62 : Nat := baseWord 22 62
theorem init22_62 : initialOK (boxAt 22 62) (cachedGrid 22 62) base22_62 = true ∧
    basicTree 22 62 base22_62 = true := by
  have h : (initialOK (boxAt 22 62) (cachedGrid 22 62) base22_62 &&
      basicTree 22 62 base22_62) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_62 : Prepared 22 62 := Or.inr ⟨base22_62,init22_62⟩
def base22_63 : Nat := baseWord 22 63
theorem init22_63 : initialOK (boxAt 22 63) (cachedGrid 22 63) base22_63 = true ∧
    basicTree 22 63 base22_63 = true := by
  have h : (initialOK (boxAt 22 63) (cachedGrid 22 63) base22_63 &&
      basicTree 22 63 base22_63) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_63 : Prepared 22 63 := Or.inr ⟨base22_63,init22_63⟩

end Stage8Universal.D512
