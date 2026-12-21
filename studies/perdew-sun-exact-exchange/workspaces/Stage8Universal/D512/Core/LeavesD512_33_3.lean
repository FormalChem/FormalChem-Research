import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base33_48 : Nat := baseWord 33 48
theorem init33_48 : initialOK (boxAt 33 48) (cachedGrid 33 48) base33_48 = true ∧
    basicTree 33 48 base33_48 = true := by
  have h : (initialOK (boxAt 33 48) (cachedGrid 33 48) base33_48 &&
      basicTree 33 48 base33_48) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_48 : Prepared 33 48 := Or.inr ⟨base33_48,init33_48⟩
def base33_49 : Nat := baseWord 33 49
theorem init33_49 : initialOK (boxAt 33 49) (cachedGrid 33 49) base33_49 = true ∧
    basicTree 33 49 base33_49 = true := by
  have h : (initialOK (boxAt 33 49) (cachedGrid 33 49) base33_49 &&
      basicTree 33 49 base33_49) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_49 : Prepared 33 49 := Or.inr ⟨base33_49,init33_49⟩
def base33_50 : Nat := baseWord 33 50
theorem init33_50 : initialOK (boxAt 33 50) (cachedGrid 33 50) base33_50 = true ∧
    basicTree 33 50 base33_50 = true := by
  have h : (initialOK (boxAt 33 50) (cachedGrid 33 50) base33_50 &&
      basicTree 33 50 base33_50) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_50 : Prepared 33 50 := Or.inr ⟨base33_50,init33_50⟩
def base33_51 : Nat := baseWord 33 51
theorem init33_51 : initialOK (boxAt 33 51) (cachedGrid 33 51) base33_51 = true ∧
    basicTree 33 51 base33_51 = true := by
  have h : (initialOK (boxAt 33 51) (cachedGrid 33 51) base33_51 &&
      basicTree 33 51 base33_51) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_51 : Prepared 33 51 := Or.inr ⟨base33_51,init33_51⟩
def base33_52 : Nat := baseWord 33 52
theorem init33_52 : initialOK (boxAt 33 52) (cachedGrid 33 52) base33_52 = true ∧
    basicTree 33 52 base33_52 = true := by
  have h : (initialOK (boxAt 33 52) (cachedGrid 33 52) base33_52 &&
      basicTree 33 52 base33_52) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_52 : Prepared 33 52 := Or.inr ⟨base33_52,init33_52⟩
def base33_53 : Nat := baseWord 33 53
theorem init33_53 : initialOK (boxAt 33 53) (cachedGrid 33 53) base33_53 = true ∧
    basicTree 33 53 base33_53 = true := by
  have h : (initialOK (boxAt 33 53) (cachedGrid 33 53) base33_53 &&
      basicTree 33 53 base33_53) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_53 : Prepared 33 53 := Or.inr ⟨base33_53,init33_53⟩
def base33_54 : Nat := baseWord 33 54
theorem init33_54 : initialOK (boxAt 33 54) (cachedGrid 33 54) base33_54 = true ∧
    basicTree 33 54 base33_54 = true := by
  have h : (initialOK (boxAt 33 54) (cachedGrid 33 54) base33_54 &&
      basicTree 33 54 base33_54) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_54 : Prepared 33 54 := Or.inr ⟨base33_54,init33_54⟩
def base33_55 : Nat := baseWord 33 55
theorem init33_55 : initialOK (boxAt 33 55) (cachedGrid 33 55) base33_55 = true ∧
    basicTree 33 55 base33_55 = true := by
  have h : (initialOK (boxAt 33 55) (cachedGrid 33 55) base33_55 &&
      basicTree 33 55 base33_55) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_55 : Prepared 33 55 := Or.inr ⟨base33_55,init33_55⟩
def base33_56 : Nat := baseWord 33 56
theorem init33_56 : initialOK (boxAt 33 56) (cachedGrid 33 56) base33_56 = true ∧
    basicTree 33 56 base33_56 = true := by
  have h : (initialOK (boxAt 33 56) (cachedGrid 33 56) base33_56 &&
      basicTree 33 56 base33_56) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_56 : Prepared 33 56 := Or.inr ⟨base33_56,init33_56⟩
def base33_57 : Nat := baseWord 33 57
theorem init33_57 : initialOK (boxAt 33 57) (cachedGrid 33 57) base33_57 = true ∧
    basicTree 33 57 base33_57 = true := by
  have h : (initialOK (boxAt 33 57) (cachedGrid 33 57) base33_57 &&
      basicTree 33 57 base33_57) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_57 : Prepared 33 57 := Or.inr ⟨base33_57,init33_57⟩
def base33_58 : Nat := baseWord 33 58
theorem init33_58 : initialOK (boxAt 33 58) (cachedGrid 33 58) base33_58 = true ∧
    basicTree 33 58 base33_58 = true := by
  have h : (initialOK (boxAt 33 58) (cachedGrid 33 58) base33_58 &&
      basicTree 33 58 base33_58) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_58 : Prepared 33 58 := Or.inr ⟨base33_58,init33_58⟩
def base33_59 : Nat := baseWord 33 59
theorem init33_59 : initialOK (boxAt 33 59) (cachedGrid 33 59) base33_59 = true ∧
    basicTree 33 59 base33_59 = true := by
  have h : (initialOK (boxAt 33 59) (cachedGrid 33 59) base33_59 &&
      basicTree 33 59 base33_59) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_59 : Prepared 33 59 := Or.inr ⟨base33_59,init33_59⟩
def base33_60 : Nat := baseWord 33 60
theorem init33_60 : initialOK (boxAt 33 60) (cachedGrid 33 60) base33_60 = true ∧
    basicTree 33 60 base33_60 = true := by
  have h : (initialOK (boxAt 33 60) (cachedGrid 33 60) base33_60 &&
      basicTree 33 60 base33_60) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_60 : Prepared 33 60 := Or.inr ⟨base33_60,init33_60⟩
def base33_61 : Nat := baseWord 33 61
theorem init33_61 : initialOK (boxAt 33 61) (cachedGrid 33 61) base33_61 = true ∧
    basicTree 33 61 base33_61 = true := by
  have h : (initialOK (boxAt 33 61) (cachedGrid 33 61) base33_61 &&
      basicTree 33 61 base33_61) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_61 : Prepared 33 61 := Or.inr ⟨base33_61,init33_61⟩
def base33_62 : Nat := baseWord 33 62
theorem init33_62 : initialOK (boxAt 33 62) (cachedGrid 33 62) base33_62 = true ∧
    basicTree 33 62 base33_62 = true := by
  have h : (initialOK (boxAt 33 62) (cachedGrid 33 62) base33_62 &&
      basicTree 33 62 base33_62) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_62 : Prepared 33 62 := Or.inr ⟨base33_62,init33_62⟩
def base33_63 : Nat := baseWord 33 63
theorem init33_63 : initialOK (boxAt 33 63) (cachedGrid 33 63) base33_63 = true ∧
    basicTree 33 63 base33_63 = true := by
  have h : (initialOK (boxAt 33 63) (cachedGrid 33 63) base33_63 &&
      basicTree 33 63 base33_63) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_63 : Prepared 33 63 := Or.inr ⟨base33_63,init33_63⟩

end Stage8Universal.D512
