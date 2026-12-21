import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_48 : Nat := baseWord 16 48
theorem init16_48 : initialOK (boxAt 16 48) (cachedGrid 16 48) base16_48 = true ∧
    basicTree 16 48 base16_48 = true := by
  have h : (initialOK (boxAt 16 48) (cachedGrid 16 48) base16_48 &&
      basicTree 16 48 base16_48) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_48 : Prepared 16 48 := Or.inr ⟨base16_48,init16_48⟩
def base16_49 : Nat := baseWord 16 49
theorem init16_49 : initialOK (boxAt 16 49) (cachedGrid 16 49) base16_49 = true ∧
    basicTree 16 49 base16_49 = true := by
  have h : (initialOK (boxAt 16 49) (cachedGrid 16 49) base16_49 &&
      basicTree 16 49 base16_49) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_49 : Prepared 16 49 := Or.inr ⟨base16_49,init16_49⟩
def base16_50 : Nat := baseWord 16 50
theorem init16_50 : initialOK (boxAt 16 50) (cachedGrid 16 50) base16_50 = true ∧
    basicTree 16 50 base16_50 = true := by
  have h : (initialOK (boxAt 16 50) (cachedGrid 16 50) base16_50 &&
      basicTree 16 50 base16_50) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_50 : Prepared 16 50 := Or.inr ⟨base16_50,init16_50⟩
def base16_51 : Nat := baseWord 16 51
theorem init16_51 : initialOK (boxAt 16 51) (cachedGrid 16 51) base16_51 = true ∧
    basicTree 16 51 base16_51 = true := by
  have h : (initialOK (boxAt 16 51) (cachedGrid 16 51) base16_51 &&
      basicTree 16 51 base16_51) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_51 : Prepared 16 51 := Or.inr ⟨base16_51,init16_51⟩
def base16_52 : Nat := baseWord 16 52
theorem init16_52 : initialOK (boxAt 16 52) (cachedGrid 16 52) base16_52 = true ∧
    basicTree 16 52 base16_52 = true := by
  have h : (initialOK (boxAt 16 52) (cachedGrid 16 52) base16_52 &&
      basicTree 16 52 base16_52) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_52 : Prepared 16 52 := Or.inr ⟨base16_52,init16_52⟩
def base16_53 : Nat := baseWord 16 53
theorem init16_53 : initialOK (boxAt 16 53) (cachedGrid 16 53) base16_53 = true ∧
    basicTree 16 53 base16_53 = true := by
  have h : (initialOK (boxAt 16 53) (cachedGrid 16 53) base16_53 &&
      basicTree 16 53 base16_53) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_53 : Prepared 16 53 := Or.inr ⟨base16_53,init16_53⟩
def base16_54 : Nat := baseWord 16 54
theorem init16_54 : initialOK (boxAt 16 54) (cachedGrid 16 54) base16_54 = true ∧
    basicTree 16 54 base16_54 = true := by
  have h : (initialOK (boxAt 16 54) (cachedGrid 16 54) base16_54 &&
      basicTree 16 54 base16_54) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_54 : Prepared 16 54 := Or.inr ⟨base16_54,init16_54⟩
def base16_55 : Nat := baseWord 16 55
theorem init16_55 : initialOK (boxAt 16 55) (cachedGrid 16 55) base16_55 = true ∧
    basicTree 16 55 base16_55 = true := by
  have h : (initialOK (boxAt 16 55) (cachedGrid 16 55) base16_55 &&
      basicTree 16 55 base16_55) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_55 : Prepared 16 55 := Or.inr ⟨base16_55,init16_55⟩
def base16_56 : Nat := baseWord 16 56
theorem init16_56 : initialOK (boxAt 16 56) (cachedGrid 16 56) base16_56 = true ∧
    basicTree 16 56 base16_56 = true := by
  have h : (initialOK (boxAt 16 56) (cachedGrid 16 56) base16_56 &&
      basicTree 16 56 base16_56) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_56 : Prepared 16 56 := Or.inr ⟨base16_56,init16_56⟩
def base16_57 : Nat := baseWord 16 57
theorem init16_57 : initialOK (boxAt 16 57) (cachedGrid 16 57) base16_57 = true ∧
    basicTree 16 57 base16_57 = true := by
  have h : (initialOK (boxAt 16 57) (cachedGrid 16 57) base16_57 &&
      basicTree 16 57 base16_57) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_57 : Prepared 16 57 := Or.inr ⟨base16_57,init16_57⟩
def base16_58 : Nat := baseWord 16 58
theorem init16_58 : initialOK (boxAt 16 58) (cachedGrid 16 58) base16_58 = true ∧
    basicTree 16 58 base16_58 = true := by
  have h : (initialOK (boxAt 16 58) (cachedGrid 16 58) base16_58 &&
      basicTree 16 58 base16_58) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_58 : Prepared 16 58 := Or.inr ⟨base16_58,init16_58⟩
def base16_59 : Nat := baseWord 16 59
theorem init16_59 : initialOK (boxAt 16 59) (cachedGrid 16 59) base16_59 = true ∧
    basicTree 16 59 base16_59 = true := by
  have h : (initialOK (boxAt 16 59) (cachedGrid 16 59) base16_59 &&
      basicTree 16 59 base16_59) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_59 : Prepared 16 59 := Or.inr ⟨base16_59,init16_59⟩
def base16_60 : Nat := baseWord 16 60
theorem init16_60 : initialOK (boxAt 16 60) (cachedGrid 16 60) base16_60 = true ∧
    basicTree 16 60 base16_60 = true := by
  have h : (initialOK (boxAt 16 60) (cachedGrid 16 60) base16_60 &&
      basicTree 16 60 base16_60) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_60 : Prepared 16 60 := Or.inr ⟨base16_60,init16_60⟩
def base16_61 : Nat := baseWord 16 61
theorem init16_61 : initialOK (boxAt 16 61) (cachedGrid 16 61) base16_61 = true ∧
    basicTree 16 61 base16_61 = true := by
  have h : (initialOK (boxAt 16 61) (cachedGrid 16 61) base16_61 &&
      basicTree 16 61 base16_61) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_61 : Prepared 16 61 := Or.inr ⟨base16_61,init16_61⟩
def base16_62 : Nat := baseWord 16 62
theorem init16_62 : initialOK (boxAt 16 62) (cachedGrid 16 62) base16_62 = true ∧
    basicTree 16 62 base16_62 = true := by
  have h : (initialOK (boxAt 16 62) (cachedGrid 16 62) base16_62 &&
      basicTree 16 62 base16_62) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_62 : Prepared 16 62 := Or.inr ⟨base16_62,init16_62⟩
def base16_63 : Nat := baseWord 16 63
theorem init16_63 : initialOK (boxAt 16 63) (cachedGrid 16 63) base16_63 = true ∧
    basicTree 16 63 base16_63 = true := by
  have h : (initialOK (boxAt 16 63) (cachedGrid 16 63) base16_63 &&
      basicTree 16 63 base16_63) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_63 : Prepared 16 63 := Or.inr ⟨base16_63,init16_63⟩

end Stage8Universal.D512
