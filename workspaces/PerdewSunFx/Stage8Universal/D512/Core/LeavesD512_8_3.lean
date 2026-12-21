import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_48 : Nat := baseWord 8 48
theorem init8_48 : initialOK (boxAt 8 48) (cachedGrid 8 48) base8_48 = true ∧
    basicTree 8 48 base8_48 = true := by
  have h : (initialOK (boxAt 8 48) (cachedGrid 8 48) base8_48 &&
      basicTree 8 48 base8_48) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_48 : Prepared 8 48 := Or.inr ⟨base8_48,init8_48⟩
def base8_49 : Nat := baseWord 8 49
theorem init8_49 : initialOK (boxAt 8 49) (cachedGrid 8 49) base8_49 = true ∧
    basicTree 8 49 base8_49 = true := by
  have h : (initialOK (boxAt 8 49) (cachedGrid 8 49) base8_49 &&
      basicTree 8 49 base8_49) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_49 : Prepared 8 49 := Or.inr ⟨base8_49,init8_49⟩
def base8_50 : Nat := baseWord 8 50
theorem init8_50 : initialOK (boxAt 8 50) (cachedGrid 8 50) base8_50 = true ∧
    basicTree 8 50 base8_50 = true := by
  have h : (initialOK (boxAt 8 50) (cachedGrid 8 50) base8_50 &&
      basicTree 8 50 base8_50) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_50 : Prepared 8 50 := Or.inr ⟨base8_50,init8_50⟩
def base8_51 : Nat := baseWord 8 51
theorem init8_51 : initialOK (boxAt 8 51) (cachedGrid 8 51) base8_51 = true ∧
    basicTree 8 51 base8_51 = true := by
  have h : (initialOK (boxAt 8 51) (cachedGrid 8 51) base8_51 &&
      basicTree 8 51 base8_51) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_51 : Prepared 8 51 := Or.inr ⟨base8_51,init8_51⟩
def base8_52 : Nat := baseWord 8 52
theorem init8_52 : initialOK (boxAt 8 52) (cachedGrid 8 52) base8_52 = true ∧
    basicTree 8 52 base8_52 = true := by
  have h : (initialOK (boxAt 8 52) (cachedGrid 8 52) base8_52 &&
      basicTree 8 52 base8_52) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_52 : Prepared 8 52 := Or.inr ⟨base8_52,init8_52⟩
def base8_53 : Nat := baseWord 8 53
theorem init8_53 : initialOK (boxAt 8 53) (cachedGrid 8 53) base8_53 = true ∧
    basicTree 8 53 base8_53 = true := by
  have h : (initialOK (boxAt 8 53) (cachedGrid 8 53) base8_53 &&
      basicTree 8 53 base8_53) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_53 : Prepared 8 53 := Or.inr ⟨base8_53,init8_53⟩
def base8_54 : Nat := baseWord 8 54
theorem init8_54 : initialOK (boxAt 8 54) (cachedGrid 8 54) base8_54 = true ∧
    basicTree 8 54 base8_54 = true := by
  have h : (initialOK (boxAt 8 54) (cachedGrid 8 54) base8_54 &&
      basicTree 8 54 base8_54) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_54 : Prepared 8 54 := Or.inr ⟨base8_54,init8_54⟩
def base8_55 : Nat := baseWord 8 55
theorem init8_55 : initialOK (boxAt 8 55) (cachedGrid 8 55) base8_55 = true ∧
    basicTree 8 55 base8_55 = true := by
  have h : (initialOK (boxAt 8 55) (cachedGrid 8 55) base8_55 &&
      basicTree 8 55 base8_55) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_55 : Prepared 8 55 := Or.inr ⟨base8_55,init8_55⟩
def base8_56 : Nat := baseWord 8 56
theorem init8_56 : initialOK (boxAt 8 56) (cachedGrid 8 56) base8_56 = true ∧
    basicTree 8 56 base8_56 = true := by
  have h : (initialOK (boxAt 8 56) (cachedGrid 8 56) base8_56 &&
      basicTree 8 56 base8_56) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_56 : Prepared 8 56 := Or.inr ⟨base8_56,init8_56⟩
def base8_57 : Nat := baseWord 8 57
theorem init8_57 : initialOK (boxAt 8 57) (cachedGrid 8 57) base8_57 = true ∧
    basicTree 8 57 base8_57 = true := by
  have h : (initialOK (boxAt 8 57) (cachedGrid 8 57) base8_57 &&
      basicTree 8 57 base8_57) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_57 : Prepared 8 57 := Or.inr ⟨base8_57,init8_57⟩
def base8_58 : Nat := baseWord 8 58
theorem init8_58 : initialOK (boxAt 8 58) (cachedGrid 8 58) base8_58 = true ∧
    basicTree 8 58 base8_58 = true := by
  have h : (initialOK (boxAt 8 58) (cachedGrid 8 58) base8_58 &&
      basicTree 8 58 base8_58) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_58 : Prepared 8 58 := Or.inr ⟨base8_58,init8_58⟩
def base8_59 : Nat := baseWord 8 59
theorem init8_59 : initialOK (boxAt 8 59) (cachedGrid 8 59) base8_59 = true ∧
    basicTree 8 59 base8_59 = true := by
  have h : (initialOK (boxAt 8 59) (cachedGrid 8 59) base8_59 &&
      basicTree 8 59 base8_59) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_59 : Prepared 8 59 := Or.inr ⟨base8_59,init8_59⟩
def base8_60 : Nat := baseWord 8 60
theorem init8_60 : initialOK (boxAt 8 60) (cachedGrid 8 60) base8_60 = true ∧
    basicTree 8 60 base8_60 = true := by
  have h : (initialOK (boxAt 8 60) (cachedGrid 8 60) base8_60 &&
      basicTree 8 60 base8_60) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_60 : Prepared 8 60 := Or.inr ⟨base8_60,init8_60⟩
def base8_61 : Nat := baseWord 8 61
theorem init8_61 : initialOK (boxAt 8 61) (cachedGrid 8 61) base8_61 = true ∧
    basicTree 8 61 base8_61 = true := by
  have h : (initialOK (boxAt 8 61) (cachedGrid 8 61) base8_61 &&
      basicTree 8 61 base8_61) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_61 : Prepared 8 61 := Or.inr ⟨base8_61,init8_61⟩
def base8_62 : Nat := baseWord 8 62
theorem init8_62 : initialOK (boxAt 8 62) (cachedGrid 8 62) base8_62 = true ∧
    basicTree 8 62 base8_62 = true := by
  have h : (initialOK (boxAt 8 62) (cachedGrid 8 62) base8_62 &&
      basicTree 8 62 base8_62) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_62 : Prepared 8 62 := Or.inr ⟨base8_62,init8_62⟩
def base8_63 : Nat := baseWord 8 63
theorem init8_63 : initialOK (boxAt 8 63) (cachedGrid 8 63) base8_63 = true ∧
    basicTree 8 63 base8_63 = true := by
  have h : (initialOK (boxAt 8 63) (cachedGrid 8 63) base8_63 &&
      basicTree 8 63 base8_63) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_63 : Prepared 8 63 := Or.inr ⟨base8_63,init8_63⟩

end Stage8Universal.D512
