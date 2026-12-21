import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base58_48 : Nat := baseWord 58 48
theorem init58_48 : initialOK (boxAt 58 48) (cachedGrid 58 48) base58_48 = true ∧
    basicTree 58 48 base58_48 = true := by
  have h : (initialOK (boxAt 58 48) (cachedGrid 58 48) base58_48 &&
      basicTree 58 48 base58_48) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_48 : Prepared 58 48 := Or.inr ⟨base58_48,init58_48⟩
def base58_49 : Nat := baseWord 58 49
theorem init58_49 : initialOK (boxAt 58 49) (cachedGrid 58 49) base58_49 = true ∧
    basicTree 58 49 base58_49 = true := by
  have h : (initialOK (boxAt 58 49) (cachedGrid 58 49) base58_49 &&
      basicTree 58 49 base58_49) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_49 : Prepared 58 49 := Or.inr ⟨base58_49,init58_49⟩
def base58_50 : Nat := baseWord 58 50
theorem init58_50 : initialOK (boxAt 58 50) (cachedGrid 58 50) base58_50 = true ∧
    basicTree 58 50 base58_50 = true := by
  have h : (initialOK (boxAt 58 50) (cachedGrid 58 50) base58_50 &&
      basicTree 58 50 base58_50) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_50 : Prepared 58 50 := Or.inr ⟨base58_50,init58_50⟩
def base58_51 : Nat := baseWord 58 51
theorem init58_51 : initialOK (boxAt 58 51) (cachedGrid 58 51) base58_51 = true ∧
    basicTree 58 51 base58_51 = true := by
  have h : (initialOK (boxAt 58 51) (cachedGrid 58 51) base58_51 &&
      basicTree 58 51 base58_51) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_51 : Prepared 58 51 := Or.inr ⟨base58_51,init58_51⟩
def base58_52 : Nat := baseWord 58 52
theorem init58_52 : initialOK (boxAt 58 52) (cachedGrid 58 52) base58_52 = true ∧
    basicTree 58 52 base58_52 = true := by
  have h : (initialOK (boxAt 58 52) (cachedGrid 58 52) base58_52 &&
      basicTree 58 52 base58_52) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_52 : Prepared 58 52 := Or.inr ⟨base58_52,init58_52⟩
def base58_53 : Nat := baseWord 58 53
theorem init58_53 : initialOK (boxAt 58 53) (cachedGrid 58 53) base58_53 = true ∧
    basicTree 58 53 base58_53 = true := by
  have h : (initialOK (boxAt 58 53) (cachedGrid 58 53) base58_53 &&
      basicTree 58 53 base58_53) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_53 : Prepared 58 53 := Or.inr ⟨base58_53,init58_53⟩
def base58_54 : Nat := baseWord 58 54
theorem init58_54 : initialOK (boxAt 58 54) (cachedGrid 58 54) base58_54 = true ∧
    basicTree 58 54 base58_54 = true := by
  have h : (initialOK (boxAt 58 54) (cachedGrid 58 54) base58_54 &&
      basicTree 58 54 base58_54) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_54 : Prepared 58 54 := Or.inr ⟨base58_54,init58_54⟩
def base58_55 : Nat := baseWord 58 55
theorem init58_55 : initialOK (boxAt 58 55) (cachedGrid 58 55) base58_55 = true ∧
    basicTree 58 55 base58_55 = true := by
  have h : (initialOK (boxAt 58 55) (cachedGrid 58 55) base58_55 &&
      basicTree 58 55 base58_55) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_55 : Prepared 58 55 := Or.inr ⟨base58_55,init58_55⟩
def base58_56 : Nat := baseWord 58 56
theorem init58_56 : initialOK (boxAt 58 56) (cachedGrid 58 56) base58_56 = true ∧
    basicTree 58 56 base58_56 = true := by
  have h : (initialOK (boxAt 58 56) (cachedGrid 58 56) base58_56 &&
      basicTree 58 56 base58_56) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_56 : Prepared 58 56 := Or.inr ⟨base58_56,init58_56⟩
def base58_57 : Nat := baseWord 58 57
theorem init58_57 : initialOK (boxAt 58 57) (cachedGrid 58 57) base58_57 = true ∧
    basicTree 58 57 base58_57 = true := by
  have h : (initialOK (boxAt 58 57) (cachedGrid 58 57) base58_57 &&
      basicTree 58 57 base58_57) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_57 : Prepared 58 57 := Or.inr ⟨base58_57,init58_57⟩
def base58_58 : Nat := baseWord 58 58
theorem init58_58 : initialOK (boxAt 58 58) (cachedGrid 58 58) base58_58 = true ∧
    basicTree 58 58 base58_58 = true := by
  have h : (initialOK (boxAt 58 58) (cachedGrid 58 58) base58_58 &&
      basicTree 58 58 base58_58) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_58 : Prepared 58 58 := Or.inr ⟨base58_58,init58_58⟩
def base58_59 : Nat := baseWord 58 59
theorem init58_59 : initialOK (boxAt 58 59) (cachedGrid 58 59) base58_59 = true ∧
    basicTree 58 59 base58_59 = true := by
  have h : (initialOK (boxAt 58 59) (cachedGrid 58 59) base58_59 &&
      basicTree 58 59 base58_59) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_59 : Prepared 58 59 := Or.inr ⟨base58_59,init58_59⟩
def base58_60 : Nat := baseWord 58 60
theorem init58_60 : initialOK (boxAt 58 60) (cachedGrid 58 60) base58_60 = true ∧
    basicTree 58 60 base58_60 = true := by
  have h : (initialOK (boxAt 58 60) (cachedGrid 58 60) base58_60 &&
      basicTree 58 60 base58_60) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_60 : Prepared 58 60 := Or.inr ⟨base58_60,init58_60⟩
def base58_61 : Nat := baseWord 58 61
theorem init58_61 : initialOK (boxAt 58 61) (cachedGrid 58 61) base58_61 = true ∧
    basicTree 58 61 base58_61 = true := by
  have h : (initialOK (boxAt 58 61) (cachedGrid 58 61) base58_61 &&
      basicTree 58 61 base58_61) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_61 : Prepared 58 61 := Or.inr ⟨base58_61,init58_61⟩
def base58_62 : Nat := baseWord 58 62
theorem init58_62 : initialOK (boxAt 58 62) (cachedGrid 58 62) base58_62 = true ∧
    basicTree 58 62 base58_62 = true := by
  have h : (initialOK (boxAt 58 62) (cachedGrid 58 62) base58_62 &&
      basicTree 58 62 base58_62) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_62 : Prepared 58 62 := Or.inr ⟨base58_62,init58_62⟩
def base58_63 : Nat := baseWord 58 63
theorem init58_63 : initialOK (boxAt 58 63) (cachedGrid 58 63) base58_63 = true ∧
    basicTree 58 63 base58_63 = true := by
  have h : (initialOK (boxAt 58 63) (cachedGrid 58 63) base58_63 &&
      basicTree 58 63 base58_63) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_63 : Prepared 58 63 := Or.inr ⟨base58_63,init58_63⟩

end Stage8Universal.D512
