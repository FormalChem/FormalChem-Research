import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_48 : Nat := baseWord 10 48
theorem init10_48 : initialOK (boxAt 10 48) (cachedGrid 10 48) base10_48 = true ∧
    basicTree 10 48 base10_48 = true := by
  have h : (initialOK (boxAt 10 48) (cachedGrid 10 48) base10_48 &&
      basicTree 10 48 base10_48) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_48 : Prepared 10 48 := Or.inr ⟨base10_48,init10_48⟩
def base10_49 : Nat := baseWord 10 49
theorem init10_49 : initialOK (boxAt 10 49) (cachedGrid 10 49) base10_49 = true ∧
    basicTree 10 49 base10_49 = true := by
  have h : (initialOK (boxAt 10 49) (cachedGrid 10 49) base10_49 &&
      basicTree 10 49 base10_49) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_49 : Prepared 10 49 := Or.inr ⟨base10_49,init10_49⟩
def base10_50 : Nat := baseWord 10 50
theorem init10_50 : initialOK (boxAt 10 50) (cachedGrid 10 50) base10_50 = true ∧
    basicTree 10 50 base10_50 = true := by
  have h : (initialOK (boxAt 10 50) (cachedGrid 10 50) base10_50 &&
      basicTree 10 50 base10_50) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_50 : Prepared 10 50 := Or.inr ⟨base10_50,init10_50⟩
def base10_51 : Nat := baseWord 10 51
theorem init10_51 : initialOK (boxAt 10 51) (cachedGrid 10 51) base10_51 = true ∧
    basicTree 10 51 base10_51 = true := by
  have h : (initialOK (boxAt 10 51) (cachedGrid 10 51) base10_51 &&
      basicTree 10 51 base10_51) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_51 : Prepared 10 51 := Or.inr ⟨base10_51,init10_51⟩
def base10_52 : Nat := baseWord 10 52
theorem init10_52 : initialOK (boxAt 10 52) (cachedGrid 10 52) base10_52 = true ∧
    basicTree 10 52 base10_52 = true := by
  have h : (initialOK (boxAt 10 52) (cachedGrid 10 52) base10_52 &&
      basicTree 10 52 base10_52) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_52 : Prepared 10 52 := Or.inr ⟨base10_52,init10_52⟩
def base10_53 : Nat := baseWord 10 53
theorem init10_53 : initialOK (boxAt 10 53) (cachedGrid 10 53) base10_53 = true ∧
    basicTree 10 53 base10_53 = true := by
  have h : (initialOK (boxAt 10 53) (cachedGrid 10 53) base10_53 &&
      basicTree 10 53 base10_53) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_53 : Prepared 10 53 := Or.inr ⟨base10_53,init10_53⟩
def base10_54 : Nat := baseWord 10 54
theorem init10_54 : initialOK (boxAt 10 54) (cachedGrid 10 54) base10_54 = true ∧
    basicTree 10 54 base10_54 = true := by
  have h : (initialOK (boxAt 10 54) (cachedGrid 10 54) base10_54 &&
      basicTree 10 54 base10_54) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_54 : Prepared 10 54 := Or.inr ⟨base10_54,init10_54⟩
def base10_55 : Nat := baseWord 10 55
theorem init10_55 : initialOK (boxAt 10 55) (cachedGrid 10 55) base10_55 = true ∧
    basicTree 10 55 base10_55 = true := by
  have h : (initialOK (boxAt 10 55) (cachedGrid 10 55) base10_55 &&
      basicTree 10 55 base10_55) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_55 : Prepared 10 55 := Or.inr ⟨base10_55,init10_55⟩
def base10_56 : Nat := baseWord 10 56
theorem init10_56 : initialOK (boxAt 10 56) (cachedGrid 10 56) base10_56 = true ∧
    basicTree 10 56 base10_56 = true := by
  have h : (initialOK (boxAt 10 56) (cachedGrid 10 56) base10_56 &&
      basicTree 10 56 base10_56) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_56 : Prepared 10 56 := Or.inr ⟨base10_56,init10_56⟩
def base10_57 : Nat := baseWord 10 57
theorem init10_57 : initialOK (boxAt 10 57) (cachedGrid 10 57) base10_57 = true ∧
    basicTree 10 57 base10_57 = true := by
  have h : (initialOK (boxAt 10 57) (cachedGrid 10 57) base10_57 &&
      basicTree 10 57 base10_57) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_57 : Prepared 10 57 := Or.inr ⟨base10_57,init10_57⟩
def base10_58 : Nat := baseWord 10 58
theorem init10_58 : initialOK (boxAt 10 58) (cachedGrid 10 58) base10_58 = true ∧
    basicTree 10 58 base10_58 = true := by
  have h : (initialOK (boxAt 10 58) (cachedGrid 10 58) base10_58 &&
      basicTree 10 58 base10_58) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_58 : Prepared 10 58 := Or.inr ⟨base10_58,init10_58⟩
def base10_59 : Nat := baseWord 10 59
theorem init10_59 : initialOK (boxAt 10 59) (cachedGrid 10 59) base10_59 = true ∧
    basicTree 10 59 base10_59 = true := by
  have h : (initialOK (boxAt 10 59) (cachedGrid 10 59) base10_59 &&
      basicTree 10 59 base10_59) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_59 : Prepared 10 59 := Or.inr ⟨base10_59,init10_59⟩
def base10_60 : Nat := baseWord 10 60
theorem init10_60 : initialOK (boxAt 10 60) (cachedGrid 10 60) base10_60 = true ∧
    basicTree 10 60 base10_60 = true := by
  have h : (initialOK (boxAt 10 60) (cachedGrid 10 60) base10_60 &&
      basicTree 10 60 base10_60) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_60 : Prepared 10 60 := Or.inr ⟨base10_60,init10_60⟩
def base10_61 : Nat := baseWord 10 61
theorem init10_61 : initialOK (boxAt 10 61) (cachedGrid 10 61) base10_61 = true ∧
    basicTree 10 61 base10_61 = true := by
  have h : (initialOK (boxAt 10 61) (cachedGrid 10 61) base10_61 &&
      basicTree 10 61 base10_61) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_61 : Prepared 10 61 := Or.inr ⟨base10_61,init10_61⟩
def base10_62 : Nat := baseWord 10 62
theorem init10_62 : initialOK (boxAt 10 62) (cachedGrid 10 62) base10_62 = true ∧
    basicTree 10 62 base10_62 = true := by
  have h : (initialOK (boxAt 10 62) (cachedGrid 10 62) base10_62 &&
      basicTree 10 62 base10_62) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_62 : Prepared 10 62 := Or.inr ⟨base10_62,init10_62⟩
def base10_63 : Nat := baseWord 10 63
theorem init10_63 : initialOK (boxAt 10 63) (cachedGrid 10 63) base10_63 = true ∧
    basicTree 10 63 base10_63 = true := by
  have h : (initialOK (boxAt 10 63) (cachedGrid 10 63) base10_63 &&
      basicTree 10 63 base10_63) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_63 : Prepared 10 63 := Or.inr ⟨base10_63,init10_63⟩

end Stage8Universal.D512
