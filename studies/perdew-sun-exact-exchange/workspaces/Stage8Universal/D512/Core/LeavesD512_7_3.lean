import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_48 : Nat := baseWord 7 48
theorem init7_48 : initialOK (boxAt 7 48) (cachedGrid 7 48) base7_48 = true ∧
    basicTree 7 48 base7_48 = true := by
  have h : (initialOK (boxAt 7 48) (cachedGrid 7 48) base7_48 &&
      basicTree 7 48 base7_48) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_48 : Prepared 7 48 := Or.inr ⟨base7_48,init7_48⟩
def base7_49 : Nat := baseWord 7 49
theorem init7_49 : initialOK (boxAt 7 49) (cachedGrid 7 49) base7_49 = true ∧
    basicTree 7 49 base7_49 = true := by
  have h : (initialOK (boxAt 7 49) (cachedGrid 7 49) base7_49 &&
      basicTree 7 49 base7_49) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_49 : Prepared 7 49 := Or.inr ⟨base7_49,init7_49⟩
def base7_50 : Nat := baseWord 7 50
theorem init7_50 : initialOK (boxAt 7 50) (cachedGrid 7 50) base7_50 = true ∧
    basicTree 7 50 base7_50 = true := by
  have h : (initialOK (boxAt 7 50) (cachedGrid 7 50) base7_50 &&
      basicTree 7 50 base7_50) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_50 : Prepared 7 50 := Or.inr ⟨base7_50,init7_50⟩
def base7_51 : Nat := baseWord 7 51
theorem init7_51 : initialOK (boxAt 7 51) (cachedGrid 7 51) base7_51 = true ∧
    basicTree 7 51 base7_51 = true := by
  have h : (initialOK (boxAt 7 51) (cachedGrid 7 51) base7_51 &&
      basicTree 7 51 base7_51) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_51 : Prepared 7 51 := Or.inr ⟨base7_51,init7_51⟩
def base7_52 : Nat := baseWord 7 52
theorem init7_52 : initialOK (boxAt 7 52) (cachedGrid 7 52) base7_52 = true ∧
    basicTree 7 52 base7_52 = true := by
  have h : (initialOK (boxAt 7 52) (cachedGrid 7 52) base7_52 &&
      basicTree 7 52 base7_52) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_52 : Prepared 7 52 := Or.inr ⟨base7_52,init7_52⟩
def base7_53 : Nat := baseWord 7 53
theorem init7_53 : initialOK (boxAt 7 53) (cachedGrid 7 53) base7_53 = true ∧
    basicTree 7 53 base7_53 = true := by
  have h : (initialOK (boxAt 7 53) (cachedGrid 7 53) base7_53 &&
      basicTree 7 53 base7_53) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_53 : Prepared 7 53 := Or.inr ⟨base7_53,init7_53⟩
def base7_54 : Nat := baseWord 7 54
theorem init7_54 : initialOK (boxAt 7 54) (cachedGrid 7 54) base7_54 = true ∧
    basicTree 7 54 base7_54 = true := by
  have h : (initialOK (boxAt 7 54) (cachedGrid 7 54) base7_54 &&
      basicTree 7 54 base7_54) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_54 : Prepared 7 54 := Or.inr ⟨base7_54,init7_54⟩
def base7_55 : Nat := baseWord 7 55
theorem init7_55 : initialOK (boxAt 7 55) (cachedGrid 7 55) base7_55 = true ∧
    basicTree 7 55 base7_55 = true := by
  have h : (initialOK (boxAt 7 55) (cachedGrid 7 55) base7_55 &&
      basicTree 7 55 base7_55) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_55 : Prepared 7 55 := Or.inr ⟨base7_55,init7_55⟩
def base7_56 : Nat := baseWord 7 56
theorem init7_56 : initialOK (boxAt 7 56) (cachedGrid 7 56) base7_56 = true ∧
    basicTree 7 56 base7_56 = true := by
  have h : (initialOK (boxAt 7 56) (cachedGrid 7 56) base7_56 &&
      basicTree 7 56 base7_56) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_56 : Prepared 7 56 := Or.inr ⟨base7_56,init7_56⟩
def base7_57 : Nat := baseWord 7 57
theorem init7_57 : initialOK (boxAt 7 57) (cachedGrid 7 57) base7_57 = true ∧
    basicTree 7 57 base7_57 = true := by
  have h : (initialOK (boxAt 7 57) (cachedGrid 7 57) base7_57 &&
      basicTree 7 57 base7_57) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_57 : Prepared 7 57 := Or.inr ⟨base7_57,init7_57⟩
def base7_58 : Nat := baseWord 7 58
theorem init7_58 : initialOK (boxAt 7 58) (cachedGrid 7 58) base7_58 = true ∧
    basicTree 7 58 base7_58 = true := by
  have h : (initialOK (boxAt 7 58) (cachedGrid 7 58) base7_58 &&
      basicTree 7 58 base7_58) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_58 : Prepared 7 58 := Or.inr ⟨base7_58,init7_58⟩
def base7_59 : Nat := baseWord 7 59
theorem init7_59 : initialOK (boxAt 7 59) (cachedGrid 7 59) base7_59 = true ∧
    basicTree 7 59 base7_59 = true := by
  have h : (initialOK (boxAt 7 59) (cachedGrid 7 59) base7_59 &&
      basicTree 7 59 base7_59) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_59 : Prepared 7 59 := Or.inr ⟨base7_59,init7_59⟩
def base7_60 : Nat := baseWord 7 60
theorem init7_60 : initialOK (boxAt 7 60) (cachedGrid 7 60) base7_60 = true ∧
    basicTree 7 60 base7_60 = true := by
  have h : (initialOK (boxAt 7 60) (cachedGrid 7 60) base7_60 &&
      basicTree 7 60 base7_60) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_60 : Prepared 7 60 := Or.inr ⟨base7_60,init7_60⟩
def base7_61 : Nat := baseWord 7 61
theorem init7_61 : initialOK (boxAt 7 61) (cachedGrid 7 61) base7_61 = true ∧
    basicTree 7 61 base7_61 = true := by
  have h : (initialOK (boxAt 7 61) (cachedGrid 7 61) base7_61 &&
      basicTree 7 61 base7_61) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_61 : Prepared 7 61 := Or.inr ⟨base7_61,init7_61⟩
def base7_62 : Nat := baseWord 7 62
theorem init7_62 : initialOK (boxAt 7 62) (cachedGrid 7 62) base7_62 = true ∧
    basicTree 7 62 base7_62 = true := by
  have h : (initialOK (boxAt 7 62) (cachedGrid 7 62) base7_62 &&
      basicTree 7 62 base7_62) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_62 : Prepared 7 62 := Or.inr ⟨base7_62,init7_62⟩
def base7_63 : Nat := baseWord 7 63
theorem init7_63 : initialOK (boxAt 7 63) (cachedGrid 7 63) base7_63 = true ∧
    basicTree 7 63 base7_63 = true := by
  have h : (initialOK (boxAt 7 63) (cachedGrid 7 63) base7_63 &&
      basicTree 7 63 base7_63) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_63 : Prepared 7 63 := Or.inr ⟨base7_63,init7_63⟩

end Stage8Universal.D512
