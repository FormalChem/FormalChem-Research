import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base45_48 : Nat := baseWord 45 48
theorem init45_48 : initialOK (boxAt 45 48) (cachedGrid 45 48) base45_48 = true ∧
    basicTree 45 48 base45_48 = true := by
  have h : (initialOK (boxAt 45 48) (cachedGrid 45 48) base45_48 &&
      basicTree 45 48 base45_48) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_48 : Prepared 45 48 := Or.inr ⟨base45_48,init45_48⟩
def base45_49 : Nat := baseWord 45 49
theorem init45_49 : initialOK (boxAt 45 49) (cachedGrid 45 49) base45_49 = true ∧
    basicTree 45 49 base45_49 = true := by
  have h : (initialOK (boxAt 45 49) (cachedGrid 45 49) base45_49 &&
      basicTree 45 49 base45_49) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_49 : Prepared 45 49 := Or.inr ⟨base45_49,init45_49⟩
def base45_50 : Nat := baseWord 45 50
theorem init45_50 : initialOK (boxAt 45 50) (cachedGrid 45 50) base45_50 = true ∧
    basicTree 45 50 base45_50 = true := by
  have h : (initialOK (boxAt 45 50) (cachedGrid 45 50) base45_50 &&
      basicTree 45 50 base45_50) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_50 : Prepared 45 50 := Or.inr ⟨base45_50,init45_50⟩
def base45_51 : Nat := baseWord 45 51
theorem init45_51 : initialOK (boxAt 45 51) (cachedGrid 45 51) base45_51 = true ∧
    basicTree 45 51 base45_51 = true := by
  have h : (initialOK (boxAt 45 51) (cachedGrid 45 51) base45_51 &&
      basicTree 45 51 base45_51) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_51 : Prepared 45 51 := Or.inr ⟨base45_51,init45_51⟩
def base45_52 : Nat := baseWord 45 52
theorem init45_52 : initialOK (boxAt 45 52) (cachedGrid 45 52) base45_52 = true ∧
    basicTree 45 52 base45_52 = true := by
  have h : (initialOK (boxAt 45 52) (cachedGrid 45 52) base45_52 &&
      basicTree 45 52 base45_52) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_52 : Prepared 45 52 := Or.inr ⟨base45_52,init45_52⟩
def base45_53 : Nat := baseWord 45 53
theorem init45_53 : initialOK (boxAt 45 53) (cachedGrid 45 53) base45_53 = true ∧
    basicTree 45 53 base45_53 = true := by
  have h : (initialOK (boxAt 45 53) (cachedGrid 45 53) base45_53 &&
      basicTree 45 53 base45_53) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_53 : Prepared 45 53 := Or.inr ⟨base45_53,init45_53⟩
def base45_54 : Nat := baseWord 45 54
theorem init45_54 : initialOK (boxAt 45 54) (cachedGrid 45 54) base45_54 = true ∧
    basicTree 45 54 base45_54 = true := by
  have h : (initialOK (boxAt 45 54) (cachedGrid 45 54) base45_54 &&
      basicTree 45 54 base45_54) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_54 : Prepared 45 54 := Or.inr ⟨base45_54,init45_54⟩
def base45_55 : Nat := baseWord 45 55
theorem init45_55 : initialOK (boxAt 45 55) (cachedGrid 45 55) base45_55 = true ∧
    basicTree 45 55 base45_55 = true := by
  have h : (initialOK (boxAt 45 55) (cachedGrid 45 55) base45_55 &&
      basicTree 45 55 base45_55) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_55 : Prepared 45 55 := Or.inr ⟨base45_55,init45_55⟩
def base45_56 : Nat := baseWord 45 56
theorem init45_56 : initialOK (boxAt 45 56) (cachedGrid 45 56) base45_56 = true ∧
    basicTree 45 56 base45_56 = true := by
  have h : (initialOK (boxAt 45 56) (cachedGrid 45 56) base45_56 &&
      basicTree 45 56 base45_56) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_56 : Prepared 45 56 := Or.inr ⟨base45_56,init45_56⟩
def base45_57 : Nat := baseWord 45 57
theorem init45_57 : initialOK (boxAt 45 57) (cachedGrid 45 57) base45_57 = true ∧
    basicTree 45 57 base45_57 = true := by
  have h : (initialOK (boxAt 45 57) (cachedGrid 45 57) base45_57 &&
      basicTree 45 57 base45_57) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_57 : Prepared 45 57 := Or.inr ⟨base45_57,init45_57⟩
def base45_58 : Nat := baseWord 45 58
theorem init45_58 : initialOK (boxAt 45 58) (cachedGrid 45 58) base45_58 = true ∧
    basicTree 45 58 base45_58 = true := by
  have h : (initialOK (boxAt 45 58) (cachedGrid 45 58) base45_58 &&
      basicTree 45 58 base45_58) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_58 : Prepared 45 58 := Or.inr ⟨base45_58,init45_58⟩
def base45_59 : Nat := baseWord 45 59
theorem init45_59 : initialOK (boxAt 45 59) (cachedGrid 45 59) base45_59 = true ∧
    basicTree 45 59 base45_59 = true := by
  have h : (initialOK (boxAt 45 59) (cachedGrid 45 59) base45_59 &&
      basicTree 45 59 base45_59) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_59 : Prepared 45 59 := Or.inr ⟨base45_59,init45_59⟩
def base45_60 : Nat := baseWord 45 60
theorem init45_60 : initialOK (boxAt 45 60) (cachedGrid 45 60) base45_60 = true ∧
    basicTree 45 60 base45_60 = true := by
  have h : (initialOK (boxAt 45 60) (cachedGrid 45 60) base45_60 &&
      basicTree 45 60 base45_60) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_60 : Prepared 45 60 := Or.inr ⟨base45_60,init45_60⟩
def base45_61 : Nat := baseWord 45 61
theorem init45_61 : initialOK (boxAt 45 61) (cachedGrid 45 61) base45_61 = true ∧
    basicTree 45 61 base45_61 = true := by
  have h : (initialOK (boxAt 45 61) (cachedGrid 45 61) base45_61 &&
      basicTree 45 61 base45_61) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_61 : Prepared 45 61 := Or.inr ⟨base45_61,init45_61⟩
def base45_62 : Nat := baseWord 45 62
theorem init45_62 : initialOK (boxAt 45 62) (cachedGrid 45 62) base45_62 = true ∧
    basicTree 45 62 base45_62 = true := by
  have h : (initialOK (boxAt 45 62) (cachedGrid 45 62) base45_62 &&
      basicTree 45 62 base45_62) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_62 : Prepared 45 62 := Or.inr ⟨base45_62,init45_62⟩
def base45_63 : Nat := baseWord 45 63
theorem init45_63 : initialOK (boxAt 45 63) (cachedGrid 45 63) base45_63 = true ∧
    basicTree 45 63 base45_63 = true := by
  have h : (initialOK (boxAt 45 63) (cachedGrid 45 63) base45_63 &&
      basicTree 45 63 base45_63) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_63 : Prepared 45 63 := Or.inr ⟨base45_63,init45_63⟩

end Stage8Universal.D512
