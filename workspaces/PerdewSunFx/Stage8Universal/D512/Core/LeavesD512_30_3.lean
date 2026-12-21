import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base30_48 : Nat := baseWord 30 48
theorem init30_48 : initialOK (boxAt 30 48) (cachedGrid 30 48) base30_48 = true ∧
    basicTree 30 48 base30_48 = true := by
  have h : (initialOK (boxAt 30 48) (cachedGrid 30 48) base30_48 &&
      basicTree 30 48 base30_48) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_48 : Prepared 30 48 := Or.inr ⟨base30_48,init30_48⟩
def base30_49 : Nat := baseWord 30 49
theorem init30_49 : initialOK (boxAt 30 49) (cachedGrid 30 49) base30_49 = true ∧
    basicTree 30 49 base30_49 = true := by
  have h : (initialOK (boxAt 30 49) (cachedGrid 30 49) base30_49 &&
      basicTree 30 49 base30_49) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_49 : Prepared 30 49 := Or.inr ⟨base30_49,init30_49⟩
def base30_50 : Nat := baseWord 30 50
theorem init30_50 : initialOK (boxAt 30 50) (cachedGrid 30 50) base30_50 = true ∧
    basicTree 30 50 base30_50 = true := by
  have h : (initialOK (boxAt 30 50) (cachedGrid 30 50) base30_50 &&
      basicTree 30 50 base30_50) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_50 : Prepared 30 50 := Or.inr ⟨base30_50,init30_50⟩
def base30_51 : Nat := baseWord 30 51
theorem init30_51 : initialOK (boxAt 30 51) (cachedGrid 30 51) base30_51 = true ∧
    basicTree 30 51 base30_51 = true := by
  have h : (initialOK (boxAt 30 51) (cachedGrid 30 51) base30_51 &&
      basicTree 30 51 base30_51) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_51 : Prepared 30 51 := Or.inr ⟨base30_51,init30_51⟩
def base30_52 : Nat := baseWord 30 52
theorem init30_52 : initialOK (boxAt 30 52) (cachedGrid 30 52) base30_52 = true ∧
    basicTree 30 52 base30_52 = true := by
  have h : (initialOK (boxAt 30 52) (cachedGrid 30 52) base30_52 &&
      basicTree 30 52 base30_52) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_52 : Prepared 30 52 := Or.inr ⟨base30_52,init30_52⟩
def base30_53 : Nat := baseWord 30 53
theorem init30_53 : initialOK (boxAt 30 53) (cachedGrid 30 53) base30_53 = true ∧
    basicTree 30 53 base30_53 = true := by
  have h : (initialOK (boxAt 30 53) (cachedGrid 30 53) base30_53 &&
      basicTree 30 53 base30_53) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_53 : Prepared 30 53 := Or.inr ⟨base30_53,init30_53⟩
def base30_54 : Nat := baseWord 30 54
theorem init30_54 : initialOK (boxAt 30 54) (cachedGrid 30 54) base30_54 = true ∧
    basicTree 30 54 base30_54 = true := by
  have h : (initialOK (boxAt 30 54) (cachedGrid 30 54) base30_54 &&
      basicTree 30 54 base30_54) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_54 : Prepared 30 54 := Or.inr ⟨base30_54,init30_54⟩
def base30_55 : Nat := baseWord 30 55
theorem init30_55 : initialOK (boxAt 30 55) (cachedGrid 30 55) base30_55 = true ∧
    basicTree 30 55 base30_55 = true := by
  have h : (initialOK (boxAt 30 55) (cachedGrid 30 55) base30_55 &&
      basicTree 30 55 base30_55) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_55 : Prepared 30 55 := Or.inr ⟨base30_55,init30_55⟩
def base30_56 : Nat := baseWord 30 56
theorem init30_56 : initialOK (boxAt 30 56) (cachedGrid 30 56) base30_56 = true ∧
    basicTree 30 56 base30_56 = true := by
  have h : (initialOK (boxAt 30 56) (cachedGrid 30 56) base30_56 &&
      basicTree 30 56 base30_56) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_56 : Prepared 30 56 := Or.inr ⟨base30_56,init30_56⟩
def base30_57 : Nat := baseWord 30 57
theorem init30_57 : initialOK (boxAt 30 57) (cachedGrid 30 57) base30_57 = true ∧
    basicTree 30 57 base30_57 = true := by
  have h : (initialOK (boxAt 30 57) (cachedGrid 30 57) base30_57 &&
      basicTree 30 57 base30_57) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_57 : Prepared 30 57 := Or.inr ⟨base30_57,init30_57⟩
def base30_58 : Nat := baseWord 30 58
theorem init30_58 : initialOK (boxAt 30 58) (cachedGrid 30 58) base30_58 = true ∧
    basicTree 30 58 base30_58 = true := by
  have h : (initialOK (boxAt 30 58) (cachedGrid 30 58) base30_58 &&
      basicTree 30 58 base30_58) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_58 : Prepared 30 58 := Or.inr ⟨base30_58,init30_58⟩
def base30_59 : Nat := baseWord 30 59
theorem init30_59 : initialOK (boxAt 30 59) (cachedGrid 30 59) base30_59 = true ∧
    basicTree 30 59 base30_59 = true := by
  have h : (initialOK (boxAt 30 59) (cachedGrid 30 59) base30_59 &&
      basicTree 30 59 base30_59) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_59 : Prepared 30 59 := Or.inr ⟨base30_59,init30_59⟩
def base30_60 : Nat := baseWord 30 60
theorem init30_60 : initialOK (boxAt 30 60) (cachedGrid 30 60) base30_60 = true ∧
    basicTree 30 60 base30_60 = true := by
  have h : (initialOK (boxAt 30 60) (cachedGrid 30 60) base30_60 &&
      basicTree 30 60 base30_60) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_60 : Prepared 30 60 := Or.inr ⟨base30_60,init30_60⟩
def base30_61 : Nat := baseWord 30 61
theorem init30_61 : initialOK (boxAt 30 61) (cachedGrid 30 61) base30_61 = true ∧
    basicTree 30 61 base30_61 = true := by
  have h : (initialOK (boxAt 30 61) (cachedGrid 30 61) base30_61 &&
      basicTree 30 61 base30_61) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_61 : Prepared 30 61 := Or.inr ⟨base30_61,init30_61⟩
def base30_62 : Nat := baseWord 30 62
theorem init30_62 : initialOK (boxAt 30 62) (cachedGrid 30 62) base30_62 = true ∧
    basicTree 30 62 base30_62 = true := by
  have h : (initialOK (boxAt 30 62) (cachedGrid 30 62) base30_62 &&
      basicTree 30 62 base30_62) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_62 : Prepared 30 62 := Or.inr ⟨base30_62,init30_62⟩
def base30_63 : Nat := baseWord 30 63
theorem init30_63 : initialOK (boxAt 30 63) (cachedGrid 30 63) base30_63 = true ∧
    basicTree 30 63 base30_63 = true := by
  have h : (initialOK (boxAt 30 63) (cachedGrid 30 63) base30_63 &&
      basicTree 30 63 base30_63) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_63 : Prepared 30 63 := Or.inr ⟨base30_63,init30_63⟩

end Stage8Universal.D512
