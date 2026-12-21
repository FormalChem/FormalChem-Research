import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_48 : Nat := baseWord 13 48
theorem init13_48 : initialOK (boxAt 13 48) (cachedGrid 13 48) base13_48 = true ∧
    basicTree 13 48 base13_48 = true := by
  have h : (initialOK (boxAt 13 48) (cachedGrid 13 48) base13_48 &&
      basicTree 13 48 base13_48) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_48 : Prepared 13 48 := Or.inr ⟨base13_48,init13_48⟩
def base13_49 : Nat := baseWord 13 49
theorem init13_49 : initialOK (boxAt 13 49) (cachedGrid 13 49) base13_49 = true ∧
    basicTree 13 49 base13_49 = true := by
  have h : (initialOK (boxAt 13 49) (cachedGrid 13 49) base13_49 &&
      basicTree 13 49 base13_49) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_49 : Prepared 13 49 := Or.inr ⟨base13_49,init13_49⟩
def base13_50 : Nat := baseWord 13 50
theorem init13_50 : initialOK (boxAt 13 50) (cachedGrid 13 50) base13_50 = true ∧
    basicTree 13 50 base13_50 = true := by
  have h : (initialOK (boxAt 13 50) (cachedGrid 13 50) base13_50 &&
      basicTree 13 50 base13_50) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_50 : Prepared 13 50 := Or.inr ⟨base13_50,init13_50⟩
def base13_51 : Nat := baseWord 13 51
theorem init13_51 : initialOK (boxAt 13 51) (cachedGrid 13 51) base13_51 = true ∧
    basicTree 13 51 base13_51 = true := by
  have h : (initialOK (boxAt 13 51) (cachedGrid 13 51) base13_51 &&
      basicTree 13 51 base13_51) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_51 : Prepared 13 51 := Or.inr ⟨base13_51,init13_51⟩
def base13_52 : Nat := baseWord 13 52
theorem init13_52 : initialOK (boxAt 13 52) (cachedGrid 13 52) base13_52 = true ∧
    basicTree 13 52 base13_52 = true := by
  have h : (initialOK (boxAt 13 52) (cachedGrid 13 52) base13_52 &&
      basicTree 13 52 base13_52) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_52 : Prepared 13 52 := Or.inr ⟨base13_52,init13_52⟩
def base13_53 : Nat := baseWord 13 53
theorem init13_53 : initialOK (boxAt 13 53) (cachedGrid 13 53) base13_53 = true ∧
    basicTree 13 53 base13_53 = true := by
  have h : (initialOK (boxAt 13 53) (cachedGrid 13 53) base13_53 &&
      basicTree 13 53 base13_53) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_53 : Prepared 13 53 := Or.inr ⟨base13_53,init13_53⟩
def base13_54 : Nat := baseWord 13 54
theorem init13_54 : initialOK (boxAt 13 54) (cachedGrid 13 54) base13_54 = true ∧
    basicTree 13 54 base13_54 = true := by
  have h : (initialOK (boxAt 13 54) (cachedGrid 13 54) base13_54 &&
      basicTree 13 54 base13_54) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_54 : Prepared 13 54 := Or.inr ⟨base13_54,init13_54⟩
def base13_55 : Nat := baseWord 13 55
theorem init13_55 : initialOK (boxAt 13 55) (cachedGrid 13 55) base13_55 = true ∧
    basicTree 13 55 base13_55 = true := by
  have h : (initialOK (boxAt 13 55) (cachedGrid 13 55) base13_55 &&
      basicTree 13 55 base13_55) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_55 : Prepared 13 55 := Or.inr ⟨base13_55,init13_55⟩
def base13_56 : Nat := baseWord 13 56
theorem init13_56 : initialOK (boxAt 13 56) (cachedGrid 13 56) base13_56 = true ∧
    basicTree 13 56 base13_56 = true := by
  have h : (initialOK (boxAt 13 56) (cachedGrid 13 56) base13_56 &&
      basicTree 13 56 base13_56) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_56 : Prepared 13 56 := Or.inr ⟨base13_56,init13_56⟩
def base13_57 : Nat := baseWord 13 57
theorem init13_57 : initialOK (boxAt 13 57) (cachedGrid 13 57) base13_57 = true ∧
    basicTree 13 57 base13_57 = true := by
  have h : (initialOK (boxAt 13 57) (cachedGrid 13 57) base13_57 &&
      basicTree 13 57 base13_57) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_57 : Prepared 13 57 := Or.inr ⟨base13_57,init13_57⟩
def base13_58 : Nat := baseWord 13 58
theorem init13_58 : initialOK (boxAt 13 58) (cachedGrid 13 58) base13_58 = true ∧
    basicTree 13 58 base13_58 = true := by
  have h : (initialOK (boxAt 13 58) (cachedGrid 13 58) base13_58 &&
      basicTree 13 58 base13_58) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_58 : Prepared 13 58 := Or.inr ⟨base13_58,init13_58⟩
def base13_59 : Nat := baseWord 13 59
theorem init13_59 : initialOK (boxAt 13 59) (cachedGrid 13 59) base13_59 = true ∧
    basicTree 13 59 base13_59 = true := by
  have h : (initialOK (boxAt 13 59) (cachedGrid 13 59) base13_59 &&
      basicTree 13 59 base13_59) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_59 : Prepared 13 59 := Or.inr ⟨base13_59,init13_59⟩
def base13_60 : Nat := baseWord 13 60
theorem init13_60 : initialOK (boxAt 13 60) (cachedGrid 13 60) base13_60 = true ∧
    basicTree 13 60 base13_60 = true := by
  have h : (initialOK (boxAt 13 60) (cachedGrid 13 60) base13_60 &&
      basicTree 13 60 base13_60) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_60 : Prepared 13 60 := Or.inr ⟨base13_60,init13_60⟩
def base13_61 : Nat := baseWord 13 61
theorem init13_61 : initialOK (boxAt 13 61) (cachedGrid 13 61) base13_61 = true ∧
    basicTree 13 61 base13_61 = true := by
  have h : (initialOK (boxAt 13 61) (cachedGrid 13 61) base13_61 &&
      basicTree 13 61 base13_61) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_61 : Prepared 13 61 := Or.inr ⟨base13_61,init13_61⟩
def base13_62 : Nat := baseWord 13 62
theorem init13_62 : initialOK (boxAt 13 62) (cachedGrid 13 62) base13_62 = true ∧
    basicTree 13 62 base13_62 = true := by
  have h : (initialOK (boxAt 13 62) (cachedGrid 13 62) base13_62 &&
      basicTree 13 62 base13_62) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_62 : Prepared 13 62 := Or.inr ⟨base13_62,init13_62⟩
def base13_63 : Nat := baseWord 13 63
theorem init13_63 : initialOK (boxAt 13 63) (cachedGrid 13 63) base13_63 = true ∧
    basicTree 13 63 base13_63 = true := by
  have h : (initialOK (boxAt 13 63) (cachedGrid 13 63) base13_63 &&
      basicTree 13 63 base13_63) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_63 : Prepared 13 63 := Or.inr ⟨base13_63,init13_63⟩

end Stage8Universal.D512
