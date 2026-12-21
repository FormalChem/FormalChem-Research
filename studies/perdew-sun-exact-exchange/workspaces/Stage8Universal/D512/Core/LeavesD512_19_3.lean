import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_48 : Nat := baseWord 19 48
theorem init19_48 : initialOK (boxAt 19 48) (cachedGrid 19 48) base19_48 = true ∧
    basicTree 19 48 base19_48 = true := by
  have h : (initialOK (boxAt 19 48) (cachedGrid 19 48) base19_48 &&
      basicTree 19 48 base19_48) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_48 : Prepared 19 48 := Or.inr ⟨base19_48,init19_48⟩
def base19_49 : Nat := baseWord 19 49
theorem init19_49 : initialOK (boxAt 19 49) (cachedGrid 19 49) base19_49 = true ∧
    basicTree 19 49 base19_49 = true := by
  have h : (initialOK (boxAt 19 49) (cachedGrid 19 49) base19_49 &&
      basicTree 19 49 base19_49) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_49 : Prepared 19 49 := Or.inr ⟨base19_49,init19_49⟩
def base19_50 : Nat := baseWord 19 50
theorem init19_50 : initialOK (boxAt 19 50) (cachedGrid 19 50) base19_50 = true ∧
    basicTree 19 50 base19_50 = true := by
  have h : (initialOK (boxAt 19 50) (cachedGrid 19 50) base19_50 &&
      basicTree 19 50 base19_50) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_50 : Prepared 19 50 := Or.inr ⟨base19_50,init19_50⟩
def base19_51 : Nat := baseWord 19 51
theorem init19_51 : initialOK (boxAt 19 51) (cachedGrid 19 51) base19_51 = true ∧
    basicTree 19 51 base19_51 = true := by
  have h : (initialOK (boxAt 19 51) (cachedGrid 19 51) base19_51 &&
      basicTree 19 51 base19_51) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_51 : Prepared 19 51 := Or.inr ⟨base19_51,init19_51⟩
def base19_52 : Nat := baseWord 19 52
theorem init19_52 : initialOK (boxAt 19 52) (cachedGrid 19 52) base19_52 = true ∧
    basicTree 19 52 base19_52 = true := by
  have h : (initialOK (boxAt 19 52) (cachedGrid 19 52) base19_52 &&
      basicTree 19 52 base19_52) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_52 : Prepared 19 52 := Or.inr ⟨base19_52,init19_52⟩
def base19_53 : Nat := baseWord 19 53
theorem init19_53 : initialOK (boxAt 19 53) (cachedGrid 19 53) base19_53 = true ∧
    basicTree 19 53 base19_53 = true := by
  have h : (initialOK (boxAt 19 53) (cachedGrid 19 53) base19_53 &&
      basicTree 19 53 base19_53) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_53 : Prepared 19 53 := Or.inr ⟨base19_53,init19_53⟩
def base19_54 : Nat := baseWord 19 54
theorem init19_54 : initialOK (boxAt 19 54) (cachedGrid 19 54) base19_54 = true ∧
    basicTree 19 54 base19_54 = true := by
  have h : (initialOK (boxAt 19 54) (cachedGrid 19 54) base19_54 &&
      basicTree 19 54 base19_54) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_54 : Prepared 19 54 := Or.inr ⟨base19_54,init19_54⟩
def base19_55 : Nat := baseWord 19 55
theorem init19_55 : initialOK (boxAt 19 55) (cachedGrid 19 55) base19_55 = true ∧
    basicTree 19 55 base19_55 = true := by
  have h : (initialOK (boxAt 19 55) (cachedGrid 19 55) base19_55 &&
      basicTree 19 55 base19_55) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_55 : Prepared 19 55 := Or.inr ⟨base19_55,init19_55⟩
def base19_56 : Nat := baseWord 19 56
theorem init19_56 : initialOK (boxAt 19 56) (cachedGrid 19 56) base19_56 = true ∧
    basicTree 19 56 base19_56 = true := by
  have h : (initialOK (boxAt 19 56) (cachedGrid 19 56) base19_56 &&
      basicTree 19 56 base19_56) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_56 : Prepared 19 56 := Or.inr ⟨base19_56,init19_56⟩
def base19_57 : Nat := baseWord 19 57
theorem init19_57 : initialOK (boxAt 19 57) (cachedGrid 19 57) base19_57 = true ∧
    basicTree 19 57 base19_57 = true := by
  have h : (initialOK (boxAt 19 57) (cachedGrid 19 57) base19_57 &&
      basicTree 19 57 base19_57) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_57 : Prepared 19 57 := Or.inr ⟨base19_57,init19_57⟩
def base19_58 : Nat := baseWord 19 58
theorem init19_58 : initialOK (boxAt 19 58) (cachedGrid 19 58) base19_58 = true ∧
    basicTree 19 58 base19_58 = true := by
  have h : (initialOK (boxAt 19 58) (cachedGrid 19 58) base19_58 &&
      basicTree 19 58 base19_58) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_58 : Prepared 19 58 := Or.inr ⟨base19_58,init19_58⟩
def base19_59 : Nat := baseWord 19 59
theorem init19_59 : initialOK (boxAt 19 59) (cachedGrid 19 59) base19_59 = true ∧
    basicTree 19 59 base19_59 = true := by
  have h : (initialOK (boxAt 19 59) (cachedGrid 19 59) base19_59 &&
      basicTree 19 59 base19_59) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_59 : Prepared 19 59 := Or.inr ⟨base19_59,init19_59⟩
def base19_60 : Nat := baseWord 19 60
theorem init19_60 : initialOK (boxAt 19 60) (cachedGrid 19 60) base19_60 = true ∧
    basicTree 19 60 base19_60 = true := by
  have h : (initialOK (boxAt 19 60) (cachedGrid 19 60) base19_60 &&
      basicTree 19 60 base19_60) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_60 : Prepared 19 60 := Or.inr ⟨base19_60,init19_60⟩
def base19_61 : Nat := baseWord 19 61
theorem init19_61 : initialOK (boxAt 19 61) (cachedGrid 19 61) base19_61 = true ∧
    basicTree 19 61 base19_61 = true := by
  have h : (initialOK (boxAt 19 61) (cachedGrid 19 61) base19_61 &&
      basicTree 19 61 base19_61) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_61 : Prepared 19 61 := Or.inr ⟨base19_61,init19_61⟩
def base19_62 : Nat := baseWord 19 62
theorem init19_62 : initialOK (boxAt 19 62) (cachedGrid 19 62) base19_62 = true ∧
    basicTree 19 62 base19_62 = true := by
  have h : (initialOK (boxAt 19 62) (cachedGrid 19 62) base19_62 &&
      basicTree 19 62 base19_62) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_62 : Prepared 19 62 := Or.inr ⟨base19_62,init19_62⟩
def base19_63 : Nat := baseWord 19 63
theorem init19_63 : initialOK (boxAt 19 63) (cachedGrid 19 63) base19_63 = true ∧
    basicTree 19 63 base19_63 = true := by
  have h : (initialOK (boxAt 19 63) (cachedGrid 19 63) base19_63 &&
      basicTree 19 63 base19_63) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_63 : Prepared 19 63 := Or.inr ⟨base19_63,init19_63⟩

end Stage8Universal.D512
