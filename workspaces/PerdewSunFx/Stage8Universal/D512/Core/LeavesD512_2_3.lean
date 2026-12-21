import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_48 : Nat := baseWord 2 48
theorem init2_48 : initialOK (boxAt 2 48) (cachedGrid 2 48) base2_48 = true ∧
    basicTree 2 48 base2_48 = true := by
  have h : (initialOK (boxAt 2 48) (cachedGrid 2 48) base2_48 &&
      basicTree 2 48 base2_48) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_48 : Prepared 2 48 := Or.inr ⟨base2_48,init2_48⟩
def base2_49 : Nat := baseWord 2 49
theorem init2_49 : initialOK (boxAt 2 49) (cachedGrid 2 49) base2_49 = true ∧
    basicTree 2 49 base2_49 = true := by
  have h : (initialOK (boxAt 2 49) (cachedGrid 2 49) base2_49 &&
      basicTree 2 49 base2_49) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_49 : Prepared 2 49 := Or.inr ⟨base2_49,init2_49⟩
def base2_50 : Nat := baseWord 2 50
theorem init2_50 : initialOK (boxAt 2 50) (cachedGrid 2 50) base2_50 = true ∧
    basicTree 2 50 base2_50 = true := by
  have h : (initialOK (boxAt 2 50) (cachedGrid 2 50) base2_50 &&
      basicTree 2 50 base2_50) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_50 : Prepared 2 50 := Or.inr ⟨base2_50,init2_50⟩
def base2_51 : Nat := baseWord 2 51
theorem init2_51 : initialOK (boxAt 2 51) (cachedGrid 2 51) base2_51 = true ∧
    basicTree 2 51 base2_51 = true := by
  have h : (initialOK (boxAt 2 51) (cachedGrid 2 51) base2_51 &&
      basicTree 2 51 base2_51) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_51 : Prepared 2 51 := Or.inr ⟨base2_51,init2_51⟩
def base2_52 : Nat := baseWord 2 52
theorem init2_52 : initialOK (boxAt 2 52) (cachedGrid 2 52) base2_52 = true ∧
    basicTree 2 52 base2_52 = true := by
  have h : (initialOK (boxAt 2 52) (cachedGrid 2 52) base2_52 &&
      basicTree 2 52 base2_52) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_52 : Prepared 2 52 := Or.inr ⟨base2_52,init2_52⟩
def base2_53 : Nat := baseWord 2 53
theorem init2_53 : initialOK (boxAt 2 53) (cachedGrid 2 53) base2_53 = true ∧
    basicTree 2 53 base2_53 = true := by
  have h : (initialOK (boxAt 2 53) (cachedGrid 2 53) base2_53 &&
      basicTree 2 53 base2_53) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_53 : Prepared 2 53 := Or.inr ⟨base2_53,init2_53⟩
def base2_54 : Nat := baseWord 2 54
theorem init2_54 : initialOK (boxAt 2 54) (cachedGrid 2 54) base2_54 = true ∧
    basicTree 2 54 base2_54 = true := by
  have h : (initialOK (boxAt 2 54) (cachedGrid 2 54) base2_54 &&
      basicTree 2 54 base2_54) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_54 : Prepared 2 54 := Or.inr ⟨base2_54,init2_54⟩
def base2_55 : Nat := baseWord 2 55
theorem init2_55 : initialOK (boxAt 2 55) (cachedGrid 2 55) base2_55 = true ∧
    basicTree 2 55 base2_55 = true := by
  have h : (initialOK (boxAt 2 55) (cachedGrid 2 55) base2_55 &&
      basicTree 2 55 base2_55) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_55 : Prepared 2 55 := Or.inr ⟨base2_55,init2_55⟩
def base2_56 : Nat := baseWord 2 56
theorem init2_56 : initialOK (boxAt 2 56) (cachedGrid 2 56) base2_56 = true ∧
    basicTree 2 56 base2_56 = true := by
  have h : (initialOK (boxAt 2 56) (cachedGrid 2 56) base2_56 &&
      basicTree 2 56 base2_56) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_56 : Prepared 2 56 := Or.inr ⟨base2_56,init2_56⟩
def base2_57 : Nat := baseWord 2 57
theorem init2_57 : initialOK (boxAt 2 57) (cachedGrid 2 57) base2_57 = true ∧
    basicTree 2 57 base2_57 = true := by
  have h : (initialOK (boxAt 2 57) (cachedGrid 2 57) base2_57 &&
      basicTree 2 57 base2_57) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_57 : Prepared 2 57 := Or.inr ⟨base2_57,init2_57⟩
def base2_58 : Nat := baseWord 2 58
theorem init2_58 : initialOK (boxAt 2 58) (cachedGrid 2 58) base2_58 = true ∧
    basicTree 2 58 base2_58 = true := by
  have h : (initialOK (boxAt 2 58) (cachedGrid 2 58) base2_58 &&
      basicTree 2 58 base2_58) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_58 : Prepared 2 58 := Or.inr ⟨base2_58,init2_58⟩
def base2_59 : Nat := baseWord 2 59
theorem init2_59 : initialOK (boxAt 2 59) (cachedGrid 2 59) base2_59 = true ∧
    basicTree 2 59 base2_59 = true := by
  have h : (initialOK (boxAt 2 59) (cachedGrid 2 59) base2_59 &&
      basicTree 2 59 base2_59) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_59 : Prepared 2 59 := Or.inr ⟨base2_59,init2_59⟩
def base2_60 : Nat := baseWord 2 60
theorem init2_60 : initialOK (boxAt 2 60) (cachedGrid 2 60) base2_60 = true ∧
    basicTree 2 60 base2_60 = true := by
  have h : (initialOK (boxAt 2 60) (cachedGrid 2 60) base2_60 &&
      basicTree 2 60 base2_60) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_60 : Prepared 2 60 := Or.inr ⟨base2_60,init2_60⟩
def base2_61 : Nat := baseWord 2 61
theorem init2_61 : initialOK (boxAt 2 61) (cachedGrid 2 61) base2_61 = true ∧
    basicTree 2 61 base2_61 = true := by
  have h : (initialOK (boxAt 2 61) (cachedGrid 2 61) base2_61 &&
      basicTree 2 61 base2_61) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_61 : Prepared 2 61 := Or.inr ⟨base2_61,init2_61⟩
def base2_62 : Nat := baseWord 2 62
theorem init2_62 : initialOK (boxAt 2 62) (cachedGrid 2 62) base2_62 = true ∧
    basicTree 2 62 base2_62 = true := by
  have h : (initialOK (boxAt 2 62) (cachedGrid 2 62) base2_62 &&
      basicTree 2 62 base2_62) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_62 : Prepared 2 62 := Or.inr ⟨base2_62,init2_62⟩
def base2_63 : Nat := baseWord 2 63
theorem init2_63 : initialOK (boxAt 2 63) (cachedGrid 2 63) base2_63 = true ∧
    basicTree 2 63 base2_63 = true := by
  have h : (initialOK (boxAt 2 63) (cachedGrid 2 63) base2_63 &&
      basicTree 2 63 base2_63) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_63 : Prepared 2 63 := Or.inr ⟨base2_63,init2_63⟩

end Stage8Universal.D512
