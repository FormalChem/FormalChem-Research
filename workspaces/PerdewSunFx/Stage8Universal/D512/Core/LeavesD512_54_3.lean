import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base54_48 : Nat := baseWord 54 48
theorem init54_48 : initialOK (boxAt 54 48) (cachedGrid 54 48) base54_48 = true ∧
    basicTree 54 48 base54_48 = true := by
  have h : (initialOK (boxAt 54 48) (cachedGrid 54 48) base54_48 &&
      basicTree 54 48 base54_48) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_48 : Prepared 54 48 := Or.inr ⟨base54_48,init54_48⟩
def base54_49 : Nat := baseWord 54 49
theorem init54_49 : initialOK (boxAt 54 49) (cachedGrid 54 49) base54_49 = true ∧
    basicTree 54 49 base54_49 = true := by
  have h : (initialOK (boxAt 54 49) (cachedGrid 54 49) base54_49 &&
      basicTree 54 49 base54_49) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_49 : Prepared 54 49 := Or.inr ⟨base54_49,init54_49⟩
def base54_50 : Nat := baseWord 54 50
theorem init54_50 : initialOK (boxAt 54 50) (cachedGrid 54 50) base54_50 = true ∧
    basicTree 54 50 base54_50 = true := by
  have h : (initialOK (boxAt 54 50) (cachedGrid 54 50) base54_50 &&
      basicTree 54 50 base54_50) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_50 : Prepared 54 50 := Or.inr ⟨base54_50,init54_50⟩
def base54_51 : Nat := baseWord 54 51
theorem init54_51 : initialOK (boxAt 54 51) (cachedGrid 54 51) base54_51 = true ∧
    basicTree 54 51 base54_51 = true := by
  have h : (initialOK (boxAt 54 51) (cachedGrid 54 51) base54_51 &&
      basicTree 54 51 base54_51) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_51 : Prepared 54 51 := Or.inr ⟨base54_51,init54_51⟩
def base54_52 : Nat := baseWord 54 52
theorem init54_52 : initialOK (boxAt 54 52) (cachedGrid 54 52) base54_52 = true ∧
    basicTree 54 52 base54_52 = true := by
  have h : (initialOK (boxAt 54 52) (cachedGrid 54 52) base54_52 &&
      basicTree 54 52 base54_52) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_52 : Prepared 54 52 := Or.inr ⟨base54_52,init54_52⟩
def base54_53 : Nat := baseWord 54 53
theorem init54_53 : initialOK (boxAt 54 53) (cachedGrid 54 53) base54_53 = true ∧
    basicTree 54 53 base54_53 = true := by
  have h : (initialOK (boxAt 54 53) (cachedGrid 54 53) base54_53 &&
      basicTree 54 53 base54_53) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_53 : Prepared 54 53 := Or.inr ⟨base54_53,init54_53⟩
def base54_54 : Nat := baseWord 54 54
theorem init54_54 : initialOK (boxAt 54 54) (cachedGrid 54 54) base54_54 = true ∧
    basicTree 54 54 base54_54 = true := by
  have h : (initialOK (boxAt 54 54) (cachedGrid 54 54) base54_54 &&
      basicTree 54 54 base54_54) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_54 : Prepared 54 54 := Or.inr ⟨base54_54,init54_54⟩
def base54_55 : Nat := baseWord 54 55
theorem init54_55 : initialOK (boxAt 54 55) (cachedGrid 54 55) base54_55 = true ∧
    basicTree 54 55 base54_55 = true := by
  have h : (initialOK (boxAt 54 55) (cachedGrid 54 55) base54_55 &&
      basicTree 54 55 base54_55) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_55 : Prepared 54 55 := Or.inr ⟨base54_55,init54_55⟩
def base54_56 : Nat := baseWord 54 56
theorem init54_56 : initialOK (boxAt 54 56) (cachedGrid 54 56) base54_56 = true ∧
    basicTree 54 56 base54_56 = true := by
  have h : (initialOK (boxAt 54 56) (cachedGrid 54 56) base54_56 &&
      basicTree 54 56 base54_56) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_56 : Prepared 54 56 := Or.inr ⟨base54_56,init54_56⟩
def base54_57 : Nat := baseWord 54 57
theorem init54_57 : initialOK (boxAt 54 57) (cachedGrid 54 57) base54_57 = true ∧
    basicTree 54 57 base54_57 = true := by
  have h : (initialOK (boxAt 54 57) (cachedGrid 54 57) base54_57 &&
      basicTree 54 57 base54_57) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_57 : Prepared 54 57 := Or.inr ⟨base54_57,init54_57⟩
def base54_58 : Nat := baseWord 54 58
theorem init54_58 : initialOK (boxAt 54 58) (cachedGrid 54 58) base54_58 = true ∧
    basicTree 54 58 base54_58 = true := by
  have h : (initialOK (boxAt 54 58) (cachedGrid 54 58) base54_58 &&
      basicTree 54 58 base54_58) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_58 : Prepared 54 58 := Or.inr ⟨base54_58,init54_58⟩
def base54_59 : Nat := baseWord 54 59
theorem init54_59 : initialOK (boxAt 54 59) (cachedGrid 54 59) base54_59 = true ∧
    basicTree 54 59 base54_59 = true := by
  have h : (initialOK (boxAt 54 59) (cachedGrid 54 59) base54_59 &&
      basicTree 54 59 base54_59) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_59 : Prepared 54 59 := Or.inr ⟨base54_59,init54_59⟩
def base54_60 : Nat := baseWord 54 60
theorem init54_60 : initialOK (boxAt 54 60) (cachedGrid 54 60) base54_60 = true ∧
    basicTree 54 60 base54_60 = true := by
  have h : (initialOK (boxAt 54 60) (cachedGrid 54 60) base54_60 &&
      basicTree 54 60 base54_60) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_60 : Prepared 54 60 := Or.inr ⟨base54_60,init54_60⟩
def base54_61 : Nat := baseWord 54 61
theorem init54_61 : initialOK (boxAt 54 61) (cachedGrid 54 61) base54_61 = true ∧
    basicTree 54 61 base54_61 = true := by
  have h : (initialOK (boxAt 54 61) (cachedGrid 54 61) base54_61 &&
      basicTree 54 61 base54_61) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_61 : Prepared 54 61 := Or.inr ⟨base54_61,init54_61⟩
def base54_62 : Nat := baseWord 54 62
theorem init54_62 : initialOK (boxAt 54 62) (cachedGrid 54 62) base54_62 = true ∧
    basicTree 54 62 base54_62 = true := by
  have h : (initialOK (boxAt 54 62) (cachedGrid 54 62) base54_62 &&
      basicTree 54 62 base54_62) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_62 : Prepared 54 62 := Or.inr ⟨base54_62,init54_62⟩
def base54_63 : Nat := baseWord 54 63
theorem init54_63 : initialOK (boxAt 54 63) (cachedGrid 54 63) base54_63 = true ∧
    basicTree 54 63 base54_63 = true := by
  have h : (initialOK (boxAt 54 63) (cachedGrid 54 63) base54_63 &&
      basicTree 54 63 base54_63) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_63 : Prepared 54 63 := Or.inr ⟨base54_63,init54_63⟩

end Stage8Universal.D512
