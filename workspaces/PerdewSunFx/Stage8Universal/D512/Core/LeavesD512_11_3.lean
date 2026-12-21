import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_48 : Nat := baseWord 11 48
theorem init11_48 : initialOK (boxAt 11 48) (cachedGrid 11 48) base11_48 = true ∧
    basicTree 11 48 base11_48 = true := by
  have h : (initialOK (boxAt 11 48) (cachedGrid 11 48) base11_48 &&
      basicTree 11 48 base11_48) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_48 : Prepared 11 48 := Or.inr ⟨base11_48,init11_48⟩
def base11_49 : Nat := baseWord 11 49
theorem init11_49 : initialOK (boxAt 11 49) (cachedGrid 11 49) base11_49 = true ∧
    basicTree 11 49 base11_49 = true := by
  have h : (initialOK (boxAt 11 49) (cachedGrid 11 49) base11_49 &&
      basicTree 11 49 base11_49) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_49 : Prepared 11 49 := Or.inr ⟨base11_49,init11_49⟩
def base11_50 : Nat := baseWord 11 50
theorem init11_50 : initialOK (boxAt 11 50) (cachedGrid 11 50) base11_50 = true ∧
    basicTree 11 50 base11_50 = true := by
  have h : (initialOK (boxAt 11 50) (cachedGrid 11 50) base11_50 &&
      basicTree 11 50 base11_50) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_50 : Prepared 11 50 := Or.inr ⟨base11_50,init11_50⟩
def base11_51 : Nat := baseWord 11 51
theorem init11_51 : initialOK (boxAt 11 51) (cachedGrid 11 51) base11_51 = true ∧
    basicTree 11 51 base11_51 = true := by
  have h : (initialOK (boxAt 11 51) (cachedGrid 11 51) base11_51 &&
      basicTree 11 51 base11_51) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_51 : Prepared 11 51 := Or.inr ⟨base11_51,init11_51⟩
def base11_52 : Nat := baseWord 11 52
theorem init11_52 : initialOK (boxAt 11 52) (cachedGrid 11 52) base11_52 = true ∧
    basicTree 11 52 base11_52 = true := by
  have h : (initialOK (boxAt 11 52) (cachedGrid 11 52) base11_52 &&
      basicTree 11 52 base11_52) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_52 : Prepared 11 52 := Or.inr ⟨base11_52,init11_52⟩
def base11_53 : Nat := baseWord 11 53
theorem init11_53 : initialOK (boxAt 11 53) (cachedGrid 11 53) base11_53 = true ∧
    basicTree 11 53 base11_53 = true := by
  have h : (initialOK (boxAt 11 53) (cachedGrid 11 53) base11_53 &&
      basicTree 11 53 base11_53) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_53 : Prepared 11 53 := Or.inr ⟨base11_53,init11_53⟩
def base11_54 : Nat := baseWord 11 54
theorem init11_54 : initialOK (boxAt 11 54) (cachedGrid 11 54) base11_54 = true ∧
    basicTree 11 54 base11_54 = true := by
  have h : (initialOK (boxAt 11 54) (cachedGrid 11 54) base11_54 &&
      basicTree 11 54 base11_54) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_54 : Prepared 11 54 := Or.inr ⟨base11_54,init11_54⟩
def base11_55 : Nat := baseWord 11 55
theorem init11_55 : initialOK (boxAt 11 55) (cachedGrid 11 55) base11_55 = true ∧
    basicTree 11 55 base11_55 = true := by
  have h : (initialOK (boxAt 11 55) (cachedGrid 11 55) base11_55 &&
      basicTree 11 55 base11_55) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_55 : Prepared 11 55 := Or.inr ⟨base11_55,init11_55⟩
def base11_56 : Nat := baseWord 11 56
theorem init11_56 : initialOK (boxAt 11 56) (cachedGrid 11 56) base11_56 = true ∧
    basicTree 11 56 base11_56 = true := by
  have h : (initialOK (boxAt 11 56) (cachedGrid 11 56) base11_56 &&
      basicTree 11 56 base11_56) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_56 : Prepared 11 56 := Or.inr ⟨base11_56,init11_56⟩
def base11_57 : Nat := baseWord 11 57
theorem init11_57 : initialOK (boxAt 11 57) (cachedGrid 11 57) base11_57 = true ∧
    basicTree 11 57 base11_57 = true := by
  have h : (initialOK (boxAt 11 57) (cachedGrid 11 57) base11_57 &&
      basicTree 11 57 base11_57) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_57 : Prepared 11 57 := Or.inr ⟨base11_57,init11_57⟩
def base11_58 : Nat := baseWord 11 58
theorem init11_58 : initialOK (boxAt 11 58) (cachedGrid 11 58) base11_58 = true ∧
    basicTree 11 58 base11_58 = true := by
  have h : (initialOK (boxAt 11 58) (cachedGrid 11 58) base11_58 &&
      basicTree 11 58 base11_58) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_58 : Prepared 11 58 := Or.inr ⟨base11_58,init11_58⟩
def base11_59 : Nat := baseWord 11 59
theorem init11_59 : initialOK (boxAt 11 59) (cachedGrid 11 59) base11_59 = true ∧
    basicTree 11 59 base11_59 = true := by
  have h : (initialOK (boxAt 11 59) (cachedGrid 11 59) base11_59 &&
      basicTree 11 59 base11_59) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_59 : Prepared 11 59 := Or.inr ⟨base11_59,init11_59⟩
def base11_60 : Nat := baseWord 11 60
theorem init11_60 : initialOK (boxAt 11 60) (cachedGrid 11 60) base11_60 = true ∧
    basicTree 11 60 base11_60 = true := by
  have h : (initialOK (boxAt 11 60) (cachedGrid 11 60) base11_60 &&
      basicTree 11 60 base11_60) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_60 : Prepared 11 60 := Or.inr ⟨base11_60,init11_60⟩
def base11_61 : Nat := baseWord 11 61
theorem init11_61 : initialOK (boxAt 11 61) (cachedGrid 11 61) base11_61 = true ∧
    basicTree 11 61 base11_61 = true := by
  have h : (initialOK (boxAt 11 61) (cachedGrid 11 61) base11_61 &&
      basicTree 11 61 base11_61) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_61 : Prepared 11 61 := Or.inr ⟨base11_61,init11_61⟩
def base11_62 : Nat := baseWord 11 62
theorem init11_62 : initialOK (boxAt 11 62) (cachedGrid 11 62) base11_62 = true ∧
    basicTree 11 62 base11_62 = true := by
  have h : (initialOK (boxAt 11 62) (cachedGrid 11 62) base11_62 &&
      basicTree 11 62 base11_62) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_62 : Prepared 11 62 := Or.inr ⟨base11_62,init11_62⟩
def base11_63 : Nat := baseWord 11 63
theorem init11_63 : initialOK (boxAt 11 63) (cachedGrid 11 63) base11_63 = true ∧
    basicTree 11 63 base11_63 = true := by
  have h : (initialOK (boxAt 11 63) (cachedGrid 11 63) base11_63 &&
      basicTree 11 63 base11_63) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_63 : Prepared 11 63 := Or.inr ⟨base11_63,init11_63⟩

end Stage8Universal.D512
