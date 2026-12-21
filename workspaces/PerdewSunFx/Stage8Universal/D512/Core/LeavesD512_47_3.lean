import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base47_48 : Nat := baseWord 47 48
theorem init47_48 : initialOK (boxAt 47 48) (cachedGrid 47 48) base47_48 = true ∧
    basicTree 47 48 base47_48 = true := by
  have h : (initialOK (boxAt 47 48) (cachedGrid 47 48) base47_48 &&
      basicTree 47 48 base47_48) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_48 : Prepared 47 48 := Or.inr ⟨base47_48,init47_48⟩
def base47_49 : Nat := baseWord 47 49
theorem init47_49 : initialOK (boxAt 47 49) (cachedGrid 47 49) base47_49 = true ∧
    basicTree 47 49 base47_49 = true := by
  have h : (initialOK (boxAt 47 49) (cachedGrid 47 49) base47_49 &&
      basicTree 47 49 base47_49) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_49 : Prepared 47 49 := Or.inr ⟨base47_49,init47_49⟩
def base47_50 : Nat := baseWord 47 50
theorem init47_50 : initialOK (boxAt 47 50) (cachedGrid 47 50) base47_50 = true ∧
    basicTree 47 50 base47_50 = true := by
  have h : (initialOK (boxAt 47 50) (cachedGrid 47 50) base47_50 &&
      basicTree 47 50 base47_50) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_50 : Prepared 47 50 := Or.inr ⟨base47_50,init47_50⟩
def base47_51 : Nat := baseWord 47 51
theorem init47_51 : initialOK (boxAt 47 51) (cachedGrid 47 51) base47_51 = true ∧
    basicTree 47 51 base47_51 = true := by
  have h : (initialOK (boxAt 47 51) (cachedGrid 47 51) base47_51 &&
      basicTree 47 51 base47_51) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_51 : Prepared 47 51 := Or.inr ⟨base47_51,init47_51⟩
def base47_52 : Nat := baseWord 47 52
theorem init47_52 : initialOK (boxAt 47 52) (cachedGrid 47 52) base47_52 = true ∧
    basicTree 47 52 base47_52 = true := by
  have h : (initialOK (boxAt 47 52) (cachedGrid 47 52) base47_52 &&
      basicTree 47 52 base47_52) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_52 : Prepared 47 52 := Or.inr ⟨base47_52,init47_52⟩
def base47_53 : Nat := baseWord 47 53
theorem init47_53 : initialOK (boxAt 47 53) (cachedGrid 47 53) base47_53 = true ∧
    basicTree 47 53 base47_53 = true := by
  have h : (initialOK (boxAt 47 53) (cachedGrid 47 53) base47_53 &&
      basicTree 47 53 base47_53) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_53 : Prepared 47 53 := Or.inr ⟨base47_53,init47_53⟩
def base47_54 : Nat := baseWord 47 54
theorem init47_54 : initialOK (boxAt 47 54) (cachedGrid 47 54) base47_54 = true ∧
    basicTree 47 54 base47_54 = true := by
  have h : (initialOK (boxAt 47 54) (cachedGrid 47 54) base47_54 &&
      basicTree 47 54 base47_54) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_54 : Prepared 47 54 := Or.inr ⟨base47_54,init47_54⟩
def base47_55 : Nat := baseWord 47 55
theorem init47_55 : initialOK (boxAt 47 55) (cachedGrid 47 55) base47_55 = true ∧
    basicTree 47 55 base47_55 = true := by
  have h : (initialOK (boxAt 47 55) (cachedGrid 47 55) base47_55 &&
      basicTree 47 55 base47_55) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_55 : Prepared 47 55 := Or.inr ⟨base47_55,init47_55⟩
def base47_56 : Nat := baseWord 47 56
theorem init47_56 : initialOK (boxAt 47 56) (cachedGrid 47 56) base47_56 = true ∧
    basicTree 47 56 base47_56 = true := by
  have h : (initialOK (boxAt 47 56) (cachedGrid 47 56) base47_56 &&
      basicTree 47 56 base47_56) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_56 : Prepared 47 56 := Or.inr ⟨base47_56,init47_56⟩
def base47_57 : Nat := baseWord 47 57
theorem init47_57 : initialOK (boxAt 47 57) (cachedGrid 47 57) base47_57 = true ∧
    basicTree 47 57 base47_57 = true := by
  have h : (initialOK (boxAt 47 57) (cachedGrid 47 57) base47_57 &&
      basicTree 47 57 base47_57) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_57 : Prepared 47 57 := Or.inr ⟨base47_57,init47_57⟩
def base47_58 : Nat := baseWord 47 58
theorem init47_58 : initialOK (boxAt 47 58) (cachedGrid 47 58) base47_58 = true ∧
    basicTree 47 58 base47_58 = true := by
  have h : (initialOK (boxAt 47 58) (cachedGrid 47 58) base47_58 &&
      basicTree 47 58 base47_58) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_58 : Prepared 47 58 := Or.inr ⟨base47_58,init47_58⟩
def base47_59 : Nat := baseWord 47 59
theorem init47_59 : initialOK (boxAt 47 59) (cachedGrid 47 59) base47_59 = true ∧
    basicTree 47 59 base47_59 = true := by
  have h : (initialOK (boxAt 47 59) (cachedGrid 47 59) base47_59 &&
      basicTree 47 59 base47_59) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_59 : Prepared 47 59 := Or.inr ⟨base47_59,init47_59⟩
def base47_60 : Nat := baseWord 47 60
theorem init47_60 : initialOK (boxAt 47 60) (cachedGrid 47 60) base47_60 = true ∧
    basicTree 47 60 base47_60 = true := by
  have h : (initialOK (boxAt 47 60) (cachedGrid 47 60) base47_60 &&
      basicTree 47 60 base47_60) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_60 : Prepared 47 60 := Or.inr ⟨base47_60,init47_60⟩
def base47_61 : Nat := baseWord 47 61
theorem init47_61 : initialOK (boxAt 47 61) (cachedGrid 47 61) base47_61 = true ∧
    basicTree 47 61 base47_61 = true := by
  have h : (initialOK (boxAt 47 61) (cachedGrid 47 61) base47_61 &&
      basicTree 47 61 base47_61) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_61 : Prepared 47 61 := Or.inr ⟨base47_61,init47_61⟩
def base47_62 : Nat := baseWord 47 62
theorem init47_62 : initialOK (boxAt 47 62) (cachedGrid 47 62) base47_62 = true ∧
    basicTree 47 62 base47_62 = true := by
  have h : (initialOK (boxAt 47 62) (cachedGrid 47 62) base47_62 &&
      basicTree 47 62 base47_62) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_62 : Prepared 47 62 := Or.inr ⟨base47_62,init47_62⟩
def base47_63 : Nat := baseWord 47 63
theorem init47_63 : initialOK (boxAt 47 63) (cachedGrid 47 63) base47_63 = true ∧
    basicTree 47 63 base47_63 = true := by
  have h : (initialOK (boxAt 47 63) (cachedGrid 47 63) base47_63 &&
      basicTree 47 63 base47_63) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_63 : Prepared 47 63 := Or.inr ⟨base47_63,init47_63⟩

end Stage8Universal.D512
