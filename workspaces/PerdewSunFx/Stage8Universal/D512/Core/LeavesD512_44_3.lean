import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base44_48 : Nat := baseWord 44 48
theorem init44_48 : initialOK (boxAt 44 48) (cachedGrid 44 48) base44_48 = true ∧
    basicTree 44 48 base44_48 = true := by
  have h : (initialOK (boxAt 44 48) (cachedGrid 44 48) base44_48 &&
      basicTree 44 48 base44_48) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_48 : Prepared 44 48 := Or.inr ⟨base44_48,init44_48⟩
def base44_49 : Nat := baseWord 44 49
theorem init44_49 : initialOK (boxAt 44 49) (cachedGrid 44 49) base44_49 = true ∧
    basicTree 44 49 base44_49 = true := by
  have h : (initialOK (boxAt 44 49) (cachedGrid 44 49) base44_49 &&
      basicTree 44 49 base44_49) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_49 : Prepared 44 49 := Or.inr ⟨base44_49,init44_49⟩
def base44_50 : Nat := baseWord 44 50
theorem init44_50 : initialOK (boxAt 44 50) (cachedGrid 44 50) base44_50 = true ∧
    basicTree 44 50 base44_50 = true := by
  have h : (initialOK (boxAt 44 50) (cachedGrid 44 50) base44_50 &&
      basicTree 44 50 base44_50) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_50 : Prepared 44 50 := Or.inr ⟨base44_50,init44_50⟩
def base44_51 : Nat := baseWord 44 51
theorem init44_51 : initialOK (boxAt 44 51) (cachedGrid 44 51) base44_51 = true ∧
    basicTree 44 51 base44_51 = true := by
  have h : (initialOK (boxAt 44 51) (cachedGrid 44 51) base44_51 &&
      basicTree 44 51 base44_51) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_51 : Prepared 44 51 := Or.inr ⟨base44_51,init44_51⟩
def base44_52 : Nat := baseWord 44 52
theorem init44_52 : initialOK (boxAt 44 52) (cachedGrid 44 52) base44_52 = true ∧
    basicTree 44 52 base44_52 = true := by
  have h : (initialOK (boxAt 44 52) (cachedGrid 44 52) base44_52 &&
      basicTree 44 52 base44_52) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_52 : Prepared 44 52 := Or.inr ⟨base44_52,init44_52⟩
def base44_53 : Nat := baseWord 44 53
theorem init44_53 : initialOK (boxAt 44 53) (cachedGrid 44 53) base44_53 = true ∧
    basicTree 44 53 base44_53 = true := by
  have h : (initialOK (boxAt 44 53) (cachedGrid 44 53) base44_53 &&
      basicTree 44 53 base44_53) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_53 : Prepared 44 53 := Or.inr ⟨base44_53,init44_53⟩
def base44_54 : Nat := baseWord 44 54
theorem init44_54 : initialOK (boxAt 44 54) (cachedGrid 44 54) base44_54 = true ∧
    basicTree 44 54 base44_54 = true := by
  have h : (initialOK (boxAt 44 54) (cachedGrid 44 54) base44_54 &&
      basicTree 44 54 base44_54) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_54 : Prepared 44 54 := Or.inr ⟨base44_54,init44_54⟩
def base44_55 : Nat := baseWord 44 55
theorem init44_55 : initialOK (boxAt 44 55) (cachedGrid 44 55) base44_55 = true ∧
    basicTree 44 55 base44_55 = true := by
  have h : (initialOK (boxAt 44 55) (cachedGrid 44 55) base44_55 &&
      basicTree 44 55 base44_55) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_55 : Prepared 44 55 := Or.inr ⟨base44_55,init44_55⟩
def base44_56 : Nat := baseWord 44 56
theorem init44_56 : initialOK (boxAt 44 56) (cachedGrid 44 56) base44_56 = true ∧
    basicTree 44 56 base44_56 = true := by
  have h : (initialOK (boxAt 44 56) (cachedGrid 44 56) base44_56 &&
      basicTree 44 56 base44_56) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_56 : Prepared 44 56 := Or.inr ⟨base44_56,init44_56⟩
def base44_57 : Nat := baseWord 44 57
theorem init44_57 : initialOK (boxAt 44 57) (cachedGrid 44 57) base44_57 = true ∧
    basicTree 44 57 base44_57 = true := by
  have h : (initialOK (boxAt 44 57) (cachedGrid 44 57) base44_57 &&
      basicTree 44 57 base44_57) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_57 : Prepared 44 57 := Or.inr ⟨base44_57,init44_57⟩
def base44_58 : Nat := baseWord 44 58
theorem init44_58 : initialOK (boxAt 44 58) (cachedGrid 44 58) base44_58 = true ∧
    basicTree 44 58 base44_58 = true := by
  have h : (initialOK (boxAt 44 58) (cachedGrid 44 58) base44_58 &&
      basicTree 44 58 base44_58) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_58 : Prepared 44 58 := Or.inr ⟨base44_58,init44_58⟩
def base44_59 : Nat := baseWord 44 59
theorem init44_59 : initialOK (boxAt 44 59) (cachedGrid 44 59) base44_59 = true ∧
    basicTree 44 59 base44_59 = true := by
  have h : (initialOK (boxAt 44 59) (cachedGrid 44 59) base44_59 &&
      basicTree 44 59 base44_59) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_59 : Prepared 44 59 := Or.inr ⟨base44_59,init44_59⟩
def base44_60 : Nat := baseWord 44 60
theorem init44_60 : initialOK (boxAt 44 60) (cachedGrid 44 60) base44_60 = true ∧
    basicTree 44 60 base44_60 = true := by
  have h : (initialOK (boxAt 44 60) (cachedGrid 44 60) base44_60 &&
      basicTree 44 60 base44_60) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_60 : Prepared 44 60 := Or.inr ⟨base44_60,init44_60⟩
def base44_61 : Nat := baseWord 44 61
theorem init44_61 : initialOK (boxAt 44 61) (cachedGrid 44 61) base44_61 = true ∧
    basicTree 44 61 base44_61 = true := by
  have h : (initialOK (boxAt 44 61) (cachedGrid 44 61) base44_61 &&
      basicTree 44 61 base44_61) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_61 : Prepared 44 61 := Or.inr ⟨base44_61,init44_61⟩
def base44_62 : Nat := baseWord 44 62
theorem init44_62 : initialOK (boxAt 44 62) (cachedGrid 44 62) base44_62 = true ∧
    basicTree 44 62 base44_62 = true := by
  have h : (initialOK (boxAt 44 62) (cachedGrid 44 62) base44_62 &&
      basicTree 44 62 base44_62) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_62 : Prepared 44 62 := Or.inr ⟨base44_62,init44_62⟩
def base44_63 : Nat := baseWord 44 63
theorem init44_63 : initialOK (boxAt 44 63) (cachedGrid 44 63) base44_63 = true ∧
    basicTree 44 63 base44_63 = true := by
  have h : (initialOK (boxAt 44 63) (cachedGrid 44 63) base44_63 &&
      basicTree 44 63 base44_63) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_63 : Prepared 44 63 := Or.inr ⟨base44_63,init44_63⟩

end Stage8Universal.D512
