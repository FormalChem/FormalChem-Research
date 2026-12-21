import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_48 : Nat := baseWord 4 48
theorem init4_48 : initialOK (boxAt 4 48) (cachedGrid 4 48) base4_48 = true ∧
    basicTree 4 48 base4_48 = true := by
  have h : (initialOK (boxAt 4 48) (cachedGrid 4 48) base4_48 &&
      basicTree 4 48 base4_48) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_48 : Prepared 4 48 := Or.inr ⟨base4_48,init4_48⟩
def base4_49 : Nat := baseWord 4 49
theorem init4_49 : initialOK (boxAt 4 49) (cachedGrid 4 49) base4_49 = true ∧
    basicTree 4 49 base4_49 = true := by
  have h : (initialOK (boxAt 4 49) (cachedGrid 4 49) base4_49 &&
      basicTree 4 49 base4_49) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_49 : Prepared 4 49 := Or.inr ⟨base4_49,init4_49⟩
def base4_50 : Nat := baseWord 4 50
theorem init4_50 : initialOK (boxAt 4 50) (cachedGrid 4 50) base4_50 = true ∧
    basicTree 4 50 base4_50 = true := by
  have h : (initialOK (boxAt 4 50) (cachedGrid 4 50) base4_50 &&
      basicTree 4 50 base4_50) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_50 : Prepared 4 50 := Or.inr ⟨base4_50,init4_50⟩
def base4_51 : Nat := baseWord 4 51
theorem init4_51 : initialOK (boxAt 4 51) (cachedGrid 4 51) base4_51 = true ∧
    basicTree 4 51 base4_51 = true := by
  have h : (initialOK (boxAt 4 51) (cachedGrid 4 51) base4_51 &&
      basicTree 4 51 base4_51) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_51 : Prepared 4 51 := Or.inr ⟨base4_51,init4_51⟩
def base4_52 : Nat := baseWord 4 52
theorem init4_52 : initialOK (boxAt 4 52) (cachedGrid 4 52) base4_52 = true ∧
    basicTree 4 52 base4_52 = true := by
  have h : (initialOK (boxAt 4 52) (cachedGrid 4 52) base4_52 &&
      basicTree 4 52 base4_52) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_52 : Prepared 4 52 := Or.inr ⟨base4_52,init4_52⟩
def base4_53 : Nat := baseWord 4 53
theorem init4_53 : initialOK (boxAt 4 53) (cachedGrid 4 53) base4_53 = true ∧
    basicTree 4 53 base4_53 = true := by
  have h : (initialOK (boxAt 4 53) (cachedGrid 4 53) base4_53 &&
      basicTree 4 53 base4_53) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_53 : Prepared 4 53 := Or.inr ⟨base4_53,init4_53⟩
def base4_54 : Nat := baseWord 4 54
theorem init4_54 : initialOK (boxAt 4 54) (cachedGrid 4 54) base4_54 = true ∧
    basicTree 4 54 base4_54 = true := by
  have h : (initialOK (boxAt 4 54) (cachedGrid 4 54) base4_54 &&
      basicTree 4 54 base4_54) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_54 : Prepared 4 54 := Or.inr ⟨base4_54,init4_54⟩
def base4_55 : Nat := baseWord 4 55
theorem init4_55 : initialOK (boxAt 4 55) (cachedGrid 4 55) base4_55 = true ∧
    basicTree 4 55 base4_55 = true := by
  have h : (initialOK (boxAt 4 55) (cachedGrid 4 55) base4_55 &&
      basicTree 4 55 base4_55) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_55 : Prepared 4 55 := Or.inr ⟨base4_55,init4_55⟩
def base4_56 : Nat := baseWord 4 56
theorem init4_56 : initialOK (boxAt 4 56) (cachedGrid 4 56) base4_56 = true ∧
    basicTree 4 56 base4_56 = true := by
  have h : (initialOK (boxAt 4 56) (cachedGrid 4 56) base4_56 &&
      basicTree 4 56 base4_56) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_56 : Prepared 4 56 := Or.inr ⟨base4_56,init4_56⟩
def base4_57 : Nat := baseWord 4 57
theorem init4_57 : initialOK (boxAt 4 57) (cachedGrid 4 57) base4_57 = true ∧
    basicTree 4 57 base4_57 = true := by
  have h : (initialOK (boxAt 4 57) (cachedGrid 4 57) base4_57 &&
      basicTree 4 57 base4_57) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_57 : Prepared 4 57 := Or.inr ⟨base4_57,init4_57⟩
def base4_58 : Nat := baseWord 4 58
theorem init4_58 : initialOK (boxAt 4 58) (cachedGrid 4 58) base4_58 = true ∧
    basicTree 4 58 base4_58 = true := by
  have h : (initialOK (boxAt 4 58) (cachedGrid 4 58) base4_58 &&
      basicTree 4 58 base4_58) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_58 : Prepared 4 58 := Or.inr ⟨base4_58,init4_58⟩
def base4_59 : Nat := baseWord 4 59
theorem init4_59 : initialOK (boxAt 4 59) (cachedGrid 4 59) base4_59 = true ∧
    basicTree 4 59 base4_59 = true := by
  have h : (initialOK (boxAt 4 59) (cachedGrid 4 59) base4_59 &&
      basicTree 4 59 base4_59) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_59 : Prepared 4 59 := Or.inr ⟨base4_59,init4_59⟩
def base4_60 : Nat := baseWord 4 60
theorem init4_60 : initialOK (boxAt 4 60) (cachedGrid 4 60) base4_60 = true ∧
    basicTree 4 60 base4_60 = true := by
  have h : (initialOK (boxAt 4 60) (cachedGrid 4 60) base4_60 &&
      basicTree 4 60 base4_60) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_60 : Prepared 4 60 := Or.inr ⟨base4_60,init4_60⟩
def base4_61 : Nat := baseWord 4 61
theorem init4_61 : initialOK (boxAt 4 61) (cachedGrid 4 61) base4_61 = true ∧
    basicTree 4 61 base4_61 = true := by
  have h : (initialOK (boxAt 4 61) (cachedGrid 4 61) base4_61 &&
      basicTree 4 61 base4_61) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_61 : Prepared 4 61 := Or.inr ⟨base4_61,init4_61⟩
def base4_62 : Nat := baseWord 4 62
theorem init4_62 : initialOK (boxAt 4 62) (cachedGrid 4 62) base4_62 = true ∧
    basicTree 4 62 base4_62 = true := by
  have h : (initialOK (boxAt 4 62) (cachedGrid 4 62) base4_62 &&
      basicTree 4 62 base4_62) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_62 : Prepared 4 62 := Or.inr ⟨base4_62,init4_62⟩
def base4_63 : Nat := baseWord 4 63
theorem init4_63 : initialOK (boxAt 4 63) (cachedGrid 4 63) base4_63 = true ∧
    basicTree 4 63 base4_63 = true := by
  have h : (initialOK (boxAt 4 63) (cachedGrid 4 63) base4_63 &&
      basicTree 4 63 base4_63) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_63 : Prepared 4 63 := Or.inr ⟨base4_63,init4_63⟩

end Stage8Universal.D512
