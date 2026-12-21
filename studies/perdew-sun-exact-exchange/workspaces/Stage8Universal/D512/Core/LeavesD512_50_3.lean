import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base50_48 : Nat := baseWord 50 48
theorem init50_48 : initialOK (boxAt 50 48) (cachedGrid 50 48) base50_48 = true ∧
    basicTree 50 48 base50_48 = true := by
  have h : (initialOK (boxAt 50 48) (cachedGrid 50 48) base50_48 &&
      basicTree 50 48 base50_48) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_48 : Prepared 50 48 := Or.inr ⟨base50_48,init50_48⟩
def base50_49 : Nat := baseWord 50 49
theorem init50_49 : initialOK (boxAt 50 49) (cachedGrid 50 49) base50_49 = true ∧
    basicTree 50 49 base50_49 = true := by
  have h : (initialOK (boxAt 50 49) (cachedGrid 50 49) base50_49 &&
      basicTree 50 49 base50_49) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_49 : Prepared 50 49 := Or.inr ⟨base50_49,init50_49⟩
def base50_50 : Nat := baseWord 50 50
theorem init50_50 : initialOK (boxAt 50 50) (cachedGrid 50 50) base50_50 = true ∧
    basicTree 50 50 base50_50 = true := by
  have h : (initialOK (boxAt 50 50) (cachedGrid 50 50) base50_50 &&
      basicTree 50 50 base50_50) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_50 : Prepared 50 50 := Or.inr ⟨base50_50,init50_50⟩
def base50_51 : Nat := baseWord 50 51
theorem init50_51 : initialOK (boxAt 50 51) (cachedGrid 50 51) base50_51 = true ∧
    basicTree 50 51 base50_51 = true := by
  have h : (initialOK (boxAt 50 51) (cachedGrid 50 51) base50_51 &&
      basicTree 50 51 base50_51) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_51 : Prepared 50 51 := Or.inr ⟨base50_51,init50_51⟩
def base50_52 : Nat := baseWord 50 52
theorem init50_52 : initialOK (boxAt 50 52) (cachedGrid 50 52) base50_52 = true ∧
    basicTree 50 52 base50_52 = true := by
  have h : (initialOK (boxAt 50 52) (cachedGrid 50 52) base50_52 &&
      basicTree 50 52 base50_52) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_52 : Prepared 50 52 := Or.inr ⟨base50_52,init50_52⟩
def base50_53 : Nat := baseWord 50 53
theorem init50_53 : initialOK (boxAt 50 53) (cachedGrid 50 53) base50_53 = true ∧
    basicTree 50 53 base50_53 = true := by
  have h : (initialOK (boxAt 50 53) (cachedGrid 50 53) base50_53 &&
      basicTree 50 53 base50_53) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_53 : Prepared 50 53 := Or.inr ⟨base50_53,init50_53⟩
def base50_54 : Nat := baseWord 50 54
theorem init50_54 : initialOK (boxAt 50 54) (cachedGrid 50 54) base50_54 = true ∧
    basicTree 50 54 base50_54 = true := by
  have h : (initialOK (boxAt 50 54) (cachedGrid 50 54) base50_54 &&
      basicTree 50 54 base50_54) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_54 : Prepared 50 54 := Or.inr ⟨base50_54,init50_54⟩
def base50_55 : Nat := baseWord 50 55
theorem init50_55 : initialOK (boxAt 50 55) (cachedGrid 50 55) base50_55 = true ∧
    basicTree 50 55 base50_55 = true := by
  have h : (initialOK (boxAt 50 55) (cachedGrid 50 55) base50_55 &&
      basicTree 50 55 base50_55) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_55 : Prepared 50 55 := Or.inr ⟨base50_55,init50_55⟩
def base50_56 : Nat := baseWord 50 56
theorem init50_56 : initialOK (boxAt 50 56) (cachedGrid 50 56) base50_56 = true ∧
    basicTree 50 56 base50_56 = true := by
  have h : (initialOK (boxAt 50 56) (cachedGrid 50 56) base50_56 &&
      basicTree 50 56 base50_56) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_56 : Prepared 50 56 := Or.inr ⟨base50_56,init50_56⟩
def base50_57 : Nat := baseWord 50 57
theorem init50_57 : initialOK (boxAt 50 57) (cachedGrid 50 57) base50_57 = true ∧
    basicTree 50 57 base50_57 = true := by
  have h : (initialOK (boxAt 50 57) (cachedGrid 50 57) base50_57 &&
      basicTree 50 57 base50_57) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_57 : Prepared 50 57 := Or.inr ⟨base50_57,init50_57⟩
def base50_58 : Nat := baseWord 50 58
theorem init50_58 : initialOK (boxAt 50 58) (cachedGrid 50 58) base50_58 = true ∧
    basicTree 50 58 base50_58 = true := by
  have h : (initialOK (boxAt 50 58) (cachedGrid 50 58) base50_58 &&
      basicTree 50 58 base50_58) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_58 : Prepared 50 58 := Or.inr ⟨base50_58,init50_58⟩
def base50_59 : Nat := baseWord 50 59
theorem init50_59 : initialOK (boxAt 50 59) (cachedGrid 50 59) base50_59 = true ∧
    basicTree 50 59 base50_59 = true := by
  have h : (initialOK (boxAt 50 59) (cachedGrid 50 59) base50_59 &&
      basicTree 50 59 base50_59) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_59 : Prepared 50 59 := Or.inr ⟨base50_59,init50_59⟩
def base50_60 : Nat := baseWord 50 60
theorem init50_60 : initialOK (boxAt 50 60) (cachedGrid 50 60) base50_60 = true ∧
    basicTree 50 60 base50_60 = true := by
  have h : (initialOK (boxAt 50 60) (cachedGrid 50 60) base50_60 &&
      basicTree 50 60 base50_60) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_60 : Prepared 50 60 := Or.inr ⟨base50_60,init50_60⟩
def base50_61 : Nat := baseWord 50 61
theorem init50_61 : initialOK (boxAt 50 61) (cachedGrid 50 61) base50_61 = true ∧
    basicTree 50 61 base50_61 = true := by
  have h : (initialOK (boxAt 50 61) (cachedGrid 50 61) base50_61 &&
      basicTree 50 61 base50_61) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_61 : Prepared 50 61 := Or.inr ⟨base50_61,init50_61⟩
def base50_62 : Nat := baseWord 50 62
theorem init50_62 : initialOK (boxAt 50 62) (cachedGrid 50 62) base50_62 = true ∧
    basicTree 50 62 base50_62 = true := by
  have h : (initialOK (boxAt 50 62) (cachedGrid 50 62) base50_62 &&
      basicTree 50 62 base50_62) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_62 : Prepared 50 62 := Or.inr ⟨base50_62,init50_62⟩
def base50_63 : Nat := baseWord 50 63
theorem init50_63 : initialOK (boxAt 50 63) (cachedGrid 50 63) base50_63 = true ∧
    basicTree 50 63 base50_63 = true := by
  have h : (initialOK (boxAt 50 63) (cachedGrid 50 63) base50_63 &&
      basicTree 50 63 base50_63) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_63 : Prepared 50 63 := Or.inr ⟨base50_63,init50_63⟩

end Stage8Universal.D512
