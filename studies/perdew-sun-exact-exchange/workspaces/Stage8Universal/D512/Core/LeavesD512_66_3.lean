import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base66_48 : Nat := baseWord 66 48
theorem init66_48 : initialOK (boxAt 66 48) (cachedGrid 66 48) base66_48 = true ∧
    basicTree 66 48 base66_48 = true := by
  have h : (initialOK (boxAt 66 48) (cachedGrid 66 48) base66_48 &&
      basicTree 66 48 base66_48) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_48 : Prepared 66 48 := Or.inr ⟨base66_48,init66_48⟩
def base66_49 : Nat := baseWord 66 49
theorem init66_49 : initialOK (boxAt 66 49) (cachedGrid 66 49) base66_49 = true ∧
    basicTree 66 49 base66_49 = true := by
  have h : (initialOK (boxAt 66 49) (cachedGrid 66 49) base66_49 &&
      basicTree 66 49 base66_49) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_49 : Prepared 66 49 := Or.inr ⟨base66_49,init66_49⟩
def base66_50 : Nat := baseWord 66 50
theorem init66_50 : initialOK (boxAt 66 50) (cachedGrid 66 50) base66_50 = true ∧
    basicTree 66 50 base66_50 = true := by
  have h : (initialOK (boxAt 66 50) (cachedGrid 66 50) base66_50 &&
      basicTree 66 50 base66_50) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_50 : Prepared 66 50 := Or.inr ⟨base66_50,init66_50⟩
def base66_51 : Nat := baseWord 66 51
theorem init66_51 : initialOK (boxAt 66 51) (cachedGrid 66 51) base66_51 = true ∧
    basicTree 66 51 base66_51 = true := by
  have h : (initialOK (boxAt 66 51) (cachedGrid 66 51) base66_51 &&
      basicTree 66 51 base66_51) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_51 : Prepared 66 51 := Or.inr ⟨base66_51,init66_51⟩
def base66_52 : Nat := baseWord 66 52
theorem init66_52 : initialOK (boxAt 66 52) (cachedGrid 66 52) base66_52 = true ∧
    basicTree 66 52 base66_52 = true := by
  have h : (initialOK (boxAt 66 52) (cachedGrid 66 52) base66_52 &&
      basicTree 66 52 base66_52) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_52 : Prepared 66 52 := Or.inr ⟨base66_52,init66_52⟩
def base66_53 : Nat := baseWord 66 53
theorem init66_53 : initialOK (boxAt 66 53) (cachedGrid 66 53) base66_53 = true ∧
    basicTree 66 53 base66_53 = true := by
  have h : (initialOK (boxAt 66 53) (cachedGrid 66 53) base66_53 &&
      basicTree 66 53 base66_53) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_53 : Prepared 66 53 := Or.inr ⟨base66_53,init66_53⟩
def base66_54 : Nat := baseWord 66 54
theorem init66_54 : initialOK (boxAt 66 54) (cachedGrid 66 54) base66_54 = true ∧
    basicTree 66 54 base66_54 = true := by
  have h : (initialOK (boxAt 66 54) (cachedGrid 66 54) base66_54 &&
      basicTree 66 54 base66_54) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_54 : Prepared 66 54 := Or.inr ⟨base66_54,init66_54⟩
def base66_55 : Nat := baseWord 66 55
theorem init66_55 : initialOK (boxAt 66 55) (cachedGrid 66 55) base66_55 = true ∧
    basicTree 66 55 base66_55 = true := by
  have h : (initialOK (boxAt 66 55) (cachedGrid 66 55) base66_55 &&
      basicTree 66 55 base66_55) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_55 : Prepared 66 55 := Or.inr ⟨base66_55,init66_55⟩
def base66_56 : Nat := baseWord 66 56
theorem init66_56 : initialOK (boxAt 66 56) (cachedGrid 66 56) base66_56 = true ∧
    basicTree 66 56 base66_56 = true := by
  have h : (initialOK (boxAt 66 56) (cachedGrid 66 56) base66_56 &&
      basicTree 66 56 base66_56) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_56 : Prepared 66 56 := Or.inr ⟨base66_56,init66_56⟩
def base66_57 : Nat := baseWord 66 57
theorem init66_57 : initialOK (boxAt 66 57) (cachedGrid 66 57) base66_57 = true ∧
    basicTree 66 57 base66_57 = true := by
  have h : (initialOK (boxAt 66 57) (cachedGrid 66 57) base66_57 &&
      basicTree 66 57 base66_57) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_57 : Prepared 66 57 := Or.inr ⟨base66_57,init66_57⟩
def base66_58 : Nat := baseWord 66 58
theorem init66_58 : initialOK (boxAt 66 58) (cachedGrid 66 58) base66_58 = true ∧
    basicTree 66 58 base66_58 = true := by
  have h : (initialOK (boxAt 66 58) (cachedGrid 66 58) base66_58 &&
      basicTree 66 58 base66_58) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_58 : Prepared 66 58 := Or.inr ⟨base66_58,init66_58⟩
theorem prep66_59 : Prepared 66 59 := Or.inl (by decide +kernel)
theorem prep66_60 : Prepared 66 60 := Or.inl (by decide +kernel)
theorem prep66_61 : Prepared 66 61 := Or.inl (by decide +kernel)
theorem prep66_62 : Prepared 66 62 := Or.inl (by decide +kernel)
theorem prep66_63 : Prepared 66 63 := Or.inl (by decide +kernel)

end Stage8Universal.D512
