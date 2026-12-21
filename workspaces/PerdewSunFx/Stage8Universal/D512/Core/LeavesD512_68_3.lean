import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base68_48 : Nat := baseWord 68 48
theorem init68_48 : initialOK (boxAt 68 48) (cachedGrid 68 48) base68_48 = true ∧
    basicTree 68 48 base68_48 = true := by
  have h : (initialOK (boxAt 68 48) (cachedGrid 68 48) base68_48 &&
      basicTree 68 48 base68_48) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_48 : Prepared 68 48 := Or.inr ⟨base68_48,init68_48⟩
def base68_49 : Nat := baseWord 68 49
theorem init68_49 : initialOK (boxAt 68 49) (cachedGrid 68 49) base68_49 = true ∧
    basicTree 68 49 base68_49 = true := by
  have h : (initialOK (boxAt 68 49) (cachedGrid 68 49) base68_49 &&
      basicTree 68 49 base68_49) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_49 : Prepared 68 49 := Or.inr ⟨base68_49,init68_49⟩
def base68_50 : Nat := baseWord 68 50
theorem init68_50 : initialOK (boxAt 68 50) (cachedGrid 68 50) base68_50 = true ∧
    basicTree 68 50 base68_50 = true := by
  have h : (initialOK (boxAt 68 50) (cachedGrid 68 50) base68_50 &&
      basicTree 68 50 base68_50) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_50 : Prepared 68 50 := Or.inr ⟨base68_50,init68_50⟩
def base68_51 : Nat := baseWord 68 51
theorem init68_51 : initialOK (boxAt 68 51) (cachedGrid 68 51) base68_51 = true ∧
    basicTree 68 51 base68_51 = true := by
  have h : (initialOK (boxAt 68 51) (cachedGrid 68 51) base68_51 &&
      basicTree 68 51 base68_51) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_51 : Prepared 68 51 := Or.inr ⟨base68_51,init68_51⟩
def base68_52 : Nat := baseWord 68 52
theorem init68_52 : initialOK (boxAt 68 52) (cachedGrid 68 52) base68_52 = true ∧
    basicTree 68 52 base68_52 = true := by
  have h : (initialOK (boxAt 68 52) (cachedGrid 68 52) base68_52 &&
      basicTree 68 52 base68_52) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_52 : Prepared 68 52 := Or.inr ⟨base68_52,init68_52⟩
def base68_53 : Nat := baseWord 68 53
theorem init68_53 : initialOK (boxAt 68 53) (cachedGrid 68 53) base68_53 = true ∧
    basicTree 68 53 base68_53 = true := by
  have h : (initialOK (boxAt 68 53) (cachedGrid 68 53) base68_53 &&
      basicTree 68 53 base68_53) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_53 : Prepared 68 53 := Or.inr ⟨base68_53,init68_53⟩
theorem prep68_54 : Prepared 68 54 := Or.inl (by decide +kernel)
theorem prep68_55 : Prepared 68 55 := Or.inl (by decide +kernel)
theorem prep68_56 : Prepared 68 56 := Or.inl (by decide +kernel)
theorem prep68_57 : Prepared 68 57 := Or.inl (by decide +kernel)
theorem prep68_58 : Prepared 68 58 := Or.inl (by decide +kernel)
theorem prep68_59 : Prepared 68 59 := Or.inl (by decide +kernel)
theorem prep68_60 : Prepared 68 60 := Or.inl (by decide +kernel)
theorem prep68_61 : Prepared 68 61 := Or.inl (by decide +kernel)
theorem prep68_62 : Prepared 68 62 := Or.inl (by decide +kernel)
theorem prep68_63 : Prepared 68 63 := Or.inl (by decide +kernel)

end Stage8Universal.D512
