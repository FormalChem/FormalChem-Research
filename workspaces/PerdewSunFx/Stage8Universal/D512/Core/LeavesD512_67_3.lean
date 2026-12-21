import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base67_48 : Nat := baseWord 67 48
theorem init67_48 : initialOK (boxAt 67 48) (cachedGrid 67 48) base67_48 = true ∧
    basicTree 67 48 base67_48 = true := by
  have h : (initialOK (boxAt 67 48) (cachedGrid 67 48) base67_48 &&
      basicTree 67 48 base67_48) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_48 : Prepared 67 48 := Or.inr ⟨base67_48,init67_48⟩
def base67_49 : Nat := baseWord 67 49
theorem init67_49 : initialOK (boxAt 67 49) (cachedGrid 67 49) base67_49 = true ∧
    basicTree 67 49 base67_49 = true := by
  have h : (initialOK (boxAt 67 49) (cachedGrid 67 49) base67_49 &&
      basicTree 67 49 base67_49) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_49 : Prepared 67 49 := Or.inr ⟨base67_49,init67_49⟩
def base67_50 : Nat := baseWord 67 50
theorem init67_50 : initialOK (boxAt 67 50) (cachedGrid 67 50) base67_50 = true ∧
    basicTree 67 50 base67_50 = true := by
  have h : (initialOK (boxAt 67 50) (cachedGrid 67 50) base67_50 &&
      basicTree 67 50 base67_50) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_50 : Prepared 67 50 := Or.inr ⟨base67_50,init67_50⟩
def base67_51 : Nat := baseWord 67 51
theorem init67_51 : initialOK (boxAt 67 51) (cachedGrid 67 51) base67_51 = true ∧
    basicTree 67 51 base67_51 = true := by
  have h : (initialOK (boxAt 67 51) (cachedGrid 67 51) base67_51 &&
      basicTree 67 51 base67_51) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_51 : Prepared 67 51 := Or.inr ⟨base67_51,init67_51⟩
def base67_52 : Nat := baseWord 67 52
theorem init67_52 : initialOK (boxAt 67 52) (cachedGrid 67 52) base67_52 = true ∧
    basicTree 67 52 base67_52 = true := by
  have h : (initialOK (boxAt 67 52) (cachedGrid 67 52) base67_52 &&
      basicTree 67 52 base67_52) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_52 : Prepared 67 52 := Or.inr ⟨base67_52,init67_52⟩
def base67_53 : Nat := baseWord 67 53
theorem init67_53 : initialOK (boxAt 67 53) (cachedGrid 67 53) base67_53 = true ∧
    basicTree 67 53 base67_53 = true := by
  have h : (initialOK (boxAt 67 53) (cachedGrid 67 53) base67_53 &&
      basicTree 67 53 base67_53) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_53 : Prepared 67 53 := Or.inr ⟨base67_53,init67_53⟩
def base67_54 : Nat := baseWord 67 54
theorem init67_54 : initialOK (boxAt 67 54) (cachedGrid 67 54) base67_54 = true ∧
    basicTree 67 54 base67_54 = true := by
  have h : (initialOK (boxAt 67 54) (cachedGrid 67 54) base67_54 &&
      basicTree 67 54 base67_54) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_54 : Prepared 67 54 := Or.inr ⟨base67_54,init67_54⟩
def base67_55 : Nat := baseWord 67 55
theorem init67_55 : initialOK (boxAt 67 55) (cachedGrid 67 55) base67_55 = true ∧
    basicTree 67 55 base67_55 = true := by
  have h : (initialOK (boxAt 67 55) (cachedGrid 67 55) base67_55 &&
      basicTree 67 55 base67_55) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_55 : Prepared 67 55 := Or.inr ⟨base67_55,init67_55⟩
def base67_56 : Nat := baseWord 67 56
theorem init67_56 : initialOK (boxAt 67 56) (cachedGrid 67 56) base67_56 = true ∧
    basicTree 67 56 base67_56 = true := by
  have h : (initialOK (boxAt 67 56) (cachedGrid 67 56) base67_56 &&
      basicTree 67 56 base67_56) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_56 : Prepared 67 56 := Or.inr ⟨base67_56,init67_56⟩
theorem prep67_57 : Prepared 67 57 := Or.inl (by decide +kernel)
theorem prep67_58 : Prepared 67 58 := Or.inl (by decide +kernel)
theorem prep67_59 : Prepared 67 59 := Or.inl (by decide +kernel)
theorem prep67_60 : Prepared 67 60 := Or.inl (by decide +kernel)
theorem prep67_61 : Prepared 67 61 := Or.inl (by decide +kernel)
theorem prep67_62 : Prepared 67 62 := Or.inl (by decide +kernel)
theorem prep67_63 : Prepared 67 63 := Or.inl (by decide +kernel)

end Stage8Universal.D512
