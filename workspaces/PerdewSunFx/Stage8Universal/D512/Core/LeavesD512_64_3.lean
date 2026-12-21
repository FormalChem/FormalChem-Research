import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base64_48 : Nat := baseWord 64 48
theorem init64_48 : initialOK (boxAt 64 48) (cachedGrid 64 48) base64_48 = true ∧
    basicTree 64 48 base64_48 = true := by
  have h : (initialOK (boxAt 64 48) (cachedGrid 64 48) base64_48 &&
      basicTree 64 48 base64_48) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_48 : Prepared 64 48 := Or.inr ⟨base64_48,init64_48⟩
def base64_49 : Nat := baseWord 64 49
theorem init64_49 : initialOK (boxAt 64 49) (cachedGrid 64 49) base64_49 = true ∧
    basicTree 64 49 base64_49 = true := by
  have h : (initialOK (boxAt 64 49) (cachedGrid 64 49) base64_49 &&
      basicTree 64 49 base64_49) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_49 : Prepared 64 49 := Or.inr ⟨base64_49,init64_49⟩
def base64_50 : Nat := baseWord 64 50
theorem init64_50 : initialOK (boxAt 64 50) (cachedGrid 64 50) base64_50 = true ∧
    basicTree 64 50 base64_50 = true := by
  have h : (initialOK (boxAt 64 50) (cachedGrid 64 50) base64_50 &&
      basicTree 64 50 base64_50) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_50 : Prepared 64 50 := Or.inr ⟨base64_50,init64_50⟩
def base64_51 : Nat := baseWord 64 51
theorem init64_51 : initialOK (boxAt 64 51) (cachedGrid 64 51) base64_51 = true ∧
    basicTree 64 51 base64_51 = true := by
  have h : (initialOK (boxAt 64 51) (cachedGrid 64 51) base64_51 &&
      basicTree 64 51 base64_51) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_51 : Prepared 64 51 := Or.inr ⟨base64_51,init64_51⟩
def base64_52 : Nat := baseWord 64 52
theorem init64_52 : initialOK (boxAt 64 52) (cachedGrid 64 52) base64_52 = true ∧
    basicTree 64 52 base64_52 = true := by
  have h : (initialOK (boxAt 64 52) (cachedGrid 64 52) base64_52 &&
      basicTree 64 52 base64_52) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_52 : Prepared 64 52 := Or.inr ⟨base64_52,init64_52⟩
def base64_53 : Nat := baseWord 64 53
theorem init64_53 : initialOK (boxAt 64 53) (cachedGrid 64 53) base64_53 = true ∧
    basicTree 64 53 base64_53 = true := by
  have h : (initialOK (boxAt 64 53) (cachedGrid 64 53) base64_53 &&
      basicTree 64 53 base64_53) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_53 : Prepared 64 53 := Or.inr ⟨base64_53,init64_53⟩
def base64_54 : Nat := baseWord 64 54
theorem init64_54 : initialOK (boxAt 64 54) (cachedGrid 64 54) base64_54 = true ∧
    basicTree 64 54 base64_54 = true := by
  have h : (initialOK (boxAt 64 54) (cachedGrid 64 54) base64_54 &&
      basicTree 64 54 base64_54) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_54 : Prepared 64 54 := Or.inr ⟨base64_54,init64_54⟩
def base64_55 : Nat := baseWord 64 55
theorem init64_55 : initialOK (boxAt 64 55) (cachedGrid 64 55) base64_55 = true ∧
    basicTree 64 55 base64_55 = true := by
  have h : (initialOK (boxAt 64 55) (cachedGrid 64 55) base64_55 &&
      basicTree 64 55 base64_55) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_55 : Prepared 64 55 := Or.inr ⟨base64_55,init64_55⟩
def base64_56 : Nat := baseWord 64 56
theorem init64_56 : initialOK (boxAt 64 56) (cachedGrid 64 56) base64_56 = true ∧
    basicTree 64 56 base64_56 = true := by
  have h : (initialOK (boxAt 64 56) (cachedGrid 64 56) base64_56 &&
      basicTree 64 56 base64_56) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_56 : Prepared 64 56 := Or.inr ⟨base64_56,init64_56⟩
def base64_57 : Nat := baseWord 64 57
theorem init64_57 : initialOK (boxAt 64 57) (cachedGrid 64 57) base64_57 = true ∧
    basicTree 64 57 base64_57 = true := by
  have h : (initialOK (boxAt 64 57) (cachedGrid 64 57) base64_57 &&
      basicTree 64 57 base64_57) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_57 : Prepared 64 57 := Or.inr ⟨base64_57,init64_57⟩
def base64_58 : Nat := baseWord 64 58
theorem init64_58 : initialOK (boxAt 64 58) (cachedGrid 64 58) base64_58 = true ∧
    basicTree 64 58 base64_58 = true := by
  have h : (initialOK (boxAt 64 58) (cachedGrid 64 58) base64_58 &&
      basicTree 64 58 base64_58) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_58 : Prepared 64 58 := Or.inr ⟨base64_58,init64_58⟩
def base64_59 : Nat := baseWord 64 59
theorem init64_59 : initialOK (boxAt 64 59) (cachedGrid 64 59) base64_59 = true ∧
    basicTree 64 59 base64_59 = true := by
  have h : (initialOK (boxAt 64 59) (cachedGrid 64 59) base64_59 &&
      basicTree 64 59 base64_59) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_59 : Prepared 64 59 := Or.inr ⟨base64_59,init64_59⟩
def base64_60 : Nat := baseWord 64 60
theorem init64_60 : initialOK (boxAt 64 60) (cachedGrid 64 60) base64_60 = true ∧
    basicTree 64 60 base64_60 = true := by
  have h : (initialOK (boxAt 64 60) (cachedGrid 64 60) base64_60 &&
      basicTree 64 60 base64_60) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_60 : Prepared 64 60 := Or.inr ⟨base64_60,init64_60⟩
def base64_61 : Nat := baseWord 64 61
theorem init64_61 : initialOK (boxAt 64 61) (cachedGrid 64 61) base64_61 = true ∧
    basicTree 64 61 base64_61 = true := by
  have h : (initialOK (boxAt 64 61) (cachedGrid 64 61) base64_61 &&
      basicTree 64 61 base64_61) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_61 : Prepared 64 61 := Or.inr ⟨base64_61,init64_61⟩
def base64_62 : Nat := baseWord 64 62
theorem init64_62 : initialOK (boxAt 64 62) (cachedGrid 64 62) base64_62 = true ∧
    basicTree 64 62 base64_62 = true := by
  have h : (initialOK (boxAt 64 62) (cachedGrid 64 62) base64_62 &&
      basicTree 64 62 base64_62) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_62 : Prepared 64 62 := Or.inr ⟨base64_62,init64_62⟩
def base64_63 : Nat := baseWord 64 63
theorem init64_63 : initialOK (boxAt 64 63) (cachedGrid 64 63) base64_63 = true ∧
    basicTree 64 63 base64_63 = true := by
  have h : (initialOK (boxAt 64 63) (cachedGrid 64 63) base64_63 &&
      basicTree 64 63 base64_63) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_63 : Prepared 64 63 := Or.inr ⟨base64_63,init64_63⟩

end Stage8Universal.D512
