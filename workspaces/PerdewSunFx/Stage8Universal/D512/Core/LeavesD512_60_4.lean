import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base60_64 : Nat := baseWord 60 64
theorem init60_64 : initialOK (boxAt 60 64) (cachedGrid 60 64) base60_64 = true ∧
    basicTree 60 64 base60_64 = true := by
  have h : (initialOK (boxAt 60 64) (cachedGrid 60 64) base60_64 &&
      basicTree 60 64 base60_64) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_64 : Prepared 60 64 := Or.inr ⟨base60_64,init60_64⟩
def base60_65 : Nat := baseWord 60 65
theorem init60_65 : initialOK (boxAt 60 65) (cachedGrid 60 65) base60_65 = true ∧
    basicTree 60 65 base60_65 = true := by
  have h : (initialOK (boxAt 60 65) (cachedGrid 60 65) base60_65 &&
      basicTree 60 65 base60_65) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_65 : Prepared 60 65 := Or.inr ⟨base60_65,init60_65⟩
def base60_66 : Nat := baseWord 60 66
theorem init60_66 : initialOK (boxAt 60 66) (cachedGrid 60 66) base60_66 = true ∧
    basicTree 60 66 base60_66 = true := by
  have h : (initialOK (boxAt 60 66) (cachedGrid 60 66) base60_66 &&
      basicTree 60 66 base60_66) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_66 : Prepared 60 66 := Or.inr ⟨base60_66,init60_66⟩
def base60_67 : Nat := baseWord 60 67
theorem init60_67 : initialOK (boxAt 60 67) (cachedGrid 60 67) base60_67 = true ∧
    basicTree 60 67 base60_67 = true := by
  have h : (initialOK (boxAt 60 67) (cachedGrid 60 67) base60_67 &&
      basicTree 60 67 base60_67) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_67 : Prepared 60 67 := Or.inr ⟨base60_67,init60_67⟩
def base60_68 : Nat := baseWord 60 68
theorem init60_68 : initialOK (boxAt 60 68) (cachedGrid 60 68) base60_68 = true ∧
    basicTree 60 68 base60_68 = true := by
  have h : (initialOK (boxAt 60 68) (cachedGrid 60 68) base60_68 &&
      basicTree 60 68 base60_68) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_68 : Prepared 60 68 := Or.inr ⟨base60_68,init60_68⟩
def base60_69 : Nat := baseWord 60 69
theorem init60_69 : initialOK (boxAt 60 69) (cachedGrid 60 69) base60_69 = true ∧
    basicTree 60 69 base60_69 = true := by
  have h : (initialOK (boxAt 60 69) (cachedGrid 60 69) base60_69 &&
      basicTree 60 69 base60_69) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_69 : Prepared 60 69 := Or.inr ⟨base60_69,init60_69⟩
def base60_70 : Nat := baseWord 60 70
theorem init60_70 : initialOK (boxAt 60 70) (cachedGrid 60 70) base60_70 = true ∧
    basicTree 60 70 base60_70 = true := by
  have h : (initialOK (boxAt 60 70) (cachedGrid 60 70) base60_70 &&
      basicTree 60 70 base60_70) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_70 : Prepared 60 70 := Or.inr ⟨base60_70,init60_70⟩
def base60_71 : Nat := baseWord 60 71
theorem init60_71 : initialOK (boxAt 60 71) (cachedGrid 60 71) base60_71 = true ∧
    basicTree 60 71 base60_71 = true := by
  have h : (initialOK (boxAt 60 71) (cachedGrid 60 71) base60_71 &&
      basicTree 60 71 base60_71) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_71 : Prepared 60 71 := Or.inr ⟨base60_71,init60_71⟩
def base60_72 : Nat := baseWord 60 72
theorem init60_72 : initialOK (boxAt 60 72) (cachedGrid 60 72) base60_72 = true ∧
    basicTree 60 72 base60_72 = true := by
  have h : (initialOK (boxAt 60 72) (cachedGrid 60 72) base60_72 &&
      basicTree 60 72 base60_72) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_72 : Prepared 60 72 := Or.inr ⟨base60_72,init60_72⟩
def base60_73 : Nat := baseWord 60 73
theorem init60_73 : initialOK (boxAt 60 73) (cachedGrid 60 73) base60_73 = true ∧
    basicTree 60 73 base60_73 = true := by
  have h : (initialOK (boxAt 60 73) (cachedGrid 60 73) base60_73 &&
      basicTree 60 73 base60_73) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_73 : Prepared 60 73 := Or.inr ⟨base60_73,init60_73⟩
def base60_74 : Nat := baseWord 60 74
theorem init60_74 : initialOK (boxAt 60 74) (cachedGrid 60 74) base60_74 = true ∧
    basicTree 60 74 base60_74 = true := by
  have h : (initialOK (boxAt 60 74) (cachedGrid 60 74) base60_74 &&
      basicTree 60 74 base60_74) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_74 : Prepared 60 74 := Or.inr ⟨base60_74,init60_74⟩
theorem prep60_75 : Prepared 60 75 := Or.inl (by decide +kernel)
theorem prep60_76 : Prepared 60 76 := Or.inl (by decide +kernel)
theorem prep60_77 : Prepared 60 77 := Or.inl (by decide +kernel)
theorem prep60_78 : Prepared 60 78 := Or.inl (by decide +kernel)
theorem prep60_79 : Prepared 60 79 := Or.inl (by decide +kernel)

end Stage8Universal.D512
