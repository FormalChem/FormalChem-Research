import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base61_64 : Nat := baseWord 61 64
theorem init61_64 : initialOK (boxAt 61 64) (cachedGrid 61 64) base61_64 = true ∧
    basicTree 61 64 base61_64 = true := by
  have h : (initialOK (boxAt 61 64) (cachedGrid 61 64) base61_64 &&
      basicTree 61 64 base61_64) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_64 : Prepared 61 64 := Or.inr ⟨base61_64,init61_64⟩
def base61_65 : Nat := baseWord 61 65
theorem init61_65 : initialOK (boxAt 61 65) (cachedGrid 61 65) base61_65 = true ∧
    basicTree 61 65 base61_65 = true := by
  have h : (initialOK (boxAt 61 65) (cachedGrid 61 65) base61_65 &&
      basicTree 61 65 base61_65) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_65 : Prepared 61 65 := Or.inr ⟨base61_65,init61_65⟩
def base61_66 : Nat := baseWord 61 66
theorem init61_66 : initialOK (boxAt 61 66) (cachedGrid 61 66) base61_66 = true ∧
    basicTree 61 66 base61_66 = true := by
  have h : (initialOK (boxAt 61 66) (cachedGrid 61 66) base61_66 &&
      basicTree 61 66 base61_66) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_66 : Prepared 61 66 := Or.inr ⟨base61_66,init61_66⟩
def base61_67 : Nat := baseWord 61 67
theorem init61_67 : initialOK (boxAt 61 67) (cachedGrid 61 67) base61_67 = true ∧
    basicTree 61 67 base61_67 = true := by
  have h : (initialOK (boxAt 61 67) (cachedGrid 61 67) base61_67 &&
      basicTree 61 67 base61_67) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_67 : Prepared 61 67 := Or.inr ⟨base61_67,init61_67⟩
def base61_68 : Nat := baseWord 61 68
theorem init61_68 : initialOK (boxAt 61 68) (cachedGrid 61 68) base61_68 = true ∧
    basicTree 61 68 base61_68 = true := by
  have h : (initialOK (boxAt 61 68) (cachedGrid 61 68) base61_68 &&
      basicTree 61 68 base61_68) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_68 : Prepared 61 68 := Or.inr ⟨base61_68,init61_68⟩
def base61_69 : Nat := baseWord 61 69
theorem init61_69 : initialOK (boxAt 61 69) (cachedGrid 61 69) base61_69 = true ∧
    basicTree 61 69 base61_69 = true := by
  have h : (initialOK (boxAt 61 69) (cachedGrid 61 69) base61_69 &&
      basicTree 61 69 base61_69) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_69 : Prepared 61 69 := Or.inr ⟨base61_69,init61_69⟩
def base61_70 : Nat := baseWord 61 70
theorem init61_70 : initialOK (boxAt 61 70) (cachedGrid 61 70) base61_70 = true ∧
    basicTree 61 70 base61_70 = true := by
  have h : (initialOK (boxAt 61 70) (cachedGrid 61 70) base61_70 &&
      basicTree 61 70 base61_70) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_70 : Prepared 61 70 := Or.inr ⟨base61_70,init61_70⟩
def base61_71 : Nat := baseWord 61 71
theorem init61_71 : initialOK (boxAt 61 71) (cachedGrid 61 71) base61_71 = true ∧
    basicTree 61 71 base61_71 = true := by
  have h : (initialOK (boxAt 61 71) (cachedGrid 61 71) base61_71 &&
      basicTree 61 71 base61_71) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_71 : Prepared 61 71 := Or.inr ⟨base61_71,init61_71⟩
def base61_72 : Nat := baseWord 61 72
theorem init61_72 : initialOK (boxAt 61 72) (cachedGrid 61 72) base61_72 = true ∧
    basicTree 61 72 base61_72 = true := by
  have h : (initialOK (boxAt 61 72) (cachedGrid 61 72) base61_72 &&
      basicTree 61 72 base61_72) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_72 : Prepared 61 72 := Or.inr ⟨base61_72,init61_72⟩
theorem prep61_73 : Prepared 61 73 := Or.inl (by decide +kernel)
theorem prep61_74 : Prepared 61 74 := Or.inl (by decide +kernel)
theorem prep61_75 : Prepared 61 75 := Or.inl (by decide +kernel)
theorem prep61_76 : Prepared 61 76 := Or.inl (by decide +kernel)
theorem prep61_77 : Prepared 61 77 := Or.inl (by decide +kernel)
theorem prep61_78 : Prepared 61 78 := Or.inl (by decide +kernel)
theorem prep61_79 : Prepared 61 79 := Or.inl (by decide +kernel)

end Stage8Universal.D512
