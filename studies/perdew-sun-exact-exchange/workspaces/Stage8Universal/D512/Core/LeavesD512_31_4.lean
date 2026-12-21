import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base31_64 : Nat := baseWord 31 64
theorem init31_64 : initialOK (boxAt 31 64) (cachedGrid 31 64) base31_64 = true ∧
    basicTree 31 64 base31_64 = true := by
  have h : (initialOK (boxAt 31 64) (cachedGrid 31 64) base31_64 &&
      basicTree 31 64 base31_64) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_64 : Prepared 31 64 := Or.inr ⟨base31_64,init31_64⟩
def base31_65 : Nat := baseWord 31 65
theorem init31_65 : initialOK (boxAt 31 65) (cachedGrid 31 65) base31_65 = true ∧
    basicTree 31 65 base31_65 = true := by
  have h : (initialOK (boxAt 31 65) (cachedGrid 31 65) base31_65 &&
      basicTree 31 65 base31_65) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_65 : Prepared 31 65 := Or.inr ⟨base31_65,init31_65⟩
def base31_66 : Nat := baseWord 31 66
theorem init31_66 : initialOK (boxAt 31 66) (cachedGrid 31 66) base31_66 = true ∧
    basicTree 31 66 base31_66 = true := by
  have h : (initialOK (boxAt 31 66) (cachedGrid 31 66) base31_66 &&
      basicTree 31 66 base31_66) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_66 : Prepared 31 66 := Or.inr ⟨base31_66,init31_66⟩
def base31_67 : Nat := baseWord 31 67
theorem init31_67 : initialOK (boxAt 31 67) (cachedGrid 31 67) base31_67 = true ∧
    basicTree 31 67 base31_67 = true := by
  have h : (initialOK (boxAt 31 67) (cachedGrid 31 67) base31_67 &&
      basicTree 31 67 base31_67) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_67 : Prepared 31 67 := Or.inr ⟨base31_67,init31_67⟩
def base31_68 : Nat := baseWord 31 68
theorem init31_68 : initialOK (boxAt 31 68) (cachedGrid 31 68) base31_68 = true ∧
    basicTree 31 68 base31_68 = true := by
  have h : (initialOK (boxAt 31 68) (cachedGrid 31 68) base31_68 &&
      basicTree 31 68 base31_68) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_68 : Prepared 31 68 := Or.inr ⟨base31_68,init31_68⟩
def base31_69 : Nat := baseWord 31 69
theorem init31_69 : initialOK (boxAt 31 69) (cachedGrid 31 69) base31_69 = true ∧
    basicTree 31 69 base31_69 = true := by
  have h : (initialOK (boxAt 31 69) (cachedGrid 31 69) base31_69 &&
      basicTree 31 69 base31_69) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_69 : Prepared 31 69 := Or.inr ⟨base31_69,init31_69⟩
def base31_70 : Nat := baseWord 31 70
theorem init31_70 : initialOK (boxAt 31 70) (cachedGrid 31 70) base31_70 = true ∧
    basicTree 31 70 base31_70 = true := by
  have h : (initialOK (boxAt 31 70) (cachedGrid 31 70) base31_70 &&
      basicTree 31 70 base31_70) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_70 : Prepared 31 70 := Or.inr ⟨base31_70,init31_70⟩
def base31_71 : Nat := baseWord 31 71
theorem init31_71 : initialOK (boxAt 31 71) (cachedGrid 31 71) base31_71 = true ∧
    basicTree 31 71 base31_71 = true := by
  have h : (initialOK (boxAt 31 71) (cachedGrid 31 71) base31_71 &&
      basicTree 31 71 base31_71) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_71 : Prepared 31 71 := Or.inr ⟨base31_71,init31_71⟩
def base31_72 : Nat := baseWord 31 72
theorem init31_72 : initialOK (boxAt 31 72) (cachedGrid 31 72) base31_72 = true ∧
    basicTree 31 72 base31_72 = true := by
  have h : (initialOK (boxAt 31 72) (cachedGrid 31 72) base31_72 &&
      basicTree 31 72 base31_72) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_72 : Prepared 31 72 := Or.inr ⟨base31_72,init31_72⟩
def base31_73 : Nat := baseWord 31 73
theorem init31_73 : initialOK (boxAt 31 73) (cachedGrid 31 73) base31_73 = true ∧
    basicTree 31 73 base31_73 = true := by
  have h : (initialOK (boxAt 31 73) (cachedGrid 31 73) base31_73 &&
      basicTree 31 73 base31_73) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_73 : Prepared 31 73 := Or.inr ⟨base31_73,init31_73⟩
def base31_74 : Nat := baseWord 31 74
theorem init31_74 : initialOK (boxAt 31 74) (cachedGrid 31 74) base31_74 = true ∧
    basicTree 31 74 base31_74 = true := by
  have h : (initialOK (boxAt 31 74) (cachedGrid 31 74) base31_74 &&
      basicTree 31 74 base31_74) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_74 : Prepared 31 74 := Or.inr ⟨base31_74,init31_74⟩
def base31_75 : Nat := baseWord 31 75
theorem init31_75 : initialOK (boxAt 31 75) (cachedGrid 31 75) base31_75 = true ∧
    basicTree 31 75 base31_75 = true := by
  have h : (initialOK (boxAt 31 75) (cachedGrid 31 75) base31_75 &&
      basicTree 31 75 base31_75) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_75 : Prepared 31 75 := Or.inr ⟨base31_75,init31_75⟩
def base31_76 : Nat := baseWord 31 76
theorem init31_76 : initialOK (boxAt 31 76) (cachedGrid 31 76) base31_76 = true ∧
    basicTree 31 76 base31_76 = true := by
  have h : (initialOK (boxAt 31 76) (cachedGrid 31 76) base31_76 &&
      basicTree 31 76 base31_76) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_76 : Prepared 31 76 := Or.inr ⟨base31_76,init31_76⟩
def base31_77 : Nat := baseWord 31 77
theorem init31_77 : initialOK (boxAt 31 77) (cachedGrid 31 77) base31_77 = true ∧
    basicTree 31 77 base31_77 = true := by
  have h : (initialOK (boxAt 31 77) (cachedGrid 31 77) base31_77 &&
      basicTree 31 77 base31_77) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_77 : Prepared 31 77 := Or.inr ⟨base31_77,init31_77⟩
def base31_78 : Nat := baseWord 31 78
theorem init31_78 : initialOK (boxAt 31 78) (cachedGrid 31 78) base31_78 = true ∧
    basicTree 31 78 base31_78 = true := by
  have h : (initialOK (boxAt 31 78) (cachedGrid 31 78) base31_78 &&
      basicTree 31 78 base31_78) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_78 : Prepared 31 78 := Or.inr ⟨base31_78,init31_78⟩
def base31_79 : Nat := baseWord 31 79
theorem init31_79 : initialOK (boxAt 31 79) (cachedGrid 31 79) base31_79 = true ∧
    basicTree 31 79 base31_79 = true := by
  have h : (initialOK (boxAt 31 79) (cachedGrid 31 79) base31_79 &&
      basicTree 31 79 base31_79) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_79 : Prepared 31 79 := Or.inr ⟨base31_79,init31_79⟩

end Stage8Universal.D512
