import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base29_64 : Nat := baseWord 29 64
theorem init29_64 : initialOK (boxAt 29 64) (cachedGrid 29 64) base29_64 = true ∧
    basicTree 29 64 base29_64 = true := by
  have h : (initialOK (boxAt 29 64) (cachedGrid 29 64) base29_64 &&
      basicTree 29 64 base29_64) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_64 : Prepared 29 64 := Or.inr ⟨base29_64,init29_64⟩
def base29_65 : Nat := baseWord 29 65
theorem init29_65 : initialOK (boxAt 29 65) (cachedGrid 29 65) base29_65 = true ∧
    basicTree 29 65 base29_65 = true := by
  have h : (initialOK (boxAt 29 65) (cachedGrid 29 65) base29_65 &&
      basicTree 29 65 base29_65) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_65 : Prepared 29 65 := Or.inr ⟨base29_65,init29_65⟩
def base29_66 : Nat := baseWord 29 66
theorem init29_66 : initialOK (boxAt 29 66) (cachedGrid 29 66) base29_66 = true ∧
    basicTree 29 66 base29_66 = true := by
  have h : (initialOK (boxAt 29 66) (cachedGrid 29 66) base29_66 &&
      basicTree 29 66 base29_66) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_66 : Prepared 29 66 := Or.inr ⟨base29_66,init29_66⟩
def base29_67 : Nat := baseWord 29 67
theorem init29_67 : initialOK (boxAt 29 67) (cachedGrid 29 67) base29_67 = true ∧
    basicTree 29 67 base29_67 = true := by
  have h : (initialOK (boxAt 29 67) (cachedGrid 29 67) base29_67 &&
      basicTree 29 67 base29_67) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_67 : Prepared 29 67 := Or.inr ⟨base29_67,init29_67⟩
def base29_68 : Nat := baseWord 29 68
theorem init29_68 : initialOK (boxAt 29 68) (cachedGrid 29 68) base29_68 = true ∧
    basicTree 29 68 base29_68 = true := by
  have h : (initialOK (boxAt 29 68) (cachedGrid 29 68) base29_68 &&
      basicTree 29 68 base29_68) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_68 : Prepared 29 68 := Or.inr ⟨base29_68,init29_68⟩
def base29_69 : Nat := baseWord 29 69
theorem init29_69 : initialOK (boxAt 29 69) (cachedGrid 29 69) base29_69 = true ∧
    basicTree 29 69 base29_69 = true := by
  have h : (initialOK (boxAt 29 69) (cachedGrid 29 69) base29_69 &&
      basicTree 29 69 base29_69) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_69 : Prepared 29 69 := Or.inr ⟨base29_69,init29_69⟩
def base29_70 : Nat := baseWord 29 70
theorem init29_70 : initialOK (boxAt 29 70) (cachedGrid 29 70) base29_70 = true ∧
    basicTree 29 70 base29_70 = true := by
  have h : (initialOK (boxAt 29 70) (cachedGrid 29 70) base29_70 &&
      basicTree 29 70 base29_70) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_70 : Prepared 29 70 := Or.inr ⟨base29_70,init29_70⟩
def base29_71 : Nat := baseWord 29 71
theorem init29_71 : initialOK (boxAt 29 71) (cachedGrid 29 71) base29_71 = true ∧
    basicTree 29 71 base29_71 = true := by
  have h : (initialOK (boxAt 29 71) (cachedGrid 29 71) base29_71 &&
      basicTree 29 71 base29_71) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_71 : Prepared 29 71 := Or.inr ⟨base29_71,init29_71⟩
def base29_72 : Nat := baseWord 29 72
theorem init29_72 : initialOK (boxAt 29 72) (cachedGrid 29 72) base29_72 = true ∧
    basicTree 29 72 base29_72 = true := by
  have h : (initialOK (boxAt 29 72) (cachedGrid 29 72) base29_72 &&
      basicTree 29 72 base29_72) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_72 : Prepared 29 72 := Or.inr ⟨base29_72,init29_72⟩
def base29_73 : Nat := baseWord 29 73
theorem init29_73 : initialOK (boxAt 29 73) (cachedGrid 29 73) base29_73 = true ∧
    basicTree 29 73 base29_73 = true := by
  have h : (initialOK (boxAt 29 73) (cachedGrid 29 73) base29_73 &&
      basicTree 29 73 base29_73) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_73 : Prepared 29 73 := Or.inr ⟨base29_73,init29_73⟩
def base29_74 : Nat := baseWord 29 74
theorem init29_74 : initialOK (boxAt 29 74) (cachedGrid 29 74) base29_74 = true ∧
    basicTree 29 74 base29_74 = true := by
  have h : (initialOK (boxAt 29 74) (cachedGrid 29 74) base29_74 &&
      basicTree 29 74 base29_74) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_74 : Prepared 29 74 := Or.inr ⟨base29_74,init29_74⟩
def base29_75 : Nat := baseWord 29 75
theorem init29_75 : initialOK (boxAt 29 75) (cachedGrid 29 75) base29_75 = true ∧
    basicTree 29 75 base29_75 = true := by
  have h : (initialOK (boxAt 29 75) (cachedGrid 29 75) base29_75 &&
      basicTree 29 75 base29_75) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_75 : Prepared 29 75 := Or.inr ⟨base29_75,init29_75⟩
def base29_76 : Nat := baseWord 29 76
theorem init29_76 : initialOK (boxAt 29 76) (cachedGrid 29 76) base29_76 = true ∧
    basicTree 29 76 base29_76 = true := by
  have h : (initialOK (boxAt 29 76) (cachedGrid 29 76) base29_76 &&
      basicTree 29 76 base29_76) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_76 : Prepared 29 76 := Or.inr ⟨base29_76,init29_76⟩
def base29_77 : Nat := baseWord 29 77
theorem init29_77 : initialOK (boxAt 29 77) (cachedGrid 29 77) base29_77 = true ∧
    basicTree 29 77 base29_77 = true := by
  have h : (initialOK (boxAt 29 77) (cachedGrid 29 77) base29_77 &&
      basicTree 29 77 base29_77) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_77 : Prepared 29 77 := Or.inr ⟨base29_77,init29_77⟩
def base29_78 : Nat := baseWord 29 78
theorem init29_78 : initialOK (boxAt 29 78) (cachedGrid 29 78) base29_78 = true ∧
    basicTree 29 78 base29_78 = true := by
  have h : (initialOK (boxAt 29 78) (cachedGrid 29 78) base29_78 &&
      basicTree 29 78 base29_78) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_78 : Prepared 29 78 := Or.inr ⟨base29_78,init29_78⟩
def base29_79 : Nat := baseWord 29 79
theorem init29_79 : initialOK (boxAt 29 79) (cachedGrid 29 79) base29_79 = true ∧
    basicTree 29 79 base29_79 = true := by
  have h : (initialOK (boxAt 29 79) (cachedGrid 29 79) base29_79 &&
      basicTree 29 79 base29_79) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_79 : Prepared 29 79 := Or.inr ⟨base29_79,init29_79⟩

end Stage8Universal.D512
