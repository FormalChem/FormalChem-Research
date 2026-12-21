import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base36_64 : Nat := baseWord 36 64
theorem init36_64 : initialOK (boxAt 36 64) (cachedGrid 36 64) base36_64 = true ∧
    basicTree 36 64 base36_64 = true := by
  have h : (initialOK (boxAt 36 64) (cachedGrid 36 64) base36_64 &&
      basicTree 36 64 base36_64) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_64 : Prepared 36 64 := Or.inr ⟨base36_64,init36_64⟩
def base36_65 : Nat := baseWord 36 65
theorem init36_65 : initialOK (boxAt 36 65) (cachedGrid 36 65) base36_65 = true ∧
    basicTree 36 65 base36_65 = true := by
  have h : (initialOK (boxAt 36 65) (cachedGrid 36 65) base36_65 &&
      basicTree 36 65 base36_65) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_65 : Prepared 36 65 := Or.inr ⟨base36_65,init36_65⟩
def base36_66 : Nat := baseWord 36 66
theorem init36_66 : initialOK (boxAt 36 66) (cachedGrid 36 66) base36_66 = true ∧
    basicTree 36 66 base36_66 = true := by
  have h : (initialOK (boxAt 36 66) (cachedGrid 36 66) base36_66 &&
      basicTree 36 66 base36_66) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_66 : Prepared 36 66 := Or.inr ⟨base36_66,init36_66⟩
def base36_67 : Nat := baseWord 36 67
theorem init36_67 : initialOK (boxAt 36 67) (cachedGrid 36 67) base36_67 = true ∧
    basicTree 36 67 base36_67 = true := by
  have h : (initialOK (boxAt 36 67) (cachedGrid 36 67) base36_67 &&
      basicTree 36 67 base36_67) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_67 : Prepared 36 67 := Or.inr ⟨base36_67,init36_67⟩
def base36_68 : Nat := baseWord 36 68
theorem init36_68 : initialOK (boxAt 36 68) (cachedGrid 36 68) base36_68 = true ∧
    basicTree 36 68 base36_68 = true := by
  have h : (initialOK (boxAt 36 68) (cachedGrid 36 68) base36_68 &&
      basicTree 36 68 base36_68) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_68 : Prepared 36 68 := Or.inr ⟨base36_68,init36_68⟩
def base36_69 : Nat := baseWord 36 69
theorem init36_69 : initialOK (boxAt 36 69) (cachedGrid 36 69) base36_69 = true ∧
    basicTree 36 69 base36_69 = true := by
  have h : (initialOK (boxAt 36 69) (cachedGrid 36 69) base36_69 &&
      basicTree 36 69 base36_69) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_69 : Prepared 36 69 := Or.inr ⟨base36_69,init36_69⟩
def base36_70 : Nat := baseWord 36 70
theorem init36_70 : initialOK (boxAt 36 70) (cachedGrid 36 70) base36_70 = true ∧
    basicTree 36 70 base36_70 = true := by
  have h : (initialOK (boxAt 36 70) (cachedGrid 36 70) base36_70 &&
      basicTree 36 70 base36_70) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_70 : Prepared 36 70 := Or.inr ⟨base36_70,init36_70⟩
def base36_71 : Nat := baseWord 36 71
theorem init36_71 : initialOK (boxAt 36 71) (cachedGrid 36 71) base36_71 = true ∧
    basicTree 36 71 base36_71 = true := by
  have h : (initialOK (boxAt 36 71) (cachedGrid 36 71) base36_71 &&
      basicTree 36 71 base36_71) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_71 : Prepared 36 71 := Or.inr ⟨base36_71,init36_71⟩
def base36_72 : Nat := baseWord 36 72
theorem init36_72 : initialOK (boxAt 36 72) (cachedGrid 36 72) base36_72 = true ∧
    basicTree 36 72 base36_72 = true := by
  have h : (initialOK (boxAt 36 72) (cachedGrid 36 72) base36_72 &&
      basicTree 36 72 base36_72) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_72 : Prepared 36 72 := Or.inr ⟨base36_72,init36_72⟩
def base36_73 : Nat := baseWord 36 73
theorem init36_73 : initialOK (boxAt 36 73) (cachedGrid 36 73) base36_73 = true ∧
    basicTree 36 73 base36_73 = true := by
  have h : (initialOK (boxAt 36 73) (cachedGrid 36 73) base36_73 &&
      basicTree 36 73 base36_73) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_73 : Prepared 36 73 := Or.inr ⟨base36_73,init36_73⟩
def base36_74 : Nat := baseWord 36 74
theorem init36_74 : initialOK (boxAt 36 74) (cachedGrid 36 74) base36_74 = true ∧
    basicTree 36 74 base36_74 = true := by
  have h : (initialOK (boxAt 36 74) (cachedGrid 36 74) base36_74 &&
      basicTree 36 74 base36_74) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_74 : Prepared 36 74 := Or.inr ⟨base36_74,init36_74⟩
def base36_75 : Nat := baseWord 36 75
theorem init36_75 : initialOK (boxAt 36 75) (cachedGrid 36 75) base36_75 = true ∧
    basicTree 36 75 base36_75 = true := by
  have h : (initialOK (boxAt 36 75) (cachedGrid 36 75) base36_75 &&
      basicTree 36 75 base36_75) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_75 : Prepared 36 75 := Or.inr ⟨base36_75,init36_75⟩
def base36_76 : Nat := baseWord 36 76
theorem init36_76 : initialOK (boxAt 36 76) (cachedGrid 36 76) base36_76 = true ∧
    basicTree 36 76 base36_76 = true := by
  have h : (initialOK (boxAt 36 76) (cachedGrid 36 76) base36_76 &&
      basicTree 36 76 base36_76) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_76 : Prepared 36 76 := Or.inr ⟨base36_76,init36_76⟩
def base36_77 : Nat := baseWord 36 77
theorem init36_77 : initialOK (boxAt 36 77) (cachedGrid 36 77) base36_77 = true ∧
    basicTree 36 77 base36_77 = true := by
  have h : (initialOK (boxAt 36 77) (cachedGrid 36 77) base36_77 &&
      basicTree 36 77 base36_77) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_77 : Prepared 36 77 := Or.inr ⟨base36_77,init36_77⟩
def base36_78 : Nat := baseWord 36 78
theorem init36_78 : initialOK (boxAt 36 78) (cachedGrid 36 78) base36_78 = true ∧
    basicTree 36 78 base36_78 = true := by
  have h : (initialOK (boxAt 36 78) (cachedGrid 36 78) base36_78 &&
      basicTree 36 78 base36_78) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_78 : Prepared 36 78 := Or.inr ⟨base36_78,init36_78⟩
def base36_79 : Nat := baseWord 36 79
theorem init36_79 : initialOK (boxAt 36 79) (cachedGrid 36 79) base36_79 = true ∧
    basicTree 36 79 base36_79 = true := by
  have h : (initialOK (boxAt 36 79) (cachedGrid 36 79) base36_79 &&
      basicTree 36 79 base36_79) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_79 : Prepared 36 79 := Or.inr ⟨base36_79,init36_79⟩

end Stage8Universal.D512
