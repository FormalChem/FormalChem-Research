import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base34_64 : Nat := baseWord 34 64
theorem init34_64 : initialOK (boxAt 34 64) (cachedGrid 34 64) base34_64 = true ∧
    basicTree 34 64 base34_64 = true := by
  have h : (initialOK (boxAt 34 64) (cachedGrid 34 64) base34_64 &&
      basicTree 34 64 base34_64) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_64 : Prepared 34 64 := Or.inr ⟨base34_64,init34_64⟩
def base34_65 : Nat := baseWord 34 65
theorem init34_65 : initialOK (boxAt 34 65) (cachedGrid 34 65) base34_65 = true ∧
    basicTree 34 65 base34_65 = true := by
  have h : (initialOK (boxAt 34 65) (cachedGrid 34 65) base34_65 &&
      basicTree 34 65 base34_65) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_65 : Prepared 34 65 := Or.inr ⟨base34_65,init34_65⟩
def base34_66 : Nat := baseWord 34 66
theorem init34_66 : initialOK (boxAt 34 66) (cachedGrid 34 66) base34_66 = true ∧
    basicTree 34 66 base34_66 = true := by
  have h : (initialOK (boxAt 34 66) (cachedGrid 34 66) base34_66 &&
      basicTree 34 66 base34_66) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_66 : Prepared 34 66 := Or.inr ⟨base34_66,init34_66⟩
def base34_67 : Nat := baseWord 34 67
theorem init34_67 : initialOK (boxAt 34 67) (cachedGrid 34 67) base34_67 = true ∧
    basicTree 34 67 base34_67 = true := by
  have h : (initialOK (boxAt 34 67) (cachedGrid 34 67) base34_67 &&
      basicTree 34 67 base34_67) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_67 : Prepared 34 67 := Or.inr ⟨base34_67,init34_67⟩
def base34_68 : Nat := baseWord 34 68
theorem init34_68 : initialOK (boxAt 34 68) (cachedGrid 34 68) base34_68 = true ∧
    basicTree 34 68 base34_68 = true := by
  have h : (initialOK (boxAt 34 68) (cachedGrid 34 68) base34_68 &&
      basicTree 34 68 base34_68) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_68 : Prepared 34 68 := Or.inr ⟨base34_68,init34_68⟩
def base34_69 : Nat := baseWord 34 69
theorem init34_69 : initialOK (boxAt 34 69) (cachedGrid 34 69) base34_69 = true ∧
    basicTree 34 69 base34_69 = true := by
  have h : (initialOK (boxAt 34 69) (cachedGrid 34 69) base34_69 &&
      basicTree 34 69 base34_69) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_69 : Prepared 34 69 := Or.inr ⟨base34_69,init34_69⟩
def base34_70 : Nat := baseWord 34 70
theorem init34_70 : initialOK (boxAt 34 70) (cachedGrid 34 70) base34_70 = true ∧
    basicTree 34 70 base34_70 = true := by
  have h : (initialOK (boxAt 34 70) (cachedGrid 34 70) base34_70 &&
      basicTree 34 70 base34_70) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_70 : Prepared 34 70 := Or.inr ⟨base34_70,init34_70⟩
def base34_71 : Nat := baseWord 34 71
theorem init34_71 : initialOK (boxAt 34 71) (cachedGrid 34 71) base34_71 = true ∧
    basicTree 34 71 base34_71 = true := by
  have h : (initialOK (boxAt 34 71) (cachedGrid 34 71) base34_71 &&
      basicTree 34 71 base34_71) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_71 : Prepared 34 71 := Or.inr ⟨base34_71,init34_71⟩
def base34_72 : Nat := baseWord 34 72
theorem init34_72 : initialOK (boxAt 34 72) (cachedGrid 34 72) base34_72 = true ∧
    basicTree 34 72 base34_72 = true := by
  have h : (initialOK (boxAt 34 72) (cachedGrid 34 72) base34_72 &&
      basicTree 34 72 base34_72) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_72 : Prepared 34 72 := Or.inr ⟨base34_72,init34_72⟩
def base34_73 : Nat := baseWord 34 73
theorem init34_73 : initialOK (boxAt 34 73) (cachedGrid 34 73) base34_73 = true ∧
    basicTree 34 73 base34_73 = true := by
  have h : (initialOK (boxAt 34 73) (cachedGrid 34 73) base34_73 &&
      basicTree 34 73 base34_73) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_73 : Prepared 34 73 := Or.inr ⟨base34_73,init34_73⟩
def base34_74 : Nat := baseWord 34 74
theorem init34_74 : initialOK (boxAt 34 74) (cachedGrid 34 74) base34_74 = true ∧
    basicTree 34 74 base34_74 = true := by
  have h : (initialOK (boxAt 34 74) (cachedGrid 34 74) base34_74 &&
      basicTree 34 74 base34_74) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_74 : Prepared 34 74 := Or.inr ⟨base34_74,init34_74⟩
def base34_75 : Nat := baseWord 34 75
theorem init34_75 : initialOK (boxAt 34 75) (cachedGrid 34 75) base34_75 = true ∧
    basicTree 34 75 base34_75 = true := by
  have h : (initialOK (boxAt 34 75) (cachedGrid 34 75) base34_75 &&
      basicTree 34 75 base34_75) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_75 : Prepared 34 75 := Or.inr ⟨base34_75,init34_75⟩
def base34_76 : Nat := baseWord 34 76
theorem init34_76 : initialOK (boxAt 34 76) (cachedGrid 34 76) base34_76 = true ∧
    basicTree 34 76 base34_76 = true := by
  have h : (initialOK (boxAt 34 76) (cachedGrid 34 76) base34_76 &&
      basicTree 34 76 base34_76) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_76 : Prepared 34 76 := Or.inr ⟨base34_76,init34_76⟩
def base34_77 : Nat := baseWord 34 77
theorem init34_77 : initialOK (boxAt 34 77) (cachedGrid 34 77) base34_77 = true ∧
    basicTree 34 77 base34_77 = true := by
  have h : (initialOK (boxAt 34 77) (cachedGrid 34 77) base34_77 &&
      basicTree 34 77 base34_77) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_77 : Prepared 34 77 := Or.inr ⟨base34_77,init34_77⟩
def base34_78 : Nat := baseWord 34 78
theorem init34_78 : initialOK (boxAt 34 78) (cachedGrid 34 78) base34_78 = true ∧
    basicTree 34 78 base34_78 = true := by
  have h : (initialOK (boxAt 34 78) (cachedGrid 34 78) base34_78 &&
      basicTree 34 78 base34_78) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_78 : Prepared 34 78 := Or.inr ⟨base34_78,init34_78⟩
def base34_79 : Nat := baseWord 34 79
theorem init34_79 : initialOK (boxAt 34 79) (cachedGrid 34 79) base34_79 = true ∧
    basicTree 34 79 base34_79 = true := by
  have h : (initialOK (boxAt 34 79) (cachedGrid 34 79) base34_79 &&
      basicTree 34 79 base34_79) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_79 : Prepared 34 79 := Or.inr ⟨base34_79,init34_79⟩

end Stage8Universal.D512
