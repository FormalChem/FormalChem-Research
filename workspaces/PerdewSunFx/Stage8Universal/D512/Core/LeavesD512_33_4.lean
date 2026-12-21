import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base33_64 : Nat := baseWord 33 64
theorem init33_64 : initialOK (boxAt 33 64) (cachedGrid 33 64) base33_64 = true ∧
    basicTree 33 64 base33_64 = true := by
  have h : (initialOK (boxAt 33 64) (cachedGrid 33 64) base33_64 &&
      basicTree 33 64 base33_64) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_64 : Prepared 33 64 := Or.inr ⟨base33_64,init33_64⟩
def base33_65 : Nat := baseWord 33 65
theorem init33_65 : initialOK (boxAt 33 65) (cachedGrid 33 65) base33_65 = true ∧
    basicTree 33 65 base33_65 = true := by
  have h : (initialOK (boxAt 33 65) (cachedGrid 33 65) base33_65 &&
      basicTree 33 65 base33_65) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_65 : Prepared 33 65 := Or.inr ⟨base33_65,init33_65⟩
def base33_66 : Nat := baseWord 33 66
theorem init33_66 : initialOK (boxAt 33 66) (cachedGrid 33 66) base33_66 = true ∧
    basicTree 33 66 base33_66 = true := by
  have h : (initialOK (boxAt 33 66) (cachedGrid 33 66) base33_66 &&
      basicTree 33 66 base33_66) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_66 : Prepared 33 66 := Or.inr ⟨base33_66,init33_66⟩
def base33_67 : Nat := baseWord 33 67
theorem init33_67 : initialOK (boxAt 33 67) (cachedGrid 33 67) base33_67 = true ∧
    basicTree 33 67 base33_67 = true := by
  have h : (initialOK (boxAt 33 67) (cachedGrid 33 67) base33_67 &&
      basicTree 33 67 base33_67) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_67 : Prepared 33 67 := Or.inr ⟨base33_67,init33_67⟩
def base33_68 : Nat := baseWord 33 68
theorem init33_68 : initialOK (boxAt 33 68) (cachedGrid 33 68) base33_68 = true ∧
    basicTree 33 68 base33_68 = true := by
  have h : (initialOK (boxAt 33 68) (cachedGrid 33 68) base33_68 &&
      basicTree 33 68 base33_68) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_68 : Prepared 33 68 := Or.inr ⟨base33_68,init33_68⟩
def base33_69 : Nat := baseWord 33 69
theorem init33_69 : initialOK (boxAt 33 69) (cachedGrid 33 69) base33_69 = true ∧
    basicTree 33 69 base33_69 = true := by
  have h : (initialOK (boxAt 33 69) (cachedGrid 33 69) base33_69 &&
      basicTree 33 69 base33_69) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_69 : Prepared 33 69 := Or.inr ⟨base33_69,init33_69⟩
def base33_70 : Nat := baseWord 33 70
theorem init33_70 : initialOK (boxAt 33 70) (cachedGrid 33 70) base33_70 = true ∧
    basicTree 33 70 base33_70 = true := by
  have h : (initialOK (boxAt 33 70) (cachedGrid 33 70) base33_70 &&
      basicTree 33 70 base33_70) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_70 : Prepared 33 70 := Or.inr ⟨base33_70,init33_70⟩
def base33_71 : Nat := baseWord 33 71
theorem init33_71 : initialOK (boxAt 33 71) (cachedGrid 33 71) base33_71 = true ∧
    basicTree 33 71 base33_71 = true := by
  have h : (initialOK (boxAt 33 71) (cachedGrid 33 71) base33_71 &&
      basicTree 33 71 base33_71) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_71 : Prepared 33 71 := Or.inr ⟨base33_71,init33_71⟩
def base33_72 : Nat := baseWord 33 72
theorem init33_72 : initialOK (boxAt 33 72) (cachedGrid 33 72) base33_72 = true ∧
    basicTree 33 72 base33_72 = true := by
  have h : (initialOK (boxAt 33 72) (cachedGrid 33 72) base33_72 &&
      basicTree 33 72 base33_72) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_72 : Prepared 33 72 := Or.inr ⟨base33_72,init33_72⟩
def base33_73 : Nat := baseWord 33 73
theorem init33_73 : initialOK (boxAt 33 73) (cachedGrid 33 73) base33_73 = true ∧
    basicTree 33 73 base33_73 = true := by
  have h : (initialOK (boxAt 33 73) (cachedGrid 33 73) base33_73 &&
      basicTree 33 73 base33_73) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_73 : Prepared 33 73 := Or.inr ⟨base33_73,init33_73⟩
def base33_74 : Nat := baseWord 33 74
theorem init33_74 : initialOK (boxAt 33 74) (cachedGrid 33 74) base33_74 = true ∧
    basicTree 33 74 base33_74 = true := by
  have h : (initialOK (boxAt 33 74) (cachedGrid 33 74) base33_74 &&
      basicTree 33 74 base33_74) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_74 : Prepared 33 74 := Or.inr ⟨base33_74,init33_74⟩
def base33_75 : Nat := baseWord 33 75
theorem init33_75 : initialOK (boxAt 33 75) (cachedGrid 33 75) base33_75 = true ∧
    basicTree 33 75 base33_75 = true := by
  have h : (initialOK (boxAt 33 75) (cachedGrid 33 75) base33_75 &&
      basicTree 33 75 base33_75) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_75 : Prepared 33 75 := Or.inr ⟨base33_75,init33_75⟩
def base33_76 : Nat := baseWord 33 76
theorem init33_76 : initialOK (boxAt 33 76) (cachedGrid 33 76) base33_76 = true ∧
    basicTree 33 76 base33_76 = true := by
  have h : (initialOK (boxAt 33 76) (cachedGrid 33 76) base33_76 &&
      basicTree 33 76 base33_76) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_76 : Prepared 33 76 := Or.inr ⟨base33_76,init33_76⟩
def base33_77 : Nat := baseWord 33 77
theorem init33_77 : initialOK (boxAt 33 77) (cachedGrid 33 77) base33_77 = true ∧
    basicTree 33 77 base33_77 = true := by
  have h : (initialOK (boxAt 33 77) (cachedGrid 33 77) base33_77 &&
      basicTree 33 77 base33_77) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_77 : Prepared 33 77 := Or.inr ⟨base33_77,init33_77⟩
def base33_78 : Nat := baseWord 33 78
theorem init33_78 : initialOK (boxAt 33 78) (cachedGrid 33 78) base33_78 = true ∧
    basicTree 33 78 base33_78 = true := by
  have h : (initialOK (boxAt 33 78) (cachedGrid 33 78) base33_78 &&
      basicTree 33 78 base33_78) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_78 : Prepared 33 78 := Or.inr ⟨base33_78,init33_78⟩
def base33_79 : Nat := baseWord 33 79
theorem init33_79 : initialOK (boxAt 33 79) (cachedGrid 33 79) base33_79 = true ∧
    basicTree 33 79 base33_79 = true := by
  have h : (initialOK (boxAt 33 79) (cachedGrid 33 79) base33_79 &&
      basicTree 33 79 base33_79) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_79 : Prepared 33 79 := Or.inr ⟨base33_79,init33_79⟩

end Stage8Universal.D512
