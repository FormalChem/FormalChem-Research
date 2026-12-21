import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_64 : Nat := baseWord 21 64
theorem init21_64 : initialOK (boxAt 21 64) (cachedGrid 21 64) base21_64 = true ∧
    basicTree 21 64 base21_64 = true := by
  have h : (initialOK (boxAt 21 64) (cachedGrid 21 64) base21_64 &&
      basicTree 21 64 base21_64) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_64 : Prepared 21 64 := Or.inr ⟨base21_64,init21_64⟩
def base21_65 : Nat := baseWord 21 65
theorem init21_65 : initialOK (boxAt 21 65) (cachedGrid 21 65) base21_65 = true ∧
    basicTree 21 65 base21_65 = true := by
  have h : (initialOK (boxAt 21 65) (cachedGrid 21 65) base21_65 &&
      basicTree 21 65 base21_65) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_65 : Prepared 21 65 := Or.inr ⟨base21_65,init21_65⟩
def base21_66 : Nat := baseWord 21 66
theorem init21_66 : initialOK (boxAt 21 66) (cachedGrid 21 66) base21_66 = true ∧
    basicTree 21 66 base21_66 = true := by
  have h : (initialOK (boxAt 21 66) (cachedGrid 21 66) base21_66 &&
      basicTree 21 66 base21_66) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_66 : Prepared 21 66 := Or.inr ⟨base21_66,init21_66⟩
def base21_67 : Nat := baseWord 21 67
theorem init21_67 : initialOK (boxAt 21 67) (cachedGrid 21 67) base21_67 = true ∧
    basicTree 21 67 base21_67 = true := by
  have h : (initialOK (boxAt 21 67) (cachedGrid 21 67) base21_67 &&
      basicTree 21 67 base21_67) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_67 : Prepared 21 67 := Or.inr ⟨base21_67,init21_67⟩
def base21_68 : Nat := baseWord 21 68
theorem init21_68 : initialOK (boxAt 21 68) (cachedGrid 21 68) base21_68 = true ∧
    basicTree 21 68 base21_68 = true := by
  have h : (initialOK (boxAt 21 68) (cachedGrid 21 68) base21_68 &&
      basicTree 21 68 base21_68) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_68 : Prepared 21 68 := Or.inr ⟨base21_68,init21_68⟩
def base21_69 : Nat := baseWord 21 69
theorem init21_69 : initialOK (boxAt 21 69) (cachedGrid 21 69) base21_69 = true ∧
    basicTree 21 69 base21_69 = true := by
  have h : (initialOK (boxAt 21 69) (cachedGrid 21 69) base21_69 &&
      basicTree 21 69 base21_69) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_69 : Prepared 21 69 := Or.inr ⟨base21_69,init21_69⟩
def base21_70 : Nat := baseWord 21 70
theorem init21_70 : initialOK (boxAt 21 70) (cachedGrid 21 70) base21_70 = true ∧
    basicTree 21 70 base21_70 = true := by
  have h : (initialOK (boxAt 21 70) (cachedGrid 21 70) base21_70 &&
      basicTree 21 70 base21_70) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_70 : Prepared 21 70 := Or.inr ⟨base21_70,init21_70⟩
def base21_71 : Nat := baseWord 21 71
theorem init21_71 : initialOK (boxAt 21 71) (cachedGrid 21 71) base21_71 = true ∧
    basicTree 21 71 base21_71 = true := by
  have h : (initialOK (boxAt 21 71) (cachedGrid 21 71) base21_71 &&
      basicTree 21 71 base21_71) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_71 : Prepared 21 71 := Or.inr ⟨base21_71,init21_71⟩
def base21_72 : Nat := baseWord 21 72
theorem init21_72 : initialOK (boxAt 21 72) (cachedGrid 21 72) base21_72 = true ∧
    basicTree 21 72 base21_72 = true := by
  have h : (initialOK (boxAt 21 72) (cachedGrid 21 72) base21_72 &&
      basicTree 21 72 base21_72) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_72 : Prepared 21 72 := Or.inr ⟨base21_72,init21_72⟩
def base21_73 : Nat := baseWord 21 73
theorem init21_73 : initialOK (boxAt 21 73) (cachedGrid 21 73) base21_73 = true ∧
    basicTree 21 73 base21_73 = true := by
  have h : (initialOK (boxAt 21 73) (cachedGrid 21 73) base21_73 &&
      basicTree 21 73 base21_73) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_73 : Prepared 21 73 := Or.inr ⟨base21_73,init21_73⟩
def base21_74 : Nat := baseWord 21 74
theorem init21_74 : initialOK (boxAt 21 74) (cachedGrid 21 74) base21_74 = true ∧
    basicTree 21 74 base21_74 = true := by
  have h : (initialOK (boxAt 21 74) (cachedGrid 21 74) base21_74 &&
      basicTree 21 74 base21_74) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_74 : Prepared 21 74 := Or.inr ⟨base21_74,init21_74⟩
def base21_75 : Nat := baseWord 21 75
theorem init21_75 : initialOK (boxAt 21 75) (cachedGrid 21 75) base21_75 = true ∧
    basicTree 21 75 base21_75 = true := by
  have h : (initialOK (boxAt 21 75) (cachedGrid 21 75) base21_75 &&
      basicTree 21 75 base21_75) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_75 : Prepared 21 75 := Or.inr ⟨base21_75,init21_75⟩
def base21_76 : Nat := baseWord 21 76
theorem init21_76 : initialOK (boxAt 21 76) (cachedGrid 21 76) base21_76 = true ∧
    basicTree 21 76 base21_76 = true := by
  have h : (initialOK (boxAt 21 76) (cachedGrid 21 76) base21_76 &&
      basicTree 21 76 base21_76) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_76 : Prepared 21 76 := Or.inr ⟨base21_76,init21_76⟩
def base21_77 : Nat := baseWord 21 77
theorem init21_77 : initialOK (boxAt 21 77) (cachedGrid 21 77) base21_77 = true ∧
    basicTree 21 77 base21_77 = true := by
  have h : (initialOK (boxAt 21 77) (cachedGrid 21 77) base21_77 &&
      basicTree 21 77 base21_77) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_77 : Prepared 21 77 := Or.inr ⟨base21_77,init21_77⟩
def base21_78 : Nat := baseWord 21 78
theorem init21_78 : initialOK (boxAt 21 78) (cachedGrid 21 78) base21_78 = true ∧
    basicTree 21 78 base21_78 = true := by
  have h : (initialOK (boxAt 21 78) (cachedGrid 21 78) base21_78 &&
      basicTree 21 78 base21_78) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_78 : Prepared 21 78 := Or.inr ⟨base21_78,init21_78⟩
def base21_79 : Nat := baseWord 21 79
theorem init21_79 : initialOK (boxAt 21 79) (cachedGrid 21 79) base21_79 = true ∧
    basicTree 21 79 base21_79 = true := by
  have h : (initialOK (boxAt 21 79) (cachedGrid 21 79) base21_79 &&
      basicTree 21 79 base21_79) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_79 : Prepared 21 79 := Or.inr ⟨base21_79,init21_79⟩

end Stage8Universal.D512
