import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base39_64 : Nat := baseWord 39 64
theorem init39_64 : initialOK (boxAt 39 64) (cachedGrid 39 64) base39_64 = true ∧
    basicTree 39 64 base39_64 = true := by
  have h : (initialOK (boxAt 39 64) (cachedGrid 39 64) base39_64 &&
      basicTree 39 64 base39_64) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_64 : Prepared 39 64 := Or.inr ⟨base39_64,init39_64⟩
def base39_65 : Nat := baseWord 39 65
theorem init39_65 : initialOK (boxAt 39 65) (cachedGrid 39 65) base39_65 = true ∧
    basicTree 39 65 base39_65 = true := by
  have h : (initialOK (boxAt 39 65) (cachedGrid 39 65) base39_65 &&
      basicTree 39 65 base39_65) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_65 : Prepared 39 65 := Or.inr ⟨base39_65,init39_65⟩
def base39_66 : Nat := baseWord 39 66
theorem init39_66 : initialOK (boxAt 39 66) (cachedGrid 39 66) base39_66 = true ∧
    basicTree 39 66 base39_66 = true := by
  have h : (initialOK (boxAt 39 66) (cachedGrid 39 66) base39_66 &&
      basicTree 39 66 base39_66) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_66 : Prepared 39 66 := Or.inr ⟨base39_66,init39_66⟩
def base39_67 : Nat := baseWord 39 67
theorem init39_67 : initialOK (boxAt 39 67) (cachedGrid 39 67) base39_67 = true ∧
    basicTree 39 67 base39_67 = true := by
  have h : (initialOK (boxAt 39 67) (cachedGrid 39 67) base39_67 &&
      basicTree 39 67 base39_67) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_67 : Prepared 39 67 := Or.inr ⟨base39_67,init39_67⟩
def base39_68 : Nat := baseWord 39 68
theorem init39_68 : initialOK (boxAt 39 68) (cachedGrid 39 68) base39_68 = true ∧
    basicTree 39 68 base39_68 = true := by
  have h : (initialOK (boxAt 39 68) (cachedGrid 39 68) base39_68 &&
      basicTree 39 68 base39_68) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_68 : Prepared 39 68 := Or.inr ⟨base39_68,init39_68⟩
def base39_69 : Nat := baseWord 39 69
theorem init39_69 : initialOK (boxAt 39 69) (cachedGrid 39 69) base39_69 = true ∧
    basicTree 39 69 base39_69 = true := by
  have h : (initialOK (boxAt 39 69) (cachedGrid 39 69) base39_69 &&
      basicTree 39 69 base39_69) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_69 : Prepared 39 69 := Or.inr ⟨base39_69,init39_69⟩
def base39_70 : Nat := baseWord 39 70
theorem init39_70 : initialOK (boxAt 39 70) (cachedGrid 39 70) base39_70 = true ∧
    basicTree 39 70 base39_70 = true := by
  have h : (initialOK (boxAt 39 70) (cachedGrid 39 70) base39_70 &&
      basicTree 39 70 base39_70) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_70 : Prepared 39 70 := Or.inr ⟨base39_70,init39_70⟩
def base39_71 : Nat := baseWord 39 71
theorem init39_71 : initialOK (boxAt 39 71) (cachedGrid 39 71) base39_71 = true ∧
    basicTree 39 71 base39_71 = true := by
  have h : (initialOK (boxAt 39 71) (cachedGrid 39 71) base39_71 &&
      basicTree 39 71 base39_71) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_71 : Prepared 39 71 := Or.inr ⟨base39_71,init39_71⟩
def base39_72 : Nat := baseWord 39 72
theorem init39_72 : initialOK (boxAt 39 72) (cachedGrid 39 72) base39_72 = true ∧
    basicTree 39 72 base39_72 = true := by
  have h : (initialOK (boxAt 39 72) (cachedGrid 39 72) base39_72 &&
      basicTree 39 72 base39_72) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_72 : Prepared 39 72 := Or.inr ⟨base39_72,init39_72⟩
def base39_73 : Nat := baseWord 39 73
theorem init39_73 : initialOK (boxAt 39 73) (cachedGrid 39 73) base39_73 = true ∧
    basicTree 39 73 base39_73 = true := by
  have h : (initialOK (boxAt 39 73) (cachedGrid 39 73) base39_73 &&
      basicTree 39 73 base39_73) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_73 : Prepared 39 73 := Or.inr ⟨base39_73,init39_73⟩
def base39_74 : Nat := baseWord 39 74
theorem init39_74 : initialOK (boxAt 39 74) (cachedGrid 39 74) base39_74 = true ∧
    basicTree 39 74 base39_74 = true := by
  have h : (initialOK (boxAt 39 74) (cachedGrid 39 74) base39_74 &&
      basicTree 39 74 base39_74) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_74 : Prepared 39 74 := Or.inr ⟨base39_74,init39_74⟩
def base39_75 : Nat := baseWord 39 75
theorem init39_75 : initialOK (boxAt 39 75) (cachedGrid 39 75) base39_75 = true ∧
    basicTree 39 75 base39_75 = true := by
  have h : (initialOK (boxAt 39 75) (cachedGrid 39 75) base39_75 &&
      basicTree 39 75 base39_75) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_75 : Prepared 39 75 := Or.inr ⟨base39_75,init39_75⟩
def base39_76 : Nat := baseWord 39 76
theorem init39_76 : initialOK (boxAt 39 76) (cachedGrid 39 76) base39_76 = true ∧
    basicTree 39 76 base39_76 = true := by
  have h : (initialOK (boxAt 39 76) (cachedGrid 39 76) base39_76 &&
      basicTree 39 76 base39_76) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_76 : Prepared 39 76 := Or.inr ⟨base39_76,init39_76⟩
def base39_77 : Nat := baseWord 39 77
theorem init39_77 : initialOK (boxAt 39 77) (cachedGrid 39 77) base39_77 = true ∧
    basicTree 39 77 base39_77 = true := by
  have h : (initialOK (boxAt 39 77) (cachedGrid 39 77) base39_77 &&
      basicTree 39 77 base39_77) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_77 : Prepared 39 77 := Or.inr ⟨base39_77,init39_77⟩
def base39_78 : Nat := baseWord 39 78
theorem init39_78 : initialOK (boxAt 39 78) (cachedGrid 39 78) base39_78 = true ∧
    basicTree 39 78 base39_78 = true := by
  have h : (initialOK (boxAt 39 78) (cachedGrid 39 78) base39_78 &&
      basicTree 39 78 base39_78) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_78 : Prepared 39 78 := Or.inr ⟨base39_78,init39_78⟩
def base39_79 : Nat := baseWord 39 79
theorem init39_79 : initialOK (boxAt 39 79) (cachedGrid 39 79) base39_79 = true ∧
    basicTree 39 79 base39_79 = true := by
  have h : (initialOK (boxAt 39 79) (cachedGrid 39 79) base39_79 &&
      basicTree 39 79 base39_79) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_79 : Prepared 39 79 := Or.inr ⟨base39_79,init39_79⟩

end Stage8Universal.D512
