import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base26_64 : Nat := baseWord 26 64
theorem init26_64 : initialOK (boxAt 26 64) (cachedGrid 26 64) base26_64 = true ∧
    basicTree 26 64 base26_64 = true := by
  have h : (initialOK (boxAt 26 64) (cachedGrid 26 64) base26_64 &&
      basicTree 26 64 base26_64) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_64 : Prepared 26 64 := Or.inr ⟨base26_64,init26_64⟩
def base26_65 : Nat := baseWord 26 65
theorem init26_65 : initialOK (boxAt 26 65) (cachedGrid 26 65) base26_65 = true ∧
    basicTree 26 65 base26_65 = true := by
  have h : (initialOK (boxAt 26 65) (cachedGrid 26 65) base26_65 &&
      basicTree 26 65 base26_65) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_65 : Prepared 26 65 := Or.inr ⟨base26_65,init26_65⟩
def base26_66 : Nat := baseWord 26 66
theorem init26_66 : initialOK (boxAt 26 66) (cachedGrid 26 66) base26_66 = true ∧
    basicTree 26 66 base26_66 = true := by
  have h : (initialOK (boxAt 26 66) (cachedGrid 26 66) base26_66 &&
      basicTree 26 66 base26_66) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_66 : Prepared 26 66 := Or.inr ⟨base26_66,init26_66⟩
def base26_67 : Nat := baseWord 26 67
theorem init26_67 : initialOK (boxAt 26 67) (cachedGrid 26 67) base26_67 = true ∧
    basicTree 26 67 base26_67 = true := by
  have h : (initialOK (boxAt 26 67) (cachedGrid 26 67) base26_67 &&
      basicTree 26 67 base26_67) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_67 : Prepared 26 67 := Or.inr ⟨base26_67,init26_67⟩
def base26_68 : Nat := baseWord 26 68
theorem init26_68 : initialOK (boxAt 26 68) (cachedGrid 26 68) base26_68 = true ∧
    basicTree 26 68 base26_68 = true := by
  have h : (initialOK (boxAt 26 68) (cachedGrid 26 68) base26_68 &&
      basicTree 26 68 base26_68) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_68 : Prepared 26 68 := Or.inr ⟨base26_68,init26_68⟩
def base26_69 : Nat := baseWord 26 69
theorem init26_69 : initialOK (boxAt 26 69) (cachedGrid 26 69) base26_69 = true ∧
    basicTree 26 69 base26_69 = true := by
  have h : (initialOK (boxAt 26 69) (cachedGrid 26 69) base26_69 &&
      basicTree 26 69 base26_69) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_69 : Prepared 26 69 := Or.inr ⟨base26_69,init26_69⟩
def base26_70 : Nat := baseWord 26 70
theorem init26_70 : initialOK (boxAt 26 70) (cachedGrid 26 70) base26_70 = true ∧
    basicTree 26 70 base26_70 = true := by
  have h : (initialOK (boxAt 26 70) (cachedGrid 26 70) base26_70 &&
      basicTree 26 70 base26_70) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_70 : Prepared 26 70 := Or.inr ⟨base26_70,init26_70⟩
def base26_71 : Nat := baseWord 26 71
theorem init26_71 : initialOK (boxAt 26 71) (cachedGrid 26 71) base26_71 = true ∧
    basicTree 26 71 base26_71 = true := by
  have h : (initialOK (boxAt 26 71) (cachedGrid 26 71) base26_71 &&
      basicTree 26 71 base26_71) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_71 : Prepared 26 71 := Or.inr ⟨base26_71,init26_71⟩
def base26_72 : Nat := baseWord 26 72
theorem init26_72 : initialOK (boxAt 26 72) (cachedGrid 26 72) base26_72 = true ∧
    basicTree 26 72 base26_72 = true := by
  have h : (initialOK (boxAt 26 72) (cachedGrid 26 72) base26_72 &&
      basicTree 26 72 base26_72) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_72 : Prepared 26 72 := Or.inr ⟨base26_72,init26_72⟩
def base26_73 : Nat := baseWord 26 73
theorem init26_73 : initialOK (boxAt 26 73) (cachedGrid 26 73) base26_73 = true ∧
    basicTree 26 73 base26_73 = true := by
  have h : (initialOK (boxAt 26 73) (cachedGrid 26 73) base26_73 &&
      basicTree 26 73 base26_73) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_73 : Prepared 26 73 := Or.inr ⟨base26_73,init26_73⟩
def base26_74 : Nat := baseWord 26 74
theorem init26_74 : initialOK (boxAt 26 74) (cachedGrid 26 74) base26_74 = true ∧
    basicTree 26 74 base26_74 = true := by
  have h : (initialOK (boxAt 26 74) (cachedGrid 26 74) base26_74 &&
      basicTree 26 74 base26_74) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_74 : Prepared 26 74 := Or.inr ⟨base26_74,init26_74⟩
def base26_75 : Nat := baseWord 26 75
theorem init26_75 : initialOK (boxAt 26 75) (cachedGrid 26 75) base26_75 = true ∧
    basicTree 26 75 base26_75 = true := by
  have h : (initialOK (boxAt 26 75) (cachedGrid 26 75) base26_75 &&
      basicTree 26 75 base26_75) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_75 : Prepared 26 75 := Or.inr ⟨base26_75,init26_75⟩
def base26_76 : Nat := baseWord 26 76
theorem init26_76 : initialOK (boxAt 26 76) (cachedGrid 26 76) base26_76 = true ∧
    basicTree 26 76 base26_76 = true := by
  have h : (initialOK (boxAt 26 76) (cachedGrid 26 76) base26_76 &&
      basicTree 26 76 base26_76) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_76 : Prepared 26 76 := Or.inr ⟨base26_76,init26_76⟩
def base26_77 : Nat := baseWord 26 77
theorem init26_77 : initialOK (boxAt 26 77) (cachedGrid 26 77) base26_77 = true ∧
    basicTree 26 77 base26_77 = true := by
  have h : (initialOK (boxAt 26 77) (cachedGrid 26 77) base26_77 &&
      basicTree 26 77 base26_77) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_77 : Prepared 26 77 := Or.inr ⟨base26_77,init26_77⟩
def base26_78 : Nat := baseWord 26 78
theorem init26_78 : initialOK (boxAt 26 78) (cachedGrid 26 78) base26_78 = true ∧
    basicTree 26 78 base26_78 = true := by
  have h : (initialOK (boxAt 26 78) (cachedGrid 26 78) base26_78 &&
      basicTree 26 78 base26_78) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_78 : Prepared 26 78 := Or.inr ⟨base26_78,init26_78⟩
def base26_79 : Nat := baseWord 26 79
theorem init26_79 : initialOK (boxAt 26 79) (cachedGrid 26 79) base26_79 = true ∧
    basicTree 26 79 base26_79 = true := by
  have h : (initialOK (boxAt 26 79) (cachedGrid 26 79) base26_79 &&
      basicTree 26 79 base26_79) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_79 : Prepared 26 79 := Or.inr ⟨base26_79,init26_79⟩

end Stage8Universal.D512
