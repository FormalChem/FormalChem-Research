import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_64 : Nat := baseWord 15 64
theorem init15_64 : initialOK (boxAt 15 64) (cachedGrid 15 64) base15_64 = true ∧
    basicTree 15 64 base15_64 = true := by
  have h : (initialOK (boxAt 15 64) (cachedGrid 15 64) base15_64 &&
      basicTree 15 64 base15_64) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_64 : Prepared 15 64 := Or.inr ⟨base15_64,init15_64⟩
def base15_65 : Nat := baseWord 15 65
theorem init15_65 : initialOK (boxAt 15 65) (cachedGrid 15 65) base15_65 = true ∧
    basicTree 15 65 base15_65 = true := by
  have h : (initialOK (boxAt 15 65) (cachedGrid 15 65) base15_65 &&
      basicTree 15 65 base15_65) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_65 : Prepared 15 65 := Or.inr ⟨base15_65,init15_65⟩
def base15_66 : Nat := baseWord 15 66
theorem init15_66 : initialOK (boxAt 15 66) (cachedGrid 15 66) base15_66 = true ∧
    basicTree 15 66 base15_66 = true := by
  have h : (initialOK (boxAt 15 66) (cachedGrid 15 66) base15_66 &&
      basicTree 15 66 base15_66) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_66 : Prepared 15 66 := Or.inr ⟨base15_66,init15_66⟩
def base15_67 : Nat := baseWord 15 67
theorem init15_67 : initialOK (boxAt 15 67) (cachedGrid 15 67) base15_67 = true ∧
    basicTree 15 67 base15_67 = true := by
  have h : (initialOK (boxAt 15 67) (cachedGrid 15 67) base15_67 &&
      basicTree 15 67 base15_67) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_67 : Prepared 15 67 := Or.inr ⟨base15_67,init15_67⟩
def base15_68 : Nat := baseWord 15 68
theorem init15_68 : initialOK (boxAt 15 68) (cachedGrid 15 68) base15_68 = true ∧
    basicTree 15 68 base15_68 = true := by
  have h : (initialOK (boxAt 15 68) (cachedGrid 15 68) base15_68 &&
      basicTree 15 68 base15_68) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_68 : Prepared 15 68 := Or.inr ⟨base15_68,init15_68⟩
def base15_69 : Nat := baseWord 15 69
theorem init15_69 : initialOK (boxAt 15 69) (cachedGrid 15 69) base15_69 = true ∧
    basicTree 15 69 base15_69 = true := by
  have h : (initialOK (boxAt 15 69) (cachedGrid 15 69) base15_69 &&
      basicTree 15 69 base15_69) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_69 : Prepared 15 69 := Or.inr ⟨base15_69,init15_69⟩
def base15_70 : Nat := baseWord 15 70
theorem init15_70 : initialOK (boxAt 15 70) (cachedGrid 15 70) base15_70 = true ∧
    basicTree 15 70 base15_70 = true := by
  have h : (initialOK (boxAt 15 70) (cachedGrid 15 70) base15_70 &&
      basicTree 15 70 base15_70) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_70 : Prepared 15 70 := Or.inr ⟨base15_70,init15_70⟩
def base15_71 : Nat := baseWord 15 71
theorem init15_71 : initialOK (boxAt 15 71) (cachedGrid 15 71) base15_71 = true ∧
    basicTree 15 71 base15_71 = true := by
  have h : (initialOK (boxAt 15 71) (cachedGrid 15 71) base15_71 &&
      basicTree 15 71 base15_71) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_71 : Prepared 15 71 := Or.inr ⟨base15_71,init15_71⟩
def base15_72 : Nat := baseWord 15 72
theorem init15_72 : initialOK (boxAt 15 72) (cachedGrid 15 72) base15_72 = true ∧
    basicTree 15 72 base15_72 = true := by
  have h : (initialOK (boxAt 15 72) (cachedGrid 15 72) base15_72 &&
      basicTree 15 72 base15_72) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_72 : Prepared 15 72 := Or.inr ⟨base15_72,init15_72⟩
def base15_73 : Nat := baseWord 15 73
theorem init15_73 : initialOK (boxAt 15 73) (cachedGrid 15 73) base15_73 = true ∧
    basicTree 15 73 base15_73 = true := by
  have h : (initialOK (boxAt 15 73) (cachedGrid 15 73) base15_73 &&
      basicTree 15 73 base15_73) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_73 : Prepared 15 73 := Or.inr ⟨base15_73,init15_73⟩
def base15_74 : Nat := baseWord 15 74
theorem init15_74 : initialOK (boxAt 15 74) (cachedGrid 15 74) base15_74 = true ∧
    basicTree 15 74 base15_74 = true := by
  have h : (initialOK (boxAt 15 74) (cachedGrid 15 74) base15_74 &&
      basicTree 15 74 base15_74) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_74 : Prepared 15 74 := Or.inr ⟨base15_74,init15_74⟩
def base15_75 : Nat := baseWord 15 75
theorem init15_75 : initialOK (boxAt 15 75) (cachedGrid 15 75) base15_75 = true ∧
    basicTree 15 75 base15_75 = true := by
  have h : (initialOK (boxAt 15 75) (cachedGrid 15 75) base15_75 &&
      basicTree 15 75 base15_75) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_75 : Prepared 15 75 := Or.inr ⟨base15_75,init15_75⟩
def base15_76 : Nat := baseWord 15 76
theorem init15_76 : initialOK (boxAt 15 76) (cachedGrid 15 76) base15_76 = true ∧
    basicTree 15 76 base15_76 = true := by
  have h : (initialOK (boxAt 15 76) (cachedGrid 15 76) base15_76 &&
      basicTree 15 76 base15_76) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_76 : Prepared 15 76 := Or.inr ⟨base15_76,init15_76⟩
def base15_77 : Nat := baseWord 15 77
theorem init15_77 : initialOK (boxAt 15 77) (cachedGrid 15 77) base15_77 = true ∧
    basicTree 15 77 base15_77 = true := by
  have h : (initialOK (boxAt 15 77) (cachedGrid 15 77) base15_77 &&
      basicTree 15 77 base15_77) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_77 : Prepared 15 77 := Or.inr ⟨base15_77,init15_77⟩
def base15_78 : Nat := baseWord 15 78
theorem init15_78 : initialOK (boxAt 15 78) (cachedGrid 15 78) base15_78 = true ∧
    basicTree 15 78 base15_78 = true := by
  have h : (initialOK (boxAt 15 78) (cachedGrid 15 78) base15_78 &&
      basicTree 15 78 base15_78) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_78 : Prepared 15 78 := Or.inr ⟨base15_78,init15_78⟩
def base15_79 : Nat := baseWord 15 79
theorem init15_79 : initialOK (boxAt 15 79) (cachedGrid 15 79) base15_79 = true ∧
    basicTree 15 79 base15_79 = true := by
  have h : (initialOK (boxAt 15 79) (cachedGrid 15 79) base15_79 &&
      basicTree 15 79 base15_79) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_79 : Prepared 15 79 := Or.inr ⟨base15_79,init15_79⟩

end Stage8Universal.D512
