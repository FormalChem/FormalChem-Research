import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_64 : Nat := baseWord 9 64
theorem init9_64 : initialOK (boxAt 9 64) (cachedGrid 9 64) base9_64 = true ∧
    basicTree 9 64 base9_64 = true := by
  have h : (initialOK (boxAt 9 64) (cachedGrid 9 64) base9_64 &&
      basicTree 9 64 base9_64) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_64 : Prepared 9 64 := Or.inr ⟨base9_64,init9_64⟩
def base9_65 : Nat := baseWord 9 65
theorem init9_65 : initialOK (boxAt 9 65) (cachedGrid 9 65) base9_65 = true ∧
    basicTree 9 65 base9_65 = true := by
  have h : (initialOK (boxAt 9 65) (cachedGrid 9 65) base9_65 &&
      basicTree 9 65 base9_65) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_65 : Prepared 9 65 := Or.inr ⟨base9_65,init9_65⟩
def base9_66 : Nat := baseWord 9 66
theorem init9_66 : initialOK (boxAt 9 66) (cachedGrid 9 66) base9_66 = true ∧
    basicTree 9 66 base9_66 = true := by
  have h : (initialOK (boxAt 9 66) (cachedGrid 9 66) base9_66 &&
      basicTree 9 66 base9_66) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_66 : Prepared 9 66 := Or.inr ⟨base9_66,init9_66⟩
def base9_67 : Nat := baseWord 9 67
theorem init9_67 : initialOK (boxAt 9 67) (cachedGrid 9 67) base9_67 = true ∧
    basicTree 9 67 base9_67 = true := by
  have h : (initialOK (boxAt 9 67) (cachedGrid 9 67) base9_67 &&
      basicTree 9 67 base9_67) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_67 : Prepared 9 67 := Or.inr ⟨base9_67,init9_67⟩
def base9_68 : Nat := baseWord 9 68
theorem init9_68 : initialOK (boxAt 9 68) (cachedGrid 9 68) base9_68 = true ∧
    basicTree 9 68 base9_68 = true := by
  have h : (initialOK (boxAt 9 68) (cachedGrid 9 68) base9_68 &&
      basicTree 9 68 base9_68) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_68 : Prepared 9 68 := Or.inr ⟨base9_68,init9_68⟩
def base9_69 : Nat := baseWord 9 69
theorem init9_69 : initialOK (boxAt 9 69) (cachedGrid 9 69) base9_69 = true ∧
    basicTree 9 69 base9_69 = true := by
  have h : (initialOK (boxAt 9 69) (cachedGrid 9 69) base9_69 &&
      basicTree 9 69 base9_69) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_69 : Prepared 9 69 := Or.inr ⟨base9_69,init9_69⟩
def base9_70 : Nat := baseWord 9 70
theorem init9_70 : initialOK (boxAt 9 70) (cachedGrid 9 70) base9_70 = true ∧
    basicTree 9 70 base9_70 = true := by
  have h : (initialOK (boxAt 9 70) (cachedGrid 9 70) base9_70 &&
      basicTree 9 70 base9_70) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_70 : Prepared 9 70 := Or.inr ⟨base9_70,init9_70⟩
def base9_71 : Nat := baseWord 9 71
theorem init9_71 : initialOK (boxAt 9 71) (cachedGrid 9 71) base9_71 = true ∧
    basicTree 9 71 base9_71 = true := by
  have h : (initialOK (boxAt 9 71) (cachedGrid 9 71) base9_71 &&
      basicTree 9 71 base9_71) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_71 : Prepared 9 71 := Or.inr ⟨base9_71,init9_71⟩
def base9_72 : Nat := baseWord 9 72
theorem init9_72 : initialOK (boxAt 9 72) (cachedGrid 9 72) base9_72 = true ∧
    basicTree 9 72 base9_72 = true := by
  have h : (initialOK (boxAt 9 72) (cachedGrid 9 72) base9_72 &&
      basicTree 9 72 base9_72) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_72 : Prepared 9 72 := Or.inr ⟨base9_72,init9_72⟩
def base9_73 : Nat := baseWord 9 73
theorem init9_73 : initialOK (boxAt 9 73) (cachedGrid 9 73) base9_73 = true ∧
    basicTree 9 73 base9_73 = true := by
  have h : (initialOK (boxAt 9 73) (cachedGrid 9 73) base9_73 &&
      basicTree 9 73 base9_73) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_73 : Prepared 9 73 := Or.inr ⟨base9_73,init9_73⟩
def base9_74 : Nat := baseWord 9 74
theorem init9_74 : initialOK (boxAt 9 74) (cachedGrid 9 74) base9_74 = true ∧
    basicTree 9 74 base9_74 = true := by
  have h : (initialOK (boxAt 9 74) (cachedGrid 9 74) base9_74 &&
      basicTree 9 74 base9_74) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_74 : Prepared 9 74 := Or.inr ⟨base9_74,init9_74⟩
def base9_75 : Nat := baseWord 9 75
theorem init9_75 : initialOK (boxAt 9 75) (cachedGrid 9 75) base9_75 = true ∧
    basicTree 9 75 base9_75 = true := by
  have h : (initialOK (boxAt 9 75) (cachedGrid 9 75) base9_75 &&
      basicTree 9 75 base9_75) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_75 : Prepared 9 75 := Or.inr ⟨base9_75,init9_75⟩
def base9_76 : Nat := baseWord 9 76
theorem init9_76 : initialOK (boxAt 9 76) (cachedGrid 9 76) base9_76 = true ∧
    basicTree 9 76 base9_76 = true := by
  have h : (initialOK (boxAt 9 76) (cachedGrid 9 76) base9_76 &&
      basicTree 9 76 base9_76) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_76 : Prepared 9 76 := Or.inr ⟨base9_76,init9_76⟩
def base9_77 : Nat := baseWord 9 77
theorem init9_77 : initialOK (boxAt 9 77) (cachedGrid 9 77) base9_77 = true ∧
    basicTree 9 77 base9_77 = true := by
  have h : (initialOK (boxAt 9 77) (cachedGrid 9 77) base9_77 &&
      basicTree 9 77 base9_77) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_77 : Prepared 9 77 := Or.inr ⟨base9_77,init9_77⟩
def base9_78 : Nat := baseWord 9 78
theorem init9_78 : initialOK (boxAt 9 78) (cachedGrid 9 78) base9_78 = true ∧
    basicTree 9 78 base9_78 = true := by
  have h : (initialOK (boxAt 9 78) (cachedGrid 9 78) base9_78 &&
      basicTree 9 78 base9_78) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_78 : Prepared 9 78 := Or.inr ⟨base9_78,init9_78⟩
def base9_79 : Nat := baseWord 9 79
theorem init9_79 : initialOK (boxAt 9 79) (cachedGrid 9 79) base9_79 = true ∧
    basicTree 9 79 base9_79 = true := by
  have h : (initialOK (boxAt 9 79) (cachedGrid 9 79) base9_79 &&
      basicTree 9 79 base9_79) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_79 : Prepared 9 79 := Or.inr ⟨base9_79,init9_79⟩

end Stage8Universal.D512
