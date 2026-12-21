import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_64 : Nat := baseWord 5 64
theorem init5_64 : initialOK (boxAt 5 64) (cachedGrid 5 64) base5_64 = true ∧
    basicTree 5 64 base5_64 = true := by
  have h : (initialOK (boxAt 5 64) (cachedGrid 5 64) base5_64 &&
      basicTree 5 64 base5_64) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_64 : Prepared 5 64 := Or.inr ⟨base5_64,init5_64⟩
def base5_65 : Nat := baseWord 5 65
theorem init5_65 : initialOK (boxAt 5 65) (cachedGrid 5 65) base5_65 = true ∧
    basicTree 5 65 base5_65 = true := by
  have h : (initialOK (boxAt 5 65) (cachedGrid 5 65) base5_65 &&
      basicTree 5 65 base5_65) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_65 : Prepared 5 65 := Or.inr ⟨base5_65,init5_65⟩
def base5_66 : Nat := baseWord 5 66
theorem init5_66 : initialOK (boxAt 5 66) (cachedGrid 5 66) base5_66 = true ∧
    basicTree 5 66 base5_66 = true := by
  have h : (initialOK (boxAt 5 66) (cachedGrid 5 66) base5_66 &&
      basicTree 5 66 base5_66) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_66 : Prepared 5 66 := Or.inr ⟨base5_66,init5_66⟩
def base5_67 : Nat := baseWord 5 67
theorem init5_67 : initialOK (boxAt 5 67) (cachedGrid 5 67) base5_67 = true ∧
    basicTree 5 67 base5_67 = true := by
  have h : (initialOK (boxAt 5 67) (cachedGrid 5 67) base5_67 &&
      basicTree 5 67 base5_67) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_67 : Prepared 5 67 := Or.inr ⟨base5_67,init5_67⟩
def base5_68 : Nat := baseWord 5 68
theorem init5_68 : initialOK (boxAt 5 68) (cachedGrid 5 68) base5_68 = true ∧
    basicTree 5 68 base5_68 = true := by
  have h : (initialOK (boxAt 5 68) (cachedGrid 5 68) base5_68 &&
      basicTree 5 68 base5_68) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_68 : Prepared 5 68 := Or.inr ⟨base5_68,init5_68⟩
def base5_69 : Nat := baseWord 5 69
theorem init5_69 : initialOK (boxAt 5 69) (cachedGrid 5 69) base5_69 = true ∧
    basicTree 5 69 base5_69 = true := by
  have h : (initialOK (boxAt 5 69) (cachedGrid 5 69) base5_69 &&
      basicTree 5 69 base5_69) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_69 : Prepared 5 69 := Or.inr ⟨base5_69,init5_69⟩
def base5_70 : Nat := baseWord 5 70
theorem init5_70 : initialOK (boxAt 5 70) (cachedGrid 5 70) base5_70 = true ∧
    basicTree 5 70 base5_70 = true := by
  have h : (initialOK (boxAt 5 70) (cachedGrid 5 70) base5_70 &&
      basicTree 5 70 base5_70) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_70 : Prepared 5 70 := Or.inr ⟨base5_70,init5_70⟩
def base5_71 : Nat := baseWord 5 71
theorem init5_71 : initialOK (boxAt 5 71) (cachedGrid 5 71) base5_71 = true ∧
    basicTree 5 71 base5_71 = true := by
  have h : (initialOK (boxAt 5 71) (cachedGrid 5 71) base5_71 &&
      basicTree 5 71 base5_71) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_71 : Prepared 5 71 := Or.inr ⟨base5_71,init5_71⟩
def base5_72 : Nat := baseWord 5 72
theorem init5_72 : initialOK (boxAt 5 72) (cachedGrid 5 72) base5_72 = true ∧
    basicTree 5 72 base5_72 = true := by
  have h : (initialOK (boxAt 5 72) (cachedGrid 5 72) base5_72 &&
      basicTree 5 72 base5_72) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_72 : Prepared 5 72 := Or.inr ⟨base5_72,init5_72⟩
def base5_73 : Nat := baseWord 5 73
theorem init5_73 : initialOK (boxAt 5 73) (cachedGrid 5 73) base5_73 = true ∧
    basicTree 5 73 base5_73 = true := by
  have h : (initialOK (boxAt 5 73) (cachedGrid 5 73) base5_73 &&
      basicTree 5 73 base5_73) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_73 : Prepared 5 73 := Or.inr ⟨base5_73,init5_73⟩
def base5_74 : Nat := baseWord 5 74
theorem init5_74 : initialOK (boxAt 5 74) (cachedGrid 5 74) base5_74 = true ∧
    basicTree 5 74 base5_74 = true := by
  have h : (initialOK (boxAt 5 74) (cachedGrid 5 74) base5_74 &&
      basicTree 5 74 base5_74) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_74 : Prepared 5 74 := Or.inr ⟨base5_74,init5_74⟩
def base5_75 : Nat := baseWord 5 75
theorem init5_75 : initialOK (boxAt 5 75) (cachedGrid 5 75) base5_75 = true ∧
    basicTree 5 75 base5_75 = true := by
  have h : (initialOK (boxAt 5 75) (cachedGrid 5 75) base5_75 &&
      basicTree 5 75 base5_75) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_75 : Prepared 5 75 := Or.inr ⟨base5_75,init5_75⟩
def base5_76 : Nat := baseWord 5 76
theorem init5_76 : initialOK (boxAt 5 76) (cachedGrid 5 76) base5_76 = true ∧
    basicTree 5 76 base5_76 = true := by
  have h : (initialOK (boxAt 5 76) (cachedGrid 5 76) base5_76 &&
      basicTree 5 76 base5_76) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_76 : Prepared 5 76 := Or.inr ⟨base5_76,init5_76⟩
def base5_77 : Nat := baseWord 5 77
theorem init5_77 : initialOK (boxAt 5 77) (cachedGrid 5 77) base5_77 = true ∧
    basicTree 5 77 base5_77 = true := by
  have h : (initialOK (boxAt 5 77) (cachedGrid 5 77) base5_77 &&
      basicTree 5 77 base5_77) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_77 : Prepared 5 77 := Or.inr ⟨base5_77,init5_77⟩
def base5_78 : Nat := baseWord 5 78
theorem init5_78 : initialOK (boxAt 5 78) (cachedGrid 5 78) base5_78 = true ∧
    basicTree 5 78 base5_78 = true := by
  have h : (initialOK (boxAt 5 78) (cachedGrid 5 78) base5_78 &&
      basicTree 5 78 base5_78) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_78 : Prepared 5 78 := Or.inr ⟨base5_78,init5_78⟩
def base5_79 : Nat := baseWord 5 79
theorem init5_79 : initialOK (boxAt 5 79) (cachedGrid 5 79) base5_79 = true ∧
    basicTree 5 79 base5_79 = true := by
  have h : (initialOK (boxAt 5 79) (cachedGrid 5 79) base5_79 &&
      basicTree 5 79 base5_79) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_79 : Prepared 5 79 := Or.inr ⟨base5_79,init5_79⟩

end Stage8Universal.D512
