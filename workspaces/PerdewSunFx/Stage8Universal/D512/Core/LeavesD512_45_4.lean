import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base45_64 : Nat := baseWord 45 64
theorem init45_64 : initialOK (boxAt 45 64) (cachedGrid 45 64) base45_64 = true ∧
    basicTree 45 64 base45_64 = true := by
  have h : (initialOK (boxAt 45 64) (cachedGrid 45 64) base45_64 &&
      basicTree 45 64 base45_64) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_64 : Prepared 45 64 := Or.inr ⟨base45_64,init45_64⟩
def base45_65 : Nat := baseWord 45 65
theorem init45_65 : initialOK (boxAt 45 65) (cachedGrid 45 65) base45_65 = true ∧
    basicTree 45 65 base45_65 = true := by
  have h : (initialOK (boxAt 45 65) (cachedGrid 45 65) base45_65 &&
      basicTree 45 65 base45_65) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_65 : Prepared 45 65 := Or.inr ⟨base45_65,init45_65⟩
def base45_66 : Nat := baseWord 45 66
theorem init45_66 : initialOK (boxAt 45 66) (cachedGrid 45 66) base45_66 = true ∧
    basicTree 45 66 base45_66 = true := by
  have h : (initialOK (boxAt 45 66) (cachedGrid 45 66) base45_66 &&
      basicTree 45 66 base45_66) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_66 : Prepared 45 66 := Or.inr ⟨base45_66,init45_66⟩
def base45_67 : Nat := baseWord 45 67
theorem init45_67 : initialOK (boxAt 45 67) (cachedGrid 45 67) base45_67 = true ∧
    basicTree 45 67 base45_67 = true := by
  have h : (initialOK (boxAt 45 67) (cachedGrid 45 67) base45_67 &&
      basicTree 45 67 base45_67) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_67 : Prepared 45 67 := Or.inr ⟨base45_67,init45_67⟩
def base45_68 : Nat := baseWord 45 68
theorem init45_68 : initialOK (boxAt 45 68) (cachedGrid 45 68) base45_68 = true ∧
    basicTree 45 68 base45_68 = true := by
  have h : (initialOK (boxAt 45 68) (cachedGrid 45 68) base45_68 &&
      basicTree 45 68 base45_68) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_68 : Prepared 45 68 := Or.inr ⟨base45_68,init45_68⟩
def base45_69 : Nat := baseWord 45 69
theorem init45_69 : initialOK (boxAt 45 69) (cachedGrid 45 69) base45_69 = true ∧
    basicTree 45 69 base45_69 = true := by
  have h : (initialOK (boxAt 45 69) (cachedGrid 45 69) base45_69 &&
      basicTree 45 69 base45_69) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_69 : Prepared 45 69 := Or.inr ⟨base45_69,init45_69⟩
def base45_70 : Nat := baseWord 45 70
theorem init45_70 : initialOK (boxAt 45 70) (cachedGrid 45 70) base45_70 = true ∧
    basicTree 45 70 base45_70 = true := by
  have h : (initialOK (boxAt 45 70) (cachedGrid 45 70) base45_70 &&
      basicTree 45 70 base45_70) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_70 : Prepared 45 70 := Or.inr ⟨base45_70,init45_70⟩
def base45_71 : Nat := baseWord 45 71
theorem init45_71 : initialOK (boxAt 45 71) (cachedGrid 45 71) base45_71 = true ∧
    basicTree 45 71 base45_71 = true := by
  have h : (initialOK (boxAt 45 71) (cachedGrid 45 71) base45_71 &&
      basicTree 45 71 base45_71) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_71 : Prepared 45 71 := Or.inr ⟨base45_71,init45_71⟩
def base45_72 : Nat := baseWord 45 72
theorem init45_72 : initialOK (boxAt 45 72) (cachedGrid 45 72) base45_72 = true ∧
    basicTree 45 72 base45_72 = true := by
  have h : (initialOK (boxAt 45 72) (cachedGrid 45 72) base45_72 &&
      basicTree 45 72 base45_72) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_72 : Prepared 45 72 := Or.inr ⟨base45_72,init45_72⟩
def base45_73 : Nat := baseWord 45 73
theorem init45_73 : initialOK (boxAt 45 73) (cachedGrid 45 73) base45_73 = true ∧
    basicTree 45 73 base45_73 = true := by
  have h : (initialOK (boxAt 45 73) (cachedGrid 45 73) base45_73 &&
      basicTree 45 73 base45_73) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_73 : Prepared 45 73 := Or.inr ⟨base45_73,init45_73⟩
def base45_74 : Nat := baseWord 45 74
theorem init45_74 : initialOK (boxAt 45 74) (cachedGrid 45 74) base45_74 = true ∧
    basicTree 45 74 base45_74 = true := by
  have h : (initialOK (boxAt 45 74) (cachedGrid 45 74) base45_74 &&
      basicTree 45 74 base45_74) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_74 : Prepared 45 74 := Or.inr ⟨base45_74,init45_74⟩
def base45_75 : Nat := baseWord 45 75
theorem init45_75 : initialOK (boxAt 45 75) (cachedGrid 45 75) base45_75 = true ∧
    basicTree 45 75 base45_75 = true := by
  have h : (initialOK (boxAt 45 75) (cachedGrid 45 75) base45_75 &&
      basicTree 45 75 base45_75) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_75 : Prepared 45 75 := Or.inr ⟨base45_75,init45_75⟩
def base45_76 : Nat := baseWord 45 76
theorem init45_76 : initialOK (boxAt 45 76) (cachedGrid 45 76) base45_76 = true ∧
    basicTree 45 76 base45_76 = true := by
  have h : (initialOK (boxAt 45 76) (cachedGrid 45 76) base45_76 &&
      basicTree 45 76 base45_76) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_76 : Prepared 45 76 := Or.inr ⟨base45_76,init45_76⟩
def base45_77 : Nat := baseWord 45 77
theorem init45_77 : initialOK (boxAt 45 77) (cachedGrid 45 77) base45_77 = true ∧
    basicTree 45 77 base45_77 = true := by
  have h : (initialOK (boxAt 45 77) (cachedGrid 45 77) base45_77 &&
      basicTree 45 77 base45_77) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_77 : Prepared 45 77 := Or.inr ⟨base45_77,init45_77⟩
def base45_78 : Nat := baseWord 45 78
theorem init45_78 : initialOK (boxAt 45 78) (cachedGrid 45 78) base45_78 = true ∧
    basicTree 45 78 base45_78 = true := by
  have h : (initialOK (boxAt 45 78) (cachedGrid 45 78) base45_78 &&
      basicTree 45 78 base45_78) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_78 : Prepared 45 78 := Or.inr ⟨base45_78,init45_78⟩
def base45_79 : Nat := baseWord 45 79
theorem init45_79 : initialOK (boxAt 45 79) (cachedGrid 45 79) base45_79 = true ∧
    basicTree 45 79 base45_79 = true := by
  have h : (initialOK (boxAt 45 79) (cachedGrid 45 79) base45_79 &&
      basicTree 45 79 base45_79) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_79 : Prepared 45 79 := Or.inr ⟨base45_79,init45_79⟩

end Stage8Universal.D512
