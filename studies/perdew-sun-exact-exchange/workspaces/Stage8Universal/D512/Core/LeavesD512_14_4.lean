import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base14_64 : Nat := baseWord 14 64
theorem init14_64 : initialOK (boxAt 14 64) (cachedGrid 14 64) base14_64 = true ∧
    basicTree 14 64 base14_64 = true := by
  have h : (initialOK (boxAt 14 64) (cachedGrid 14 64) base14_64 &&
      basicTree 14 64 base14_64) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_64 : Prepared 14 64 := Or.inr ⟨base14_64,init14_64⟩
def base14_65 : Nat := baseWord 14 65
theorem init14_65 : initialOK (boxAt 14 65) (cachedGrid 14 65) base14_65 = true ∧
    basicTree 14 65 base14_65 = true := by
  have h : (initialOK (boxAt 14 65) (cachedGrid 14 65) base14_65 &&
      basicTree 14 65 base14_65) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_65 : Prepared 14 65 := Or.inr ⟨base14_65,init14_65⟩
def base14_66 : Nat := baseWord 14 66
theorem init14_66 : initialOK (boxAt 14 66) (cachedGrid 14 66) base14_66 = true ∧
    basicTree 14 66 base14_66 = true := by
  have h : (initialOK (boxAt 14 66) (cachedGrid 14 66) base14_66 &&
      basicTree 14 66 base14_66) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_66 : Prepared 14 66 := Or.inr ⟨base14_66,init14_66⟩
def base14_67 : Nat := baseWord 14 67
theorem init14_67 : initialOK (boxAt 14 67) (cachedGrid 14 67) base14_67 = true ∧
    basicTree 14 67 base14_67 = true := by
  have h : (initialOK (boxAt 14 67) (cachedGrid 14 67) base14_67 &&
      basicTree 14 67 base14_67) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_67 : Prepared 14 67 := Or.inr ⟨base14_67,init14_67⟩
def base14_68 : Nat := baseWord 14 68
theorem init14_68 : initialOK (boxAt 14 68) (cachedGrid 14 68) base14_68 = true ∧
    basicTree 14 68 base14_68 = true := by
  have h : (initialOK (boxAt 14 68) (cachedGrid 14 68) base14_68 &&
      basicTree 14 68 base14_68) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_68 : Prepared 14 68 := Or.inr ⟨base14_68,init14_68⟩
def base14_69 : Nat := baseWord 14 69
theorem init14_69 : initialOK (boxAt 14 69) (cachedGrid 14 69) base14_69 = true ∧
    basicTree 14 69 base14_69 = true := by
  have h : (initialOK (boxAt 14 69) (cachedGrid 14 69) base14_69 &&
      basicTree 14 69 base14_69) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_69 : Prepared 14 69 := Or.inr ⟨base14_69,init14_69⟩
def base14_70 : Nat := baseWord 14 70
theorem init14_70 : initialOK (boxAt 14 70) (cachedGrid 14 70) base14_70 = true ∧
    basicTree 14 70 base14_70 = true := by
  have h : (initialOK (boxAt 14 70) (cachedGrid 14 70) base14_70 &&
      basicTree 14 70 base14_70) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_70 : Prepared 14 70 := Or.inr ⟨base14_70,init14_70⟩
def base14_71 : Nat := baseWord 14 71
theorem init14_71 : initialOK (boxAt 14 71) (cachedGrid 14 71) base14_71 = true ∧
    basicTree 14 71 base14_71 = true := by
  have h : (initialOK (boxAt 14 71) (cachedGrid 14 71) base14_71 &&
      basicTree 14 71 base14_71) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_71 : Prepared 14 71 := Or.inr ⟨base14_71,init14_71⟩
def base14_72 : Nat := baseWord 14 72
theorem init14_72 : initialOK (boxAt 14 72) (cachedGrid 14 72) base14_72 = true ∧
    basicTree 14 72 base14_72 = true := by
  have h : (initialOK (boxAt 14 72) (cachedGrid 14 72) base14_72 &&
      basicTree 14 72 base14_72) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_72 : Prepared 14 72 := Or.inr ⟨base14_72,init14_72⟩
def base14_73 : Nat := baseWord 14 73
theorem init14_73 : initialOK (boxAt 14 73) (cachedGrid 14 73) base14_73 = true ∧
    basicTree 14 73 base14_73 = true := by
  have h : (initialOK (boxAt 14 73) (cachedGrid 14 73) base14_73 &&
      basicTree 14 73 base14_73) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_73 : Prepared 14 73 := Or.inr ⟨base14_73,init14_73⟩
def base14_74 : Nat := baseWord 14 74
theorem init14_74 : initialOK (boxAt 14 74) (cachedGrid 14 74) base14_74 = true ∧
    basicTree 14 74 base14_74 = true := by
  have h : (initialOK (boxAt 14 74) (cachedGrid 14 74) base14_74 &&
      basicTree 14 74 base14_74) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_74 : Prepared 14 74 := Or.inr ⟨base14_74,init14_74⟩
def base14_75 : Nat := baseWord 14 75
theorem init14_75 : initialOK (boxAt 14 75) (cachedGrid 14 75) base14_75 = true ∧
    basicTree 14 75 base14_75 = true := by
  have h : (initialOK (boxAt 14 75) (cachedGrid 14 75) base14_75 &&
      basicTree 14 75 base14_75) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_75 : Prepared 14 75 := Or.inr ⟨base14_75,init14_75⟩
def base14_76 : Nat := baseWord 14 76
theorem init14_76 : initialOK (boxAt 14 76) (cachedGrid 14 76) base14_76 = true ∧
    basicTree 14 76 base14_76 = true := by
  have h : (initialOK (boxAt 14 76) (cachedGrid 14 76) base14_76 &&
      basicTree 14 76 base14_76) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_76 : Prepared 14 76 := Or.inr ⟨base14_76,init14_76⟩
def base14_77 : Nat := baseWord 14 77
theorem init14_77 : initialOK (boxAt 14 77) (cachedGrid 14 77) base14_77 = true ∧
    basicTree 14 77 base14_77 = true := by
  have h : (initialOK (boxAt 14 77) (cachedGrid 14 77) base14_77 &&
      basicTree 14 77 base14_77) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_77 : Prepared 14 77 := Or.inr ⟨base14_77,init14_77⟩
def base14_78 : Nat := baseWord 14 78
theorem init14_78 : initialOK (boxAt 14 78) (cachedGrid 14 78) base14_78 = true ∧
    basicTree 14 78 base14_78 = true := by
  have h : (initialOK (boxAt 14 78) (cachedGrid 14 78) base14_78 &&
      basicTree 14 78 base14_78) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_78 : Prepared 14 78 := Or.inr ⟨base14_78,init14_78⟩
def base14_79 : Nat := baseWord 14 79
theorem init14_79 : initialOK (boxAt 14 79) (cachedGrid 14 79) base14_79 = true ∧
    basicTree 14 79 base14_79 = true := by
  have h : (initialOK (boxAt 14 79) (cachedGrid 14 79) base14_79 &&
      basicTree 14 79 base14_79) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_79 : Prepared 14 79 := Or.inr ⟨base14_79,init14_79⟩

end Stage8Universal.D512
