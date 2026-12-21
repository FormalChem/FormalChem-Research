import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_64 : Nat := baseWord 18 64
theorem init18_64 : initialOK (boxAt 18 64) (cachedGrid 18 64) base18_64 = true ∧
    basicTree 18 64 base18_64 = true := by
  have h : (initialOK (boxAt 18 64) (cachedGrid 18 64) base18_64 &&
      basicTree 18 64 base18_64) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_64 : Prepared 18 64 := Or.inr ⟨base18_64,init18_64⟩
def base18_65 : Nat := baseWord 18 65
theorem init18_65 : initialOK (boxAt 18 65) (cachedGrid 18 65) base18_65 = true ∧
    basicTree 18 65 base18_65 = true := by
  have h : (initialOK (boxAt 18 65) (cachedGrid 18 65) base18_65 &&
      basicTree 18 65 base18_65) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_65 : Prepared 18 65 := Or.inr ⟨base18_65,init18_65⟩
def base18_66 : Nat := baseWord 18 66
theorem init18_66 : initialOK (boxAt 18 66) (cachedGrid 18 66) base18_66 = true ∧
    basicTree 18 66 base18_66 = true := by
  have h : (initialOK (boxAt 18 66) (cachedGrid 18 66) base18_66 &&
      basicTree 18 66 base18_66) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_66 : Prepared 18 66 := Or.inr ⟨base18_66,init18_66⟩
def base18_67 : Nat := baseWord 18 67
theorem init18_67 : initialOK (boxAt 18 67) (cachedGrid 18 67) base18_67 = true ∧
    basicTree 18 67 base18_67 = true := by
  have h : (initialOK (boxAt 18 67) (cachedGrid 18 67) base18_67 &&
      basicTree 18 67 base18_67) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_67 : Prepared 18 67 := Or.inr ⟨base18_67,init18_67⟩
def base18_68 : Nat := baseWord 18 68
theorem init18_68 : initialOK (boxAt 18 68) (cachedGrid 18 68) base18_68 = true ∧
    basicTree 18 68 base18_68 = true := by
  have h : (initialOK (boxAt 18 68) (cachedGrid 18 68) base18_68 &&
      basicTree 18 68 base18_68) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_68 : Prepared 18 68 := Or.inr ⟨base18_68,init18_68⟩
def base18_69 : Nat := baseWord 18 69
theorem init18_69 : initialOK (boxAt 18 69) (cachedGrid 18 69) base18_69 = true ∧
    basicTree 18 69 base18_69 = true := by
  have h : (initialOK (boxAt 18 69) (cachedGrid 18 69) base18_69 &&
      basicTree 18 69 base18_69) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_69 : Prepared 18 69 := Or.inr ⟨base18_69,init18_69⟩
def base18_70 : Nat := baseWord 18 70
theorem init18_70 : initialOK (boxAt 18 70) (cachedGrid 18 70) base18_70 = true ∧
    basicTree 18 70 base18_70 = true := by
  have h : (initialOK (boxAt 18 70) (cachedGrid 18 70) base18_70 &&
      basicTree 18 70 base18_70) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_70 : Prepared 18 70 := Or.inr ⟨base18_70,init18_70⟩
def base18_71 : Nat := baseWord 18 71
theorem init18_71 : initialOK (boxAt 18 71) (cachedGrid 18 71) base18_71 = true ∧
    basicTree 18 71 base18_71 = true := by
  have h : (initialOK (boxAt 18 71) (cachedGrid 18 71) base18_71 &&
      basicTree 18 71 base18_71) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_71 : Prepared 18 71 := Or.inr ⟨base18_71,init18_71⟩
def base18_72 : Nat := baseWord 18 72
theorem init18_72 : initialOK (boxAt 18 72) (cachedGrid 18 72) base18_72 = true ∧
    basicTree 18 72 base18_72 = true := by
  have h : (initialOK (boxAt 18 72) (cachedGrid 18 72) base18_72 &&
      basicTree 18 72 base18_72) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_72 : Prepared 18 72 := Or.inr ⟨base18_72,init18_72⟩
def base18_73 : Nat := baseWord 18 73
theorem init18_73 : initialOK (boxAt 18 73) (cachedGrid 18 73) base18_73 = true ∧
    basicTree 18 73 base18_73 = true := by
  have h : (initialOK (boxAt 18 73) (cachedGrid 18 73) base18_73 &&
      basicTree 18 73 base18_73) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_73 : Prepared 18 73 := Or.inr ⟨base18_73,init18_73⟩
def base18_74 : Nat := baseWord 18 74
theorem init18_74 : initialOK (boxAt 18 74) (cachedGrid 18 74) base18_74 = true ∧
    basicTree 18 74 base18_74 = true := by
  have h : (initialOK (boxAt 18 74) (cachedGrid 18 74) base18_74 &&
      basicTree 18 74 base18_74) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_74 : Prepared 18 74 := Or.inr ⟨base18_74,init18_74⟩
def base18_75 : Nat := baseWord 18 75
theorem init18_75 : initialOK (boxAt 18 75) (cachedGrid 18 75) base18_75 = true ∧
    basicTree 18 75 base18_75 = true := by
  have h : (initialOK (boxAt 18 75) (cachedGrid 18 75) base18_75 &&
      basicTree 18 75 base18_75) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_75 : Prepared 18 75 := Or.inr ⟨base18_75,init18_75⟩
def base18_76 : Nat := baseWord 18 76
theorem init18_76 : initialOK (boxAt 18 76) (cachedGrid 18 76) base18_76 = true ∧
    basicTree 18 76 base18_76 = true := by
  have h : (initialOK (boxAt 18 76) (cachedGrid 18 76) base18_76 &&
      basicTree 18 76 base18_76) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_76 : Prepared 18 76 := Or.inr ⟨base18_76,init18_76⟩
def base18_77 : Nat := baseWord 18 77
theorem init18_77 : initialOK (boxAt 18 77) (cachedGrid 18 77) base18_77 = true ∧
    basicTree 18 77 base18_77 = true := by
  have h : (initialOK (boxAt 18 77) (cachedGrid 18 77) base18_77 &&
      basicTree 18 77 base18_77) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_77 : Prepared 18 77 := Or.inr ⟨base18_77,init18_77⟩
def base18_78 : Nat := baseWord 18 78
theorem init18_78 : initialOK (boxAt 18 78) (cachedGrid 18 78) base18_78 = true ∧
    basicTree 18 78 base18_78 = true := by
  have h : (initialOK (boxAt 18 78) (cachedGrid 18 78) base18_78 &&
      basicTree 18 78 base18_78) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_78 : Prepared 18 78 := Or.inr ⟨base18_78,init18_78⟩
def base18_79 : Nat := baseWord 18 79
theorem init18_79 : initialOK (boxAt 18 79) (cachedGrid 18 79) base18_79 = true ∧
    basicTree 18 79 base18_79 = true := by
  have h : (initialOK (boxAt 18 79) (cachedGrid 18 79) base18_79 &&
      basicTree 18 79 base18_79) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_79 : Prepared 18 79 := Or.inr ⟨base18_79,init18_79⟩

end Stage8Universal.D512
