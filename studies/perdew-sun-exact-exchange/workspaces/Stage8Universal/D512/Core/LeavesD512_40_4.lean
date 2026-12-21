import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base40_64 : Nat := baseWord 40 64
theorem init40_64 : initialOK (boxAt 40 64) (cachedGrid 40 64) base40_64 = true ∧
    basicTree 40 64 base40_64 = true := by
  have h : (initialOK (boxAt 40 64) (cachedGrid 40 64) base40_64 &&
      basicTree 40 64 base40_64) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_64 : Prepared 40 64 := Or.inr ⟨base40_64,init40_64⟩
def base40_65 : Nat := baseWord 40 65
theorem init40_65 : initialOK (boxAt 40 65) (cachedGrid 40 65) base40_65 = true ∧
    basicTree 40 65 base40_65 = true := by
  have h : (initialOK (boxAt 40 65) (cachedGrid 40 65) base40_65 &&
      basicTree 40 65 base40_65) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_65 : Prepared 40 65 := Or.inr ⟨base40_65,init40_65⟩
def base40_66 : Nat := baseWord 40 66
theorem init40_66 : initialOK (boxAt 40 66) (cachedGrid 40 66) base40_66 = true ∧
    basicTree 40 66 base40_66 = true := by
  have h : (initialOK (boxAt 40 66) (cachedGrid 40 66) base40_66 &&
      basicTree 40 66 base40_66) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_66 : Prepared 40 66 := Or.inr ⟨base40_66,init40_66⟩
def base40_67 : Nat := baseWord 40 67
theorem init40_67 : initialOK (boxAt 40 67) (cachedGrid 40 67) base40_67 = true ∧
    basicTree 40 67 base40_67 = true := by
  have h : (initialOK (boxAt 40 67) (cachedGrid 40 67) base40_67 &&
      basicTree 40 67 base40_67) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_67 : Prepared 40 67 := Or.inr ⟨base40_67,init40_67⟩
def base40_68 : Nat := baseWord 40 68
theorem init40_68 : initialOK (boxAt 40 68) (cachedGrid 40 68) base40_68 = true ∧
    basicTree 40 68 base40_68 = true := by
  have h : (initialOK (boxAt 40 68) (cachedGrid 40 68) base40_68 &&
      basicTree 40 68 base40_68) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_68 : Prepared 40 68 := Or.inr ⟨base40_68,init40_68⟩
def base40_69 : Nat := baseWord 40 69
theorem init40_69 : initialOK (boxAt 40 69) (cachedGrid 40 69) base40_69 = true ∧
    basicTree 40 69 base40_69 = true := by
  have h : (initialOK (boxAt 40 69) (cachedGrid 40 69) base40_69 &&
      basicTree 40 69 base40_69) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_69 : Prepared 40 69 := Or.inr ⟨base40_69,init40_69⟩
def base40_70 : Nat := baseWord 40 70
theorem init40_70 : initialOK (boxAt 40 70) (cachedGrid 40 70) base40_70 = true ∧
    basicTree 40 70 base40_70 = true := by
  have h : (initialOK (boxAt 40 70) (cachedGrid 40 70) base40_70 &&
      basicTree 40 70 base40_70) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_70 : Prepared 40 70 := Or.inr ⟨base40_70,init40_70⟩
def base40_71 : Nat := baseWord 40 71
theorem init40_71 : initialOK (boxAt 40 71) (cachedGrid 40 71) base40_71 = true ∧
    basicTree 40 71 base40_71 = true := by
  have h : (initialOK (boxAt 40 71) (cachedGrid 40 71) base40_71 &&
      basicTree 40 71 base40_71) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_71 : Prepared 40 71 := Or.inr ⟨base40_71,init40_71⟩
def base40_72 : Nat := baseWord 40 72
theorem init40_72 : initialOK (boxAt 40 72) (cachedGrid 40 72) base40_72 = true ∧
    basicTree 40 72 base40_72 = true := by
  have h : (initialOK (boxAt 40 72) (cachedGrid 40 72) base40_72 &&
      basicTree 40 72 base40_72) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_72 : Prepared 40 72 := Or.inr ⟨base40_72,init40_72⟩
def base40_73 : Nat := baseWord 40 73
theorem init40_73 : initialOK (boxAt 40 73) (cachedGrid 40 73) base40_73 = true ∧
    basicTree 40 73 base40_73 = true := by
  have h : (initialOK (boxAt 40 73) (cachedGrid 40 73) base40_73 &&
      basicTree 40 73 base40_73) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_73 : Prepared 40 73 := Or.inr ⟨base40_73,init40_73⟩
def base40_74 : Nat := baseWord 40 74
theorem init40_74 : initialOK (boxAt 40 74) (cachedGrid 40 74) base40_74 = true ∧
    basicTree 40 74 base40_74 = true := by
  have h : (initialOK (boxAt 40 74) (cachedGrid 40 74) base40_74 &&
      basicTree 40 74 base40_74) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_74 : Prepared 40 74 := Or.inr ⟨base40_74,init40_74⟩
def base40_75 : Nat := baseWord 40 75
theorem init40_75 : initialOK (boxAt 40 75) (cachedGrid 40 75) base40_75 = true ∧
    basicTree 40 75 base40_75 = true := by
  have h : (initialOK (boxAt 40 75) (cachedGrid 40 75) base40_75 &&
      basicTree 40 75 base40_75) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_75 : Prepared 40 75 := Or.inr ⟨base40_75,init40_75⟩
def base40_76 : Nat := baseWord 40 76
theorem init40_76 : initialOK (boxAt 40 76) (cachedGrid 40 76) base40_76 = true ∧
    basicTree 40 76 base40_76 = true := by
  have h : (initialOK (boxAt 40 76) (cachedGrid 40 76) base40_76 &&
      basicTree 40 76 base40_76) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_76 : Prepared 40 76 := Or.inr ⟨base40_76,init40_76⟩
def base40_77 : Nat := baseWord 40 77
theorem init40_77 : initialOK (boxAt 40 77) (cachedGrid 40 77) base40_77 = true ∧
    basicTree 40 77 base40_77 = true := by
  have h : (initialOK (boxAt 40 77) (cachedGrid 40 77) base40_77 &&
      basicTree 40 77 base40_77) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_77 : Prepared 40 77 := Or.inr ⟨base40_77,init40_77⟩
def base40_78 : Nat := baseWord 40 78
theorem init40_78 : initialOK (boxAt 40 78) (cachedGrid 40 78) base40_78 = true ∧
    basicTree 40 78 base40_78 = true := by
  have h : (initialOK (boxAt 40 78) (cachedGrid 40 78) base40_78 &&
      basicTree 40 78 base40_78) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_78 : Prepared 40 78 := Or.inr ⟨base40_78,init40_78⟩
def base40_79 : Nat := baseWord 40 79
theorem init40_79 : initialOK (boxAt 40 79) (cachedGrid 40 79) base40_79 = true ∧
    basicTree 40 79 base40_79 = true := by
  have h : (initialOK (boxAt 40 79) (cachedGrid 40 79) base40_79 &&
      basicTree 40 79 base40_79) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_79 : Prepared 40 79 := Or.inr ⟨base40_79,init40_79⟩

end Stage8Universal.D512
