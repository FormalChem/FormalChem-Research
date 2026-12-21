import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_64 : Nat := baseWord 7 64
theorem init7_64 : initialOK (boxAt 7 64) (cachedGrid 7 64) base7_64 = true ∧
    basicTree 7 64 base7_64 = true := by
  have h : (initialOK (boxAt 7 64) (cachedGrid 7 64) base7_64 &&
      basicTree 7 64 base7_64) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_64 : Prepared 7 64 := Or.inr ⟨base7_64,init7_64⟩
def base7_65 : Nat := baseWord 7 65
theorem init7_65 : initialOK (boxAt 7 65) (cachedGrid 7 65) base7_65 = true ∧
    basicTree 7 65 base7_65 = true := by
  have h : (initialOK (boxAt 7 65) (cachedGrid 7 65) base7_65 &&
      basicTree 7 65 base7_65) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_65 : Prepared 7 65 := Or.inr ⟨base7_65,init7_65⟩
def base7_66 : Nat := baseWord 7 66
theorem init7_66 : initialOK (boxAt 7 66) (cachedGrid 7 66) base7_66 = true ∧
    basicTree 7 66 base7_66 = true := by
  have h : (initialOK (boxAt 7 66) (cachedGrid 7 66) base7_66 &&
      basicTree 7 66 base7_66) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_66 : Prepared 7 66 := Or.inr ⟨base7_66,init7_66⟩
def base7_67 : Nat := baseWord 7 67
theorem init7_67 : initialOK (boxAt 7 67) (cachedGrid 7 67) base7_67 = true ∧
    basicTree 7 67 base7_67 = true := by
  have h : (initialOK (boxAt 7 67) (cachedGrid 7 67) base7_67 &&
      basicTree 7 67 base7_67) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_67 : Prepared 7 67 := Or.inr ⟨base7_67,init7_67⟩
def base7_68 : Nat := baseWord 7 68
theorem init7_68 : initialOK (boxAt 7 68) (cachedGrid 7 68) base7_68 = true ∧
    basicTree 7 68 base7_68 = true := by
  have h : (initialOK (boxAt 7 68) (cachedGrid 7 68) base7_68 &&
      basicTree 7 68 base7_68) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_68 : Prepared 7 68 := Or.inr ⟨base7_68,init7_68⟩
def base7_69 : Nat := baseWord 7 69
theorem init7_69 : initialOK (boxAt 7 69) (cachedGrid 7 69) base7_69 = true ∧
    basicTree 7 69 base7_69 = true := by
  have h : (initialOK (boxAt 7 69) (cachedGrid 7 69) base7_69 &&
      basicTree 7 69 base7_69) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_69 : Prepared 7 69 := Or.inr ⟨base7_69,init7_69⟩
def base7_70 : Nat := baseWord 7 70
theorem init7_70 : initialOK (boxAt 7 70) (cachedGrid 7 70) base7_70 = true ∧
    basicTree 7 70 base7_70 = true := by
  have h : (initialOK (boxAt 7 70) (cachedGrid 7 70) base7_70 &&
      basicTree 7 70 base7_70) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_70 : Prepared 7 70 := Or.inr ⟨base7_70,init7_70⟩
def base7_71 : Nat := baseWord 7 71
theorem init7_71 : initialOK (boxAt 7 71) (cachedGrid 7 71) base7_71 = true ∧
    basicTree 7 71 base7_71 = true := by
  have h : (initialOK (boxAt 7 71) (cachedGrid 7 71) base7_71 &&
      basicTree 7 71 base7_71) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_71 : Prepared 7 71 := Or.inr ⟨base7_71,init7_71⟩
def base7_72 : Nat := baseWord 7 72
theorem init7_72 : initialOK (boxAt 7 72) (cachedGrid 7 72) base7_72 = true ∧
    basicTree 7 72 base7_72 = true := by
  have h : (initialOK (boxAt 7 72) (cachedGrid 7 72) base7_72 &&
      basicTree 7 72 base7_72) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_72 : Prepared 7 72 := Or.inr ⟨base7_72,init7_72⟩
def base7_73 : Nat := baseWord 7 73
theorem init7_73 : initialOK (boxAt 7 73) (cachedGrid 7 73) base7_73 = true ∧
    basicTree 7 73 base7_73 = true := by
  have h : (initialOK (boxAt 7 73) (cachedGrid 7 73) base7_73 &&
      basicTree 7 73 base7_73) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_73 : Prepared 7 73 := Or.inr ⟨base7_73,init7_73⟩
def base7_74 : Nat := baseWord 7 74
theorem init7_74 : initialOK (boxAt 7 74) (cachedGrid 7 74) base7_74 = true ∧
    basicTree 7 74 base7_74 = true := by
  have h : (initialOK (boxAt 7 74) (cachedGrid 7 74) base7_74 &&
      basicTree 7 74 base7_74) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_74 : Prepared 7 74 := Or.inr ⟨base7_74,init7_74⟩
def base7_75 : Nat := baseWord 7 75
theorem init7_75 : initialOK (boxAt 7 75) (cachedGrid 7 75) base7_75 = true ∧
    basicTree 7 75 base7_75 = true := by
  have h : (initialOK (boxAt 7 75) (cachedGrid 7 75) base7_75 &&
      basicTree 7 75 base7_75) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_75 : Prepared 7 75 := Or.inr ⟨base7_75,init7_75⟩
def base7_76 : Nat := baseWord 7 76
theorem init7_76 : initialOK (boxAt 7 76) (cachedGrid 7 76) base7_76 = true ∧
    basicTree 7 76 base7_76 = true := by
  have h : (initialOK (boxAt 7 76) (cachedGrid 7 76) base7_76 &&
      basicTree 7 76 base7_76) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_76 : Prepared 7 76 := Or.inr ⟨base7_76,init7_76⟩
def base7_77 : Nat := baseWord 7 77
theorem init7_77 : initialOK (boxAt 7 77) (cachedGrid 7 77) base7_77 = true ∧
    basicTree 7 77 base7_77 = true := by
  have h : (initialOK (boxAt 7 77) (cachedGrid 7 77) base7_77 &&
      basicTree 7 77 base7_77) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_77 : Prepared 7 77 := Or.inr ⟨base7_77,init7_77⟩
def base7_78 : Nat := baseWord 7 78
theorem init7_78 : initialOK (boxAt 7 78) (cachedGrid 7 78) base7_78 = true ∧
    basicTree 7 78 base7_78 = true := by
  have h : (initialOK (boxAt 7 78) (cachedGrid 7 78) base7_78 &&
      basicTree 7 78 base7_78) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_78 : Prepared 7 78 := Or.inr ⟨base7_78,init7_78⟩
def base7_79 : Nat := baseWord 7 79
theorem init7_79 : initialOK (boxAt 7 79) (cachedGrid 7 79) base7_79 = true ∧
    basicTree 7 79 base7_79 = true := by
  have h : (initialOK (boxAt 7 79) (cachedGrid 7 79) base7_79 &&
      basicTree 7 79 base7_79) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_79 : Prepared 7 79 := Or.inr ⟨base7_79,init7_79⟩

end Stage8Universal.D512
