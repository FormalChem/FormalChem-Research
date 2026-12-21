import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base41_64 : Nat := baseWord 41 64
theorem init41_64 : initialOK (boxAt 41 64) (cachedGrid 41 64) base41_64 = true ∧
    basicTree 41 64 base41_64 = true := by
  have h : (initialOK (boxAt 41 64) (cachedGrid 41 64) base41_64 &&
      basicTree 41 64 base41_64) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_64 : Prepared 41 64 := Or.inr ⟨base41_64,init41_64⟩
def base41_65 : Nat := baseWord 41 65
theorem init41_65 : initialOK (boxAt 41 65) (cachedGrid 41 65) base41_65 = true ∧
    basicTree 41 65 base41_65 = true := by
  have h : (initialOK (boxAt 41 65) (cachedGrid 41 65) base41_65 &&
      basicTree 41 65 base41_65) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_65 : Prepared 41 65 := Or.inr ⟨base41_65,init41_65⟩
def base41_66 : Nat := baseWord 41 66
theorem init41_66 : initialOK (boxAt 41 66) (cachedGrid 41 66) base41_66 = true ∧
    basicTree 41 66 base41_66 = true := by
  have h : (initialOK (boxAt 41 66) (cachedGrid 41 66) base41_66 &&
      basicTree 41 66 base41_66) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_66 : Prepared 41 66 := Or.inr ⟨base41_66,init41_66⟩
def base41_67 : Nat := baseWord 41 67
theorem init41_67 : initialOK (boxAt 41 67) (cachedGrid 41 67) base41_67 = true ∧
    basicTree 41 67 base41_67 = true := by
  have h : (initialOK (boxAt 41 67) (cachedGrid 41 67) base41_67 &&
      basicTree 41 67 base41_67) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_67 : Prepared 41 67 := Or.inr ⟨base41_67,init41_67⟩
def base41_68 : Nat := baseWord 41 68
theorem init41_68 : initialOK (boxAt 41 68) (cachedGrid 41 68) base41_68 = true ∧
    basicTree 41 68 base41_68 = true := by
  have h : (initialOK (boxAt 41 68) (cachedGrid 41 68) base41_68 &&
      basicTree 41 68 base41_68) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_68 : Prepared 41 68 := Or.inr ⟨base41_68,init41_68⟩
def base41_69 : Nat := baseWord 41 69
theorem init41_69 : initialOK (boxAt 41 69) (cachedGrid 41 69) base41_69 = true ∧
    basicTree 41 69 base41_69 = true := by
  have h : (initialOK (boxAt 41 69) (cachedGrid 41 69) base41_69 &&
      basicTree 41 69 base41_69) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_69 : Prepared 41 69 := Or.inr ⟨base41_69,init41_69⟩
def base41_70 : Nat := baseWord 41 70
theorem init41_70 : initialOK (boxAt 41 70) (cachedGrid 41 70) base41_70 = true ∧
    basicTree 41 70 base41_70 = true := by
  have h : (initialOK (boxAt 41 70) (cachedGrid 41 70) base41_70 &&
      basicTree 41 70 base41_70) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_70 : Prepared 41 70 := Or.inr ⟨base41_70,init41_70⟩
def base41_71 : Nat := baseWord 41 71
theorem init41_71 : initialOK (boxAt 41 71) (cachedGrid 41 71) base41_71 = true ∧
    basicTree 41 71 base41_71 = true := by
  have h : (initialOK (boxAt 41 71) (cachedGrid 41 71) base41_71 &&
      basicTree 41 71 base41_71) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_71 : Prepared 41 71 := Or.inr ⟨base41_71,init41_71⟩
def base41_72 : Nat := baseWord 41 72
theorem init41_72 : initialOK (boxAt 41 72) (cachedGrid 41 72) base41_72 = true ∧
    basicTree 41 72 base41_72 = true := by
  have h : (initialOK (boxAt 41 72) (cachedGrid 41 72) base41_72 &&
      basicTree 41 72 base41_72) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_72 : Prepared 41 72 := Or.inr ⟨base41_72,init41_72⟩
def base41_73 : Nat := baseWord 41 73
theorem init41_73 : initialOK (boxAt 41 73) (cachedGrid 41 73) base41_73 = true ∧
    basicTree 41 73 base41_73 = true := by
  have h : (initialOK (boxAt 41 73) (cachedGrid 41 73) base41_73 &&
      basicTree 41 73 base41_73) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_73 : Prepared 41 73 := Or.inr ⟨base41_73,init41_73⟩
def base41_74 : Nat := baseWord 41 74
theorem init41_74 : initialOK (boxAt 41 74) (cachedGrid 41 74) base41_74 = true ∧
    basicTree 41 74 base41_74 = true := by
  have h : (initialOK (boxAt 41 74) (cachedGrid 41 74) base41_74 &&
      basicTree 41 74 base41_74) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_74 : Prepared 41 74 := Or.inr ⟨base41_74,init41_74⟩
def base41_75 : Nat := baseWord 41 75
theorem init41_75 : initialOK (boxAt 41 75) (cachedGrid 41 75) base41_75 = true ∧
    basicTree 41 75 base41_75 = true := by
  have h : (initialOK (boxAt 41 75) (cachedGrid 41 75) base41_75 &&
      basicTree 41 75 base41_75) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_75 : Prepared 41 75 := Or.inr ⟨base41_75,init41_75⟩
def base41_76 : Nat := baseWord 41 76
theorem init41_76 : initialOK (boxAt 41 76) (cachedGrid 41 76) base41_76 = true ∧
    basicTree 41 76 base41_76 = true := by
  have h : (initialOK (boxAt 41 76) (cachedGrid 41 76) base41_76 &&
      basicTree 41 76 base41_76) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_76 : Prepared 41 76 := Or.inr ⟨base41_76,init41_76⟩
def base41_77 : Nat := baseWord 41 77
theorem init41_77 : initialOK (boxAt 41 77) (cachedGrid 41 77) base41_77 = true ∧
    basicTree 41 77 base41_77 = true := by
  have h : (initialOK (boxAt 41 77) (cachedGrid 41 77) base41_77 &&
      basicTree 41 77 base41_77) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_77 : Prepared 41 77 := Or.inr ⟨base41_77,init41_77⟩
def base41_78 : Nat := baseWord 41 78
theorem init41_78 : initialOK (boxAt 41 78) (cachedGrid 41 78) base41_78 = true ∧
    basicTree 41 78 base41_78 = true := by
  have h : (initialOK (boxAt 41 78) (cachedGrid 41 78) base41_78 &&
      basicTree 41 78 base41_78) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_78 : Prepared 41 78 := Or.inr ⟨base41_78,init41_78⟩
def base41_79 : Nat := baseWord 41 79
theorem init41_79 : initialOK (boxAt 41 79) (cachedGrid 41 79) base41_79 = true ∧
    basicTree 41 79 base41_79 = true := by
  have h : (initialOK (boxAt 41 79) (cachedGrid 41 79) base41_79 &&
      basicTree 41 79 base41_79) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_79 : Prepared 41 79 := Or.inr ⟨base41_79,init41_79⟩

end Stage8Universal.D512
