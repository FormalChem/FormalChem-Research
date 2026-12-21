import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base30_64 : Nat := baseWord 30 64
theorem init30_64 : initialOK (boxAt 30 64) (cachedGrid 30 64) base30_64 = true ∧
    basicTree 30 64 base30_64 = true := by
  have h : (initialOK (boxAt 30 64) (cachedGrid 30 64) base30_64 &&
      basicTree 30 64 base30_64) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_64 : Prepared 30 64 := Or.inr ⟨base30_64,init30_64⟩
def base30_65 : Nat := baseWord 30 65
theorem init30_65 : initialOK (boxAt 30 65) (cachedGrid 30 65) base30_65 = true ∧
    basicTree 30 65 base30_65 = true := by
  have h : (initialOK (boxAt 30 65) (cachedGrid 30 65) base30_65 &&
      basicTree 30 65 base30_65) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_65 : Prepared 30 65 := Or.inr ⟨base30_65,init30_65⟩
def base30_66 : Nat := baseWord 30 66
theorem init30_66 : initialOK (boxAt 30 66) (cachedGrid 30 66) base30_66 = true ∧
    basicTree 30 66 base30_66 = true := by
  have h : (initialOK (boxAt 30 66) (cachedGrid 30 66) base30_66 &&
      basicTree 30 66 base30_66) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_66 : Prepared 30 66 := Or.inr ⟨base30_66,init30_66⟩
def base30_67 : Nat := baseWord 30 67
theorem init30_67 : initialOK (boxAt 30 67) (cachedGrid 30 67) base30_67 = true ∧
    basicTree 30 67 base30_67 = true := by
  have h : (initialOK (boxAt 30 67) (cachedGrid 30 67) base30_67 &&
      basicTree 30 67 base30_67) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_67 : Prepared 30 67 := Or.inr ⟨base30_67,init30_67⟩
def base30_68 : Nat := baseWord 30 68
theorem init30_68 : initialOK (boxAt 30 68) (cachedGrid 30 68) base30_68 = true ∧
    basicTree 30 68 base30_68 = true := by
  have h : (initialOK (boxAt 30 68) (cachedGrid 30 68) base30_68 &&
      basicTree 30 68 base30_68) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_68 : Prepared 30 68 := Or.inr ⟨base30_68,init30_68⟩
def base30_69 : Nat := baseWord 30 69
theorem init30_69 : initialOK (boxAt 30 69) (cachedGrid 30 69) base30_69 = true ∧
    basicTree 30 69 base30_69 = true := by
  have h : (initialOK (boxAt 30 69) (cachedGrid 30 69) base30_69 &&
      basicTree 30 69 base30_69) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_69 : Prepared 30 69 := Or.inr ⟨base30_69,init30_69⟩
def base30_70 : Nat := baseWord 30 70
theorem init30_70 : initialOK (boxAt 30 70) (cachedGrid 30 70) base30_70 = true ∧
    basicTree 30 70 base30_70 = true := by
  have h : (initialOK (boxAt 30 70) (cachedGrid 30 70) base30_70 &&
      basicTree 30 70 base30_70) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_70 : Prepared 30 70 := Or.inr ⟨base30_70,init30_70⟩
def base30_71 : Nat := baseWord 30 71
theorem init30_71 : initialOK (boxAt 30 71) (cachedGrid 30 71) base30_71 = true ∧
    basicTree 30 71 base30_71 = true := by
  have h : (initialOK (boxAt 30 71) (cachedGrid 30 71) base30_71 &&
      basicTree 30 71 base30_71) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_71 : Prepared 30 71 := Or.inr ⟨base30_71,init30_71⟩
def base30_72 : Nat := baseWord 30 72
theorem init30_72 : initialOK (boxAt 30 72) (cachedGrid 30 72) base30_72 = true ∧
    basicTree 30 72 base30_72 = true := by
  have h : (initialOK (boxAt 30 72) (cachedGrid 30 72) base30_72 &&
      basicTree 30 72 base30_72) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_72 : Prepared 30 72 := Or.inr ⟨base30_72,init30_72⟩
def base30_73 : Nat := baseWord 30 73
theorem init30_73 : initialOK (boxAt 30 73) (cachedGrid 30 73) base30_73 = true ∧
    basicTree 30 73 base30_73 = true := by
  have h : (initialOK (boxAt 30 73) (cachedGrid 30 73) base30_73 &&
      basicTree 30 73 base30_73) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_73 : Prepared 30 73 := Or.inr ⟨base30_73,init30_73⟩
def base30_74 : Nat := baseWord 30 74
theorem init30_74 : initialOK (boxAt 30 74) (cachedGrid 30 74) base30_74 = true ∧
    basicTree 30 74 base30_74 = true := by
  have h : (initialOK (boxAt 30 74) (cachedGrid 30 74) base30_74 &&
      basicTree 30 74 base30_74) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_74 : Prepared 30 74 := Or.inr ⟨base30_74,init30_74⟩
def base30_75 : Nat := baseWord 30 75
theorem init30_75 : initialOK (boxAt 30 75) (cachedGrid 30 75) base30_75 = true ∧
    basicTree 30 75 base30_75 = true := by
  have h : (initialOK (boxAt 30 75) (cachedGrid 30 75) base30_75 &&
      basicTree 30 75 base30_75) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_75 : Prepared 30 75 := Or.inr ⟨base30_75,init30_75⟩
def base30_76 : Nat := baseWord 30 76
theorem init30_76 : initialOK (boxAt 30 76) (cachedGrid 30 76) base30_76 = true ∧
    basicTree 30 76 base30_76 = true := by
  have h : (initialOK (boxAt 30 76) (cachedGrid 30 76) base30_76 &&
      basicTree 30 76 base30_76) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_76 : Prepared 30 76 := Or.inr ⟨base30_76,init30_76⟩
def base30_77 : Nat := baseWord 30 77
theorem init30_77 : initialOK (boxAt 30 77) (cachedGrid 30 77) base30_77 = true ∧
    basicTree 30 77 base30_77 = true := by
  have h : (initialOK (boxAt 30 77) (cachedGrid 30 77) base30_77 &&
      basicTree 30 77 base30_77) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_77 : Prepared 30 77 := Or.inr ⟨base30_77,init30_77⟩
def base30_78 : Nat := baseWord 30 78
theorem init30_78 : initialOK (boxAt 30 78) (cachedGrid 30 78) base30_78 = true ∧
    basicTree 30 78 base30_78 = true := by
  have h : (initialOK (boxAt 30 78) (cachedGrid 30 78) base30_78 &&
      basicTree 30 78 base30_78) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_78 : Prepared 30 78 := Or.inr ⟨base30_78,init30_78⟩
def base30_79 : Nat := baseWord 30 79
theorem init30_79 : initialOK (boxAt 30 79) (cachedGrid 30 79) base30_79 = true ∧
    basicTree 30 79 base30_79 = true := by
  have h : (initialOK (boxAt 30 79) (cachedGrid 30 79) base30_79 &&
      basicTree 30 79 base30_79) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_79 : Prepared 30 79 := Or.inr ⟨base30_79,init30_79⟩

end Stage8Universal.D512
