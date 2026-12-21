import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base27_64 : Nat := baseWord 27 64
theorem init27_64 : initialOK (boxAt 27 64) (cachedGrid 27 64) base27_64 = true ∧
    basicTree 27 64 base27_64 = true := by
  have h : (initialOK (boxAt 27 64) (cachedGrid 27 64) base27_64 &&
      basicTree 27 64 base27_64) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_64 : Prepared 27 64 := Or.inr ⟨base27_64,init27_64⟩
def base27_65 : Nat := baseWord 27 65
theorem init27_65 : initialOK (boxAt 27 65) (cachedGrid 27 65) base27_65 = true ∧
    basicTree 27 65 base27_65 = true := by
  have h : (initialOK (boxAt 27 65) (cachedGrid 27 65) base27_65 &&
      basicTree 27 65 base27_65) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_65 : Prepared 27 65 := Or.inr ⟨base27_65,init27_65⟩
def base27_66 : Nat := baseWord 27 66
theorem init27_66 : initialOK (boxAt 27 66) (cachedGrid 27 66) base27_66 = true ∧
    basicTree 27 66 base27_66 = true := by
  have h : (initialOK (boxAt 27 66) (cachedGrid 27 66) base27_66 &&
      basicTree 27 66 base27_66) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_66 : Prepared 27 66 := Or.inr ⟨base27_66,init27_66⟩
def base27_67 : Nat := baseWord 27 67
theorem init27_67 : initialOK (boxAt 27 67) (cachedGrid 27 67) base27_67 = true ∧
    basicTree 27 67 base27_67 = true := by
  have h : (initialOK (boxAt 27 67) (cachedGrid 27 67) base27_67 &&
      basicTree 27 67 base27_67) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_67 : Prepared 27 67 := Or.inr ⟨base27_67,init27_67⟩
def base27_68 : Nat := baseWord 27 68
theorem init27_68 : initialOK (boxAt 27 68) (cachedGrid 27 68) base27_68 = true ∧
    basicTree 27 68 base27_68 = true := by
  have h : (initialOK (boxAt 27 68) (cachedGrid 27 68) base27_68 &&
      basicTree 27 68 base27_68) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_68 : Prepared 27 68 := Or.inr ⟨base27_68,init27_68⟩
def base27_69 : Nat := baseWord 27 69
theorem init27_69 : initialOK (boxAt 27 69) (cachedGrid 27 69) base27_69 = true ∧
    basicTree 27 69 base27_69 = true := by
  have h : (initialOK (boxAt 27 69) (cachedGrid 27 69) base27_69 &&
      basicTree 27 69 base27_69) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_69 : Prepared 27 69 := Or.inr ⟨base27_69,init27_69⟩
def base27_70 : Nat := baseWord 27 70
theorem init27_70 : initialOK (boxAt 27 70) (cachedGrid 27 70) base27_70 = true ∧
    basicTree 27 70 base27_70 = true := by
  have h : (initialOK (boxAt 27 70) (cachedGrid 27 70) base27_70 &&
      basicTree 27 70 base27_70) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_70 : Prepared 27 70 := Or.inr ⟨base27_70,init27_70⟩
def base27_71 : Nat := baseWord 27 71
theorem init27_71 : initialOK (boxAt 27 71) (cachedGrid 27 71) base27_71 = true ∧
    basicTree 27 71 base27_71 = true := by
  have h : (initialOK (boxAt 27 71) (cachedGrid 27 71) base27_71 &&
      basicTree 27 71 base27_71) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_71 : Prepared 27 71 := Or.inr ⟨base27_71,init27_71⟩
def base27_72 : Nat := baseWord 27 72
theorem init27_72 : initialOK (boxAt 27 72) (cachedGrid 27 72) base27_72 = true ∧
    basicTree 27 72 base27_72 = true := by
  have h : (initialOK (boxAt 27 72) (cachedGrid 27 72) base27_72 &&
      basicTree 27 72 base27_72) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_72 : Prepared 27 72 := Or.inr ⟨base27_72,init27_72⟩
def base27_73 : Nat := baseWord 27 73
theorem init27_73 : initialOK (boxAt 27 73) (cachedGrid 27 73) base27_73 = true ∧
    basicTree 27 73 base27_73 = true := by
  have h : (initialOK (boxAt 27 73) (cachedGrid 27 73) base27_73 &&
      basicTree 27 73 base27_73) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_73 : Prepared 27 73 := Or.inr ⟨base27_73,init27_73⟩
def base27_74 : Nat := baseWord 27 74
theorem init27_74 : initialOK (boxAt 27 74) (cachedGrid 27 74) base27_74 = true ∧
    basicTree 27 74 base27_74 = true := by
  have h : (initialOK (boxAt 27 74) (cachedGrid 27 74) base27_74 &&
      basicTree 27 74 base27_74) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_74 : Prepared 27 74 := Or.inr ⟨base27_74,init27_74⟩
def base27_75 : Nat := baseWord 27 75
theorem init27_75 : initialOK (boxAt 27 75) (cachedGrid 27 75) base27_75 = true ∧
    basicTree 27 75 base27_75 = true := by
  have h : (initialOK (boxAt 27 75) (cachedGrid 27 75) base27_75 &&
      basicTree 27 75 base27_75) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_75 : Prepared 27 75 := Or.inr ⟨base27_75,init27_75⟩
def base27_76 : Nat := baseWord 27 76
theorem init27_76 : initialOK (boxAt 27 76) (cachedGrid 27 76) base27_76 = true ∧
    basicTree 27 76 base27_76 = true := by
  have h : (initialOK (boxAt 27 76) (cachedGrid 27 76) base27_76 &&
      basicTree 27 76 base27_76) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_76 : Prepared 27 76 := Or.inr ⟨base27_76,init27_76⟩
def base27_77 : Nat := baseWord 27 77
theorem init27_77 : initialOK (boxAt 27 77) (cachedGrid 27 77) base27_77 = true ∧
    basicTree 27 77 base27_77 = true := by
  have h : (initialOK (boxAt 27 77) (cachedGrid 27 77) base27_77 &&
      basicTree 27 77 base27_77) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_77 : Prepared 27 77 := Or.inr ⟨base27_77,init27_77⟩
def base27_78 : Nat := baseWord 27 78
theorem init27_78 : initialOK (boxAt 27 78) (cachedGrid 27 78) base27_78 = true ∧
    basicTree 27 78 base27_78 = true := by
  have h : (initialOK (boxAt 27 78) (cachedGrid 27 78) base27_78 &&
      basicTree 27 78 base27_78) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_78 : Prepared 27 78 := Or.inr ⟨base27_78,init27_78⟩
def base27_79 : Nat := baseWord 27 79
theorem init27_79 : initialOK (boxAt 27 79) (cachedGrid 27 79) base27_79 = true ∧
    basicTree 27 79 base27_79 = true := by
  have h : (initialOK (boxAt 27 79) (cachedGrid 27 79) base27_79 &&
      basicTree 27 79 base27_79) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_79 : Prepared 27 79 := Or.inr ⟨base27_79,init27_79⟩

end Stage8Universal.D512
