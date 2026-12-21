import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base24_64 : Nat := baseWord 24 64
theorem init24_64 : initialOK (boxAt 24 64) (cachedGrid 24 64) base24_64 = true ∧
    basicTree 24 64 base24_64 = true := by
  have h : (initialOK (boxAt 24 64) (cachedGrid 24 64) base24_64 &&
      basicTree 24 64 base24_64) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_64 : Prepared 24 64 := Or.inr ⟨base24_64,init24_64⟩
def base24_65 : Nat := baseWord 24 65
theorem init24_65 : initialOK (boxAt 24 65) (cachedGrid 24 65) base24_65 = true ∧
    basicTree 24 65 base24_65 = true := by
  have h : (initialOK (boxAt 24 65) (cachedGrid 24 65) base24_65 &&
      basicTree 24 65 base24_65) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_65 : Prepared 24 65 := Or.inr ⟨base24_65,init24_65⟩
def base24_66 : Nat := baseWord 24 66
theorem init24_66 : initialOK (boxAt 24 66) (cachedGrid 24 66) base24_66 = true ∧
    basicTree 24 66 base24_66 = true := by
  have h : (initialOK (boxAt 24 66) (cachedGrid 24 66) base24_66 &&
      basicTree 24 66 base24_66) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_66 : Prepared 24 66 := Or.inr ⟨base24_66,init24_66⟩
def base24_67 : Nat := baseWord 24 67
theorem init24_67 : initialOK (boxAt 24 67) (cachedGrid 24 67) base24_67 = true ∧
    basicTree 24 67 base24_67 = true := by
  have h : (initialOK (boxAt 24 67) (cachedGrid 24 67) base24_67 &&
      basicTree 24 67 base24_67) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_67 : Prepared 24 67 := Or.inr ⟨base24_67,init24_67⟩
def base24_68 : Nat := baseWord 24 68
theorem init24_68 : initialOK (boxAt 24 68) (cachedGrid 24 68) base24_68 = true ∧
    basicTree 24 68 base24_68 = true := by
  have h : (initialOK (boxAt 24 68) (cachedGrid 24 68) base24_68 &&
      basicTree 24 68 base24_68) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_68 : Prepared 24 68 := Or.inr ⟨base24_68,init24_68⟩
def base24_69 : Nat := baseWord 24 69
theorem init24_69 : initialOK (boxAt 24 69) (cachedGrid 24 69) base24_69 = true ∧
    basicTree 24 69 base24_69 = true := by
  have h : (initialOK (boxAt 24 69) (cachedGrid 24 69) base24_69 &&
      basicTree 24 69 base24_69) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_69 : Prepared 24 69 := Or.inr ⟨base24_69,init24_69⟩
def base24_70 : Nat := baseWord 24 70
theorem init24_70 : initialOK (boxAt 24 70) (cachedGrid 24 70) base24_70 = true ∧
    basicTree 24 70 base24_70 = true := by
  have h : (initialOK (boxAt 24 70) (cachedGrid 24 70) base24_70 &&
      basicTree 24 70 base24_70) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_70 : Prepared 24 70 := Or.inr ⟨base24_70,init24_70⟩
def base24_71 : Nat := baseWord 24 71
theorem init24_71 : initialOK (boxAt 24 71) (cachedGrid 24 71) base24_71 = true ∧
    basicTree 24 71 base24_71 = true := by
  have h : (initialOK (boxAt 24 71) (cachedGrid 24 71) base24_71 &&
      basicTree 24 71 base24_71) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_71 : Prepared 24 71 := Or.inr ⟨base24_71,init24_71⟩
def base24_72 : Nat := baseWord 24 72
theorem init24_72 : initialOK (boxAt 24 72) (cachedGrid 24 72) base24_72 = true ∧
    basicTree 24 72 base24_72 = true := by
  have h : (initialOK (boxAt 24 72) (cachedGrid 24 72) base24_72 &&
      basicTree 24 72 base24_72) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_72 : Prepared 24 72 := Or.inr ⟨base24_72,init24_72⟩
def base24_73 : Nat := baseWord 24 73
theorem init24_73 : initialOK (boxAt 24 73) (cachedGrid 24 73) base24_73 = true ∧
    basicTree 24 73 base24_73 = true := by
  have h : (initialOK (boxAt 24 73) (cachedGrid 24 73) base24_73 &&
      basicTree 24 73 base24_73) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_73 : Prepared 24 73 := Or.inr ⟨base24_73,init24_73⟩
def base24_74 : Nat := baseWord 24 74
theorem init24_74 : initialOK (boxAt 24 74) (cachedGrid 24 74) base24_74 = true ∧
    basicTree 24 74 base24_74 = true := by
  have h : (initialOK (boxAt 24 74) (cachedGrid 24 74) base24_74 &&
      basicTree 24 74 base24_74) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_74 : Prepared 24 74 := Or.inr ⟨base24_74,init24_74⟩
def base24_75 : Nat := baseWord 24 75
theorem init24_75 : initialOK (boxAt 24 75) (cachedGrid 24 75) base24_75 = true ∧
    basicTree 24 75 base24_75 = true := by
  have h : (initialOK (boxAt 24 75) (cachedGrid 24 75) base24_75 &&
      basicTree 24 75 base24_75) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_75 : Prepared 24 75 := Or.inr ⟨base24_75,init24_75⟩
def base24_76 : Nat := baseWord 24 76
theorem init24_76 : initialOK (boxAt 24 76) (cachedGrid 24 76) base24_76 = true ∧
    basicTree 24 76 base24_76 = true := by
  have h : (initialOK (boxAt 24 76) (cachedGrid 24 76) base24_76 &&
      basicTree 24 76 base24_76) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_76 : Prepared 24 76 := Or.inr ⟨base24_76,init24_76⟩
def base24_77 : Nat := baseWord 24 77
theorem init24_77 : initialOK (boxAt 24 77) (cachedGrid 24 77) base24_77 = true ∧
    basicTree 24 77 base24_77 = true := by
  have h : (initialOK (boxAt 24 77) (cachedGrid 24 77) base24_77 &&
      basicTree 24 77 base24_77) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_77 : Prepared 24 77 := Or.inr ⟨base24_77,init24_77⟩
def base24_78 : Nat := baseWord 24 78
theorem init24_78 : initialOK (boxAt 24 78) (cachedGrid 24 78) base24_78 = true ∧
    basicTree 24 78 base24_78 = true := by
  have h : (initialOK (boxAt 24 78) (cachedGrid 24 78) base24_78 &&
      basicTree 24 78 base24_78) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_78 : Prepared 24 78 := Or.inr ⟨base24_78,init24_78⟩
def base24_79 : Nat := baseWord 24 79
theorem init24_79 : initialOK (boxAt 24 79) (cachedGrid 24 79) base24_79 = true ∧
    basicTree 24 79 base24_79 = true := by
  have h : (initialOK (boxAt 24 79) (cachedGrid 24 79) base24_79 &&
      basicTree 24 79 base24_79) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_79 : Prepared 24 79 := Or.inr ⟨base24_79,init24_79⟩

end Stage8Universal.D512
