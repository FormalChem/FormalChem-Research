import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_64 : Nat := baseWord 23 64
theorem init23_64 : initialOK (boxAt 23 64) (cachedGrid 23 64) base23_64 = true ∧
    basicTree 23 64 base23_64 = true := by
  have h : (initialOK (boxAt 23 64) (cachedGrid 23 64) base23_64 &&
      basicTree 23 64 base23_64) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_64 : Prepared 23 64 := Or.inr ⟨base23_64,init23_64⟩
def base23_65 : Nat := baseWord 23 65
theorem init23_65 : initialOK (boxAt 23 65) (cachedGrid 23 65) base23_65 = true ∧
    basicTree 23 65 base23_65 = true := by
  have h : (initialOK (boxAt 23 65) (cachedGrid 23 65) base23_65 &&
      basicTree 23 65 base23_65) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_65 : Prepared 23 65 := Or.inr ⟨base23_65,init23_65⟩
def base23_66 : Nat := baseWord 23 66
theorem init23_66 : initialOK (boxAt 23 66) (cachedGrid 23 66) base23_66 = true ∧
    basicTree 23 66 base23_66 = true := by
  have h : (initialOK (boxAt 23 66) (cachedGrid 23 66) base23_66 &&
      basicTree 23 66 base23_66) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_66 : Prepared 23 66 := Or.inr ⟨base23_66,init23_66⟩
def base23_67 : Nat := baseWord 23 67
theorem init23_67 : initialOK (boxAt 23 67) (cachedGrid 23 67) base23_67 = true ∧
    basicTree 23 67 base23_67 = true := by
  have h : (initialOK (boxAt 23 67) (cachedGrid 23 67) base23_67 &&
      basicTree 23 67 base23_67) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_67 : Prepared 23 67 := Or.inr ⟨base23_67,init23_67⟩
def base23_68 : Nat := baseWord 23 68
theorem init23_68 : initialOK (boxAt 23 68) (cachedGrid 23 68) base23_68 = true ∧
    basicTree 23 68 base23_68 = true := by
  have h : (initialOK (boxAt 23 68) (cachedGrid 23 68) base23_68 &&
      basicTree 23 68 base23_68) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_68 : Prepared 23 68 := Or.inr ⟨base23_68,init23_68⟩
def base23_69 : Nat := baseWord 23 69
theorem init23_69 : initialOK (boxAt 23 69) (cachedGrid 23 69) base23_69 = true ∧
    basicTree 23 69 base23_69 = true := by
  have h : (initialOK (boxAt 23 69) (cachedGrid 23 69) base23_69 &&
      basicTree 23 69 base23_69) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_69 : Prepared 23 69 := Or.inr ⟨base23_69,init23_69⟩
def base23_70 : Nat := baseWord 23 70
theorem init23_70 : initialOK (boxAt 23 70) (cachedGrid 23 70) base23_70 = true ∧
    basicTree 23 70 base23_70 = true := by
  have h : (initialOK (boxAt 23 70) (cachedGrid 23 70) base23_70 &&
      basicTree 23 70 base23_70) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_70 : Prepared 23 70 := Or.inr ⟨base23_70,init23_70⟩
def base23_71 : Nat := baseWord 23 71
theorem init23_71 : initialOK (boxAt 23 71) (cachedGrid 23 71) base23_71 = true ∧
    basicTree 23 71 base23_71 = true := by
  have h : (initialOK (boxAt 23 71) (cachedGrid 23 71) base23_71 &&
      basicTree 23 71 base23_71) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_71 : Prepared 23 71 := Or.inr ⟨base23_71,init23_71⟩
def base23_72 : Nat := baseWord 23 72
theorem init23_72 : initialOK (boxAt 23 72) (cachedGrid 23 72) base23_72 = true ∧
    basicTree 23 72 base23_72 = true := by
  have h : (initialOK (boxAt 23 72) (cachedGrid 23 72) base23_72 &&
      basicTree 23 72 base23_72) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_72 : Prepared 23 72 := Or.inr ⟨base23_72,init23_72⟩
def base23_73 : Nat := baseWord 23 73
theorem init23_73 : initialOK (boxAt 23 73) (cachedGrid 23 73) base23_73 = true ∧
    basicTree 23 73 base23_73 = true := by
  have h : (initialOK (boxAt 23 73) (cachedGrid 23 73) base23_73 &&
      basicTree 23 73 base23_73) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_73 : Prepared 23 73 := Or.inr ⟨base23_73,init23_73⟩
def base23_74 : Nat := baseWord 23 74
theorem init23_74 : initialOK (boxAt 23 74) (cachedGrid 23 74) base23_74 = true ∧
    basicTree 23 74 base23_74 = true := by
  have h : (initialOK (boxAt 23 74) (cachedGrid 23 74) base23_74 &&
      basicTree 23 74 base23_74) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_74 : Prepared 23 74 := Or.inr ⟨base23_74,init23_74⟩
def base23_75 : Nat := baseWord 23 75
theorem init23_75 : initialOK (boxAt 23 75) (cachedGrid 23 75) base23_75 = true ∧
    basicTree 23 75 base23_75 = true := by
  have h : (initialOK (boxAt 23 75) (cachedGrid 23 75) base23_75 &&
      basicTree 23 75 base23_75) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_75 : Prepared 23 75 := Or.inr ⟨base23_75,init23_75⟩
def base23_76 : Nat := baseWord 23 76
theorem init23_76 : initialOK (boxAt 23 76) (cachedGrid 23 76) base23_76 = true ∧
    basicTree 23 76 base23_76 = true := by
  have h : (initialOK (boxAt 23 76) (cachedGrid 23 76) base23_76 &&
      basicTree 23 76 base23_76) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_76 : Prepared 23 76 := Or.inr ⟨base23_76,init23_76⟩
def base23_77 : Nat := baseWord 23 77
theorem init23_77 : initialOK (boxAt 23 77) (cachedGrid 23 77) base23_77 = true ∧
    basicTree 23 77 base23_77 = true := by
  have h : (initialOK (boxAt 23 77) (cachedGrid 23 77) base23_77 &&
      basicTree 23 77 base23_77) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_77 : Prepared 23 77 := Or.inr ⟨base23_77,init23_77⟩
def base23_78 : Nat := baseWord 23 78
theorem init23_78 : initialOK (boxAt 23 78) (cachedGrid 23 78) base23_78 = true ∧
    basicTree 23 78 base23_78 = true := by
  have h : (initialOK (boxAt 23 78) (cachedGrid 23 78) base23_78 &&
      basicTree 23 78 base23_78) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_78 : Prepared 23 78 := Or.inr ⟨base23_78,init23_78⟩
def base23_79 : Nat := baseWord 23 79
theorem init23_79 : initialOK (boxAt 23 79) (cachedGrid 23 79) base23_79 = true ∧
    basicTree 23 79 base23_79 = true := by
  have h : (initialOK (boxAt 23 79) (cachedGrid 23 79) base23_79 &&
      basicTree 23 79 base23_79) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_79 : Prepared 23 79 := Or.inr ⟨base23_79,init23_79⟩

end Stage8Universal.D512
