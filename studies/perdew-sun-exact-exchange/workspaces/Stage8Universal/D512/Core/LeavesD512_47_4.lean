import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base47_64 : Nat := baseWord 47 64
theorem init47_64 : initialOK (boxAt 47 64) (cachedGrid 47 64) base47_64 = true ∧
    basicTree 47 64 base47_64 = true := by
  have h : (initialOK (boxAt 47 64) (cachedGrid 47 64) base47_64 &&
      basicTree 47 64 base47_64) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_64 : Prepared 47 64 := Or.inr ⟨base47_64,init47_64⟩
def base47_65 : Nat := baseWord 47 65
theorem init47_65 : initialOK (boxAt 47 65) (cachedGrid 47 65) base47_65 = true ∧
    basicTree 47 65 base47_65 = true := by
  have h : (initialOK (boxAt 47 65) (cachedGrid 47 65) base47_65 &&
      basicTree 47 65 base47_65) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_65 : Prepared 47 65 := Or.inr ⟨base47_65,init47_65⟩
def base47_66 : Nat := baseWord 47 66
theorem init47_66 : initialOK (boxAt 47 66) (cachedGrid 47 66) base47_66 = true ∧
    basicTree 47 66 base47_66 = true := by
  have h : (initialOK (boxAt 47 66) (cachedGrid 47 66) base47_66 &&
      basicTree 47 66 base47_66) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_66 : Prepared 47 66 := Or.inr ⟨base47_66,init47_66⟩
def base47_67 : Nat := baseWord 47 67
theorem init47_67 : initialOK (boxAt 47 67) (cachedGrid 47 67) base47_67 = true ∧
    basicTree 47 67 base47_67 = true := by
  have h : (initialOK (boxAt 47 67) (cachedGrid 47 67) base47_67 &&
      basicTree 47 67 base47_67) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_67 : Prepared 47 67 := Or.inr ⟨base47_67,init47_67⟩
def base47_68 : Nat := baseWord 47 68
theorem init47_68 : initialOK (boxAt 47 68) (cachedGrid 47 68) base47_68 = true ∧
    basicTree 47 68 base47_68 = true := by
  have h : (initialOK (boxAt 47 68) (cachedGrid 47 68) base47_68 &&
      basicTree 47 68 base47_68) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_68 : Prepared 47 68 := Or.inr ⟨base47_68,init47_68⟩
def base47_69 : Nat := baseWord 47 69
theorem init47_69 : initialOK (boxAt 47 69) (cachedGrid 47 69) base47_69 = true ∧
    basicTree 47 69 base47_69 = true := by
  have h : (initialOK (boxAt 47 69) (cachedGrid 47 69) base47_69 &&
      basicTree 47 69 base47_69) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_69 : Prepared 47 69 := Or.inr ⟨base47_69,init47_69⟩
def base47_70 : Nat := baseWord 47 70
theorem init47_70 : initialOK (boxAt 47 70) (cachedGrid 47 70) base47_70 = true ∧
    basicTree 47 70 base47_70 = true := by
  have h : (initialOK (boxAt 47 70) (cachedGrid 47 70) base47_70 &&
      basicTree 47 70 base47_70) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_70 : Prepared 47 70 := Or.inr ⟨base47_70,init47_70⟩
def base47_71 : Nat := baseWord 47 71
theorem init47_71 : initialOK (boxAt 47 71) (cachedGrid 47 71) base47_71 = true ∧
    basicTree 47 71 base47_71 = true := by
  have h : (initialOK (boxAt 47 71) (cachedGrid 47 71) base47_71 &&
      basicTree 47 71 base47_71) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_71 : Prepared 47 71 := Or.inr ⟨base47_71,init47_71⟩
def base47_72 : Nat := baseWord 47 72
theorem init47_72 : initialOK (boxAt 47 72) (cachedGrid 47 72) base47_72 = true ∧
    basicTree 47 72 base47_72 = true := by
  have h : (initialOK (boxAt 47 72) (cachedGrid 47 72) base47_72 &&
      basicTree 47 72 base47_72) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_72 : Prepared 47 72 := Or.inr ⟨base47_72,init47_72⟩
def base47_73 : Nat := baseWord 47 73
theorem init47_73 : initialOK (boxAt 47 73) (cachedGrid 47 73) base47_73 = true ∧
    basicTree 47 73 base47_73 = true := by
  have h : (initialOK (boxAt 47 73) (cachedGrid 47 73) base47_73 &&
      basicTree 47 73 base47_73) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_73 : Prepared 47 73 := Or.inr ⟨base47_73,init47_73⟩
def base47_74 : Nat := baseWord 47 74
theorem init47_74 : initialOK (boxAt 47 74) (cachedGrid 47 74) base47_74 = true ∧
    basicTree 47 74 base47_74 = true := by
  have h : (initialOK (boxAt 47 74) (cachedGrid 47 74) base47_74 &&
      basicTree 47 74 base47_74) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_74 : Prepared 47 74 := Or.inr ⟨base47_74,init47_74⟩
def base47_75 : Nat := baseWord 47 75
theorem init47_75 : initialOK (boxAt 47 75) (cachedGrid 47 75) base47_75 = true ∧
    basicTree 47 75 base47_75 = true := by
  have h : (initialOK (boxAt 47 75) (cachedGrid 47 75) base47_75 &&
      basicTree 47 75 base47_75) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_75 : Prepared 47 75 := Or.inr ⟨base47_75,init47_75⟩
def base47_76 : Nat := baseWord 47 76
theorem init47_76 : initialOK (boxAt 47 76) (cachedGrid 47 76) base47_76 = true ∧
    basicTree 47 76 base47_76 = true := by
  have h : (initialOK (boxAt 47 76) (cachedGrid 47 76) base47_76 &&
      basicTree 47 76 base47_76) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_76 : Prepared 47 76 := Or.inr ⟨base47_76,init47_76⟩
def base47_77 : Nat := baseWord 47 77
theorem init47_77 : initialOK (boxAt 47 77) (cachedGrid 47 77) base47_77 = true ∧
    basicTree 47 77 base47_77 = true := by
  have h : (initialOK (boxAt 47 77) (cachedGrid 47 77) base47_77 &&
      basicTree 47 77 base47_77) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_77 : Prepared 47 77 := Or.inr ⟨base47_77,init47_77⟩
def base47_78 : Nat := baseWord 47 78
theorem init47_78 : initialOK (boxAt 47 78) (cachedGrid 47 78) base47_78 = true ∧
    basicTree 47 78 base47_78 = true := by
  have h : (initialOK (boxAt 47 78) (cachedGrid 47 78) base47_78 &&
      basicTree 47 78 base47_78) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_78 : Prepared 47 78 := Or.inr ⟨base47_78,init47_78⟩
def base47_79 : Nat := baseWord 47 79
theorem init47_79 : initialOK (boxAt 47 79) (cachedGrid 47 79) base47_79 = true ∧
    basicTree 47 79 base47_79 = true := by
  have h : (initialOK (boxAt 47 79) (cachedGrid 47 79) base47_79 &&
      basicTree 47 79 base47_79) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_79 : Prepared 47 79 := Or.inr ⟨base47_79,init47_79⟩

end Stage8Universal.D512
