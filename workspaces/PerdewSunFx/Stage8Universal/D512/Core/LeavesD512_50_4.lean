import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base50_64 : Nat := baseWord 50 64
theorem init50_64 : initialOK (boxAt 50 64) (cachedGrid 50 64) base50_64 = true ∧
    basicTree 50 64 base50_64 = true := by
  have h : (initialOK (boxAt 50 64) (cachedGrid 50 64) base50_64 &&
      basicTree 50 64 base50_64) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_64 : Prepared 50 64 := Or.inr ⟨base50_64,init50_64⟩
def base50_65 : Nat := baseWord 50 65
theorem init50_65 : initialOK (boxAt 50 65) (cachedGrid 50 65) base50_65 = true ∧
    basicTree 50 65 base50_65 = true := by
  have h : (initialOK (boxAt 50 65) (cachedGrid 50 65) base50_65 &&
      basicTree 50 65 base50_65) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_65 : Prepared 50 65 := Or.inr ⟨base50_65,init50_65⟩
def base50_66 : Nat := baseWord 50 66
theorem init50_66 : initialOK (boxAt 50 66) (cachedGrid 50 66) base50_66 = true ∧
    basicTree 50 66 base50_66 = true := by
  have h : (initialOK (boxAt 50 66) (cachedGrid 50 66) base50_66 &&
      basicTree 50 66 base50_66) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_66 : Prepared 50 66 := Or.inr ⟨base50_66,init50_66⟩
def base50_67 : Nat := baseWord 50 67
theorem init50_67 : initialOK (boxAt 50 67) (cachedGrid 50 67) base50_67 = true ∧
    basicTree 50 67 base50_67 = true := by
  have h : (initialOK (boxAt 50 67) (cachedGrid 50 67) base50_67 &&
      basicTree 50 67 base50_67) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_67 : Prepared 50 67 := Or.inr ⟨base50_67,init50_67⟩
def base50_68 : Nat := baseWord 50 68
theorem init50_68 : initialOK (boxAt 50 68) (cachedGrid 50 68) base50_68 = true ∧
    basicTree 50 68 base50_68 = true := by
  have h : (initialOK (boxAt 50 68) (cachedGrid 50 68) base50_68 &&
      basicTree 50 68 base50_68) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_68 : Prepared 50 68 := Or.inr ⟨base50_68,init50_68⟩
def base50_69 : Nat := baseWord 50 69
theorem init50_69 : initialOK (boxAt 50 69) (cachedGrid 50 69) base50_69 = true ∧
    basicTree 50 69 base50_69 = true := by
  have h : (initialOK (boxAt 50 69) (cachedGrid 50 69) base50_69 &&
      basicTree 50 69 base50_69) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_69 : Prepared 50 69 := Or.inr ⟨base50_69,init50_69⟩
def base50_70 : Nat := baseWord 50 70
theorem init50_70 : initialOK (boxAt 50 70) (cachedGrid 50 70) base50_70 = true ∧
    basicTree 50 70 base50_70 = true := by
  have h : (initialOK (boxAt 50 70) (cachedGrid 50 70) base50_70 &&
      basicTree 50 70 base50_70) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_70 : Prepared 50 70 := Or.inr ⟨base50_70,init50_70⟩
def base50_71 : Nat := baseWord 50 71
theorem init50_71 : initialOK (boxAt 50 71) (cachedGrid 50 71) base50_71 = true ∧
    basicTree 50 71 base50_71 = true := by
  have h : (initialOK (boxAt 50 71) (cachedGrid 50 71) base50_71 &&
      basicTree 50 71 base50_71) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_71 : Prepared 50 71 := Or.inr ⟨base50_71,init50_71⟩
def base50_72 : Nat := baseWord 50 72
theorem init50_72 : initialOK (boxAt 50 72) (cachedGrid 50 72) base50_72 = true ∧
    basicTree 50 72 base50_72 = true := by
  have h : (initialOK (boxAt 50 72) (cachedGrid 50 72) base50_72 &&
      basicTree 50 72 base50_72) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_72 : Prepared 50 72 := Or.inr ⟨base50_72,init50_72⟩
def base50_73 : Nat := baseWord 50 73
theorem init50_73 : initialOK (boxAt 50 73) (cachedGrid 50 73) base50_73 = true ∧
    basicTree 50 73 base50_73 = true := by
  have h : (initialOK (boxAt 50 73) (cachedGrid 50 73) base50_73 &&
      basicTree 50 73 base50_73) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_73 : Prepared 50 73 := Or.inr ⟨base50_73,init50_73⟩
def base50_74 : Nat := baseWord 50 74
theorem init50_74 : initialOK (boxAt 50 74) (cachedGrid 50 74) base50_74 = true ∧
    basicTree 50 74 base50_74 = true := by
  have h : (initialOK (boxAt 50 74) (cachedGrid 50 74) base50_74 &&
      basicTree 50 74 base50_74) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_74 : Prepared 50 74 := Or.inr ⟨base50_74,init50_74⟩
def base50_75 : Nat := baseWord 50 75
theorem init50_75 : initialOK (boxAt 50 75) (cachedGrid 50 75) base50_75 = true ∧
    basicTree 50 75 base50_75 = true := by
  have h : (initialOK (boxAt 50 75) (cachedGrid 50 75) base50_75 &&
      basicTree 50 75 base50_75) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_75 : Prepared 50 75 := Or.inr ⟨base50_75,init50_75⟩
def base50_76 : Nat := baseWord 50 76
theorem init50_76 : initialOK (boxAt 50 76) (cachedGrid 50 76) base50_76 = true ∧
    basicTree 50 76 base50_76 = true := by
  have h : (initialOK (boxAt 50 76) (cachedGrid 50 76) base50_76 &&
      basicTree 50 76 base50_76) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_76 : Prepared 50 76 := Or.inr ⟨base50_76,init50_76⟩
def base50_77 : Nat := baseWord 50 77
theorem init50_77 : initialOK (boxAt 50 77) (cachedGrid 50 77) base50_77 = true ∧
    basicTree 50 77 base50_77 = true := by
  have h : (initialOK (boxAt 50 77) (cachedGrid 50 77) base50_77 &&
      basicTree 50 77 base50_77) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_77 : Prepared 50 77 := Or.inr ⟨base50_77,init50_77⟩
def base50_78 : Nat := baseWord 50 78
theorem init50_78 : initialOK (boxAt 50 78) (cachedGrid 50 78) base50_78 = true ∧
    basicTree 50 78 base50_78 = true := by
  have h : (initialOK (boxAt 50 78) (cachedGrid 50 78) base50_78 &&
      basicTree 50 78 base50_78) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_78 : Prepared 50 78 := Or.inr ⟨base50_78,init50_78⟩
def base50_79 : Nat := baseWord 50 79
theorem init50_79 : initialOK (boxAt 50 79) (cachedGrid 50 79) base50_79 = true ∧
    basicTree 50 79 base50_79 = true := by
  have h : (initialOK (boxAt 50 79) (cachedGrid 50 79) base50_79 &&
      basicTree 50 79 base50_79) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_79 : Prepared 50 79 := Or.inr ⟨base50_79,init50_79⟩

end Stage8Universal.D512
