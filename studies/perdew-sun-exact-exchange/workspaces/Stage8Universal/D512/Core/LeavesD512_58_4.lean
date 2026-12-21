import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base58_64 : Nat := baseWord 58 64
theorem init58_64 : initialOK (boxAt 58 64) (cachedGrid 58 64) base58_64 = true ∧
    basicTree 58 64 base58_64 = true := by
  have h : (initialOK (boxAt 58 64) (cachedGrid 58 64) base58_64 &&
      basicTree 58 64 base58_64) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_64 : Prepared 58 64 := Or.inr ⟨base58_64,init58_64⟩
def base58_65 : Nat := baseWord 58 65
theorem init58_65 : initialOK (boxAt 58 65) (cachedGrid 58 65) base58_65 = true ∧
    basicTree 58 65 base58_65 = true := by
  have h : (initialOK (boxAt 58 65) (cachedGrid 58 65) base58_65 &&
      basicTree 58 65 base58_65) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_65 : Prepared 58 65 := Or.inr ⟨base58_65,init58_65⟩
def base58_66 : Nat := baseWord 58 66
theorem init58_66 : initialOK (boxAt 58 66) (cachedGrid 58 66) base58_66 = true ∧
    basicTree 58 66 base58_66 = true := by
  have h : (initialOK (boxAt 58 66) (cachedGrid 58 66) base58_66 &&
      basicTree 58 66 base58_66) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_66 : Prepared 58 66 := Or.inr ⟨base58_66,init58_66⟩
def base58_67 : Nat := baseWord 58 67
theorem init58_67 : initialOK (boxAt 58 67) (cachedGrid 58 67) base58_67 = true ∧
    basicTree 58 67 base58_67 = true := by
  have h : (initialOK (boxAt 58 67) (cachedGrid 58 67) base58_67 &&
      basicTree 58 67 base58_67) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_67 : Prepared 58 67 := Or.inr ⟨base58_67,init58_67⟩
def base58_68 : Nat := baseWord 58 68
theorem init58_68 : initialOK (boxAt 58 68) (cachedGrid 58 68) base58_68 = true ∧
    basicTree 58 68 base58_68 = true := by
  have h : (initialOK (boxAt 58 68) (cachedGrid 58 68) base58_68 &&
      basicTree 58 68 base58_68) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_68 : Prepared 58 68 := Or.inr ⟨base58_68,init58_68⟩
def base58_69 : Nat := baseWord 58 69
theorem init58_69 : initialOK (boxAt 58 69) (cachedGrid 58 69) base58_69 = true ∧
    basicTree 58 69 base58_69 = true := by
  have h : (initialOK (boxAt 58 69) (cachedGrid 58 69) base58_69 &&
      basicTree 58 69 base58_69) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_69 : Prepared 58 69 := Or.inr ⟨base58_69,init58_69⟩
def base58_70 : Nat := baseWord 58 70
theorem init58_70 : initialOK (boxAt 58 70) (cachedGrid 58 70) base58_70 = true ∧
    basicTree 58 70 base58_70 = true := by
  have h : (initialOK (boxAt 58 70) (cachedGrid 58 70) base58_70 &&
      basicTree 58 70 base58_70) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_70 : Prepared 58 70 := Or.inr ⟨base58_70,init58_70⟩
def base58_71 : Nat := baseWord 58 71
theorem init58_71 : initialOK (boxAt 58 71) (cachedGrid 58 71) base58_71 = true ∧
    basicTree 58 71 base58_71 = true := by
  have h : (initialOK (boxAt 58 71) (cachedGrid 58 71) base58_71 &&
      basicTree 58 71 base58_71) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_71 : Prepared 58 71 := Or.inr ⟨base58_71,init58_71⟩
def base58_72 : Nat := baseWord 58 72
theorem init58_72 : initialOK (boxAt 58 72) (cachedGrid 58 72) base58_72 = true ∧
    basicTree 58 72 base58_72 = true := by
  have h : (initialOK (boxAt 58 72) (cachedGrid 58 72) base58_72 &&
      basicTree 58 72 base58_72) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_72 : Prepared 58 72 := Or.inr ⟨base58_72,init58_72⟩
def base58_73 : Nat := baseWord 58 73
theorem init58_73 : initialOK (boxAt 58 73) (cachedGrid 58 73) base58_73 = true ∧
    basicTree 58 73 base58_73 = true := by
  have h : (initialOK (boxAt 58 73) (cachedGrid 58 73) base58_73 &&
      basicTree 58 73 base58_73) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_73 : Prepared 58 73 := Or.inr ⟨base58_73,init58_73⟩
def base58_74 : Nat := baseWord 58 74
theorem init58_74 : initialOK (boxAt 58 74) (cachedGrid 58 74) base58_74 = true ∧
    basicTree 58 74 base58_74 = true := by
  have h : (initialOK (boxAt 58 74) (cachedGrid 58 74) base58_74 &&
      basicTree 58 74 base58_74) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_74 : Prepared 58 74 := Or.inr ⟨base58_74,init58_74⟩
def base58_75 : Nat := baseWord 58 75
theorem init58_75 : initialOK (boxAt 58 75) (cachedGrid 58 75) base58_75 = true ∧
    basicTree 58 75 base58_75 = true := by
  have h : (initialOK (boxAt 58 75) (cachedGrid 58 75) base58_75 &&
      basicTree 58 75 base58_75) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_75 : Prepared 58 75 := Or.inr ⟨base58_75,init58_75⟩
def base58_76 : Nat := baseWord 58 76
theorem init58_76 : initialOK (boxAt 58 76) (cachedGrid 58 76) base58_76 = true ∧
    basicTree 58 76 base58_76 = true := by
  have h : (initialOK (boxAt 58 76) (cachedGrid 58 76) base58_76 &&
      basicTree 58 76 base58_76) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_76 : Prepared 58 76 := Or.inr ⟨base58_76,init58_76⟩
def base58_77 : Nat := baseWord 58 77
theorem init58_77 : initialOK (boxAt 58 77) (cachedGrid 58 77) base58_77 = true ∧
    basicTree 58 77 base58_77 = true := by
  have h : (initialOK (boxAt 58 77) (cachedGrid 58 77) base58_77 &&
      basicTree 58 77 base58_77) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_77 : Prepared 58 77 := Or.inr ⟨base58_77,init58_77⟩
def base58_78 : Nat := baseWord 58 78
theorem init58_78 : initialOK (boxAt 58 78) (cachedGrid 58 78) base58_78 = true ∧
    basicTree 58 78 base58_78 = true := by
  have h : (initialOK (boxAt 58 78) (cachedGrid 58 78) base58_78 &&
      basicTree 58 78 base58_78) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_78 : Prepared 58 78 := Or.inr ⟨base58_78,init58_78⟩
def base58_79 : Nat := baseWord 58 79
theorem init58_79 : initialOK (boxAt 58 79) (cachedGrid 58 79) base58_79 = true ∧
    basicTree 58 79 base58_79 = true := by
  have h : (initialOK (boxAt 58 79) (cachedGrid 58 79) base58_79 &&
      basicTree 58 79 base58_79) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_79 : Prepared 58 79 := Or.inr ⟨base58_79,init58_79⟩

end Stage8Universal.D512
