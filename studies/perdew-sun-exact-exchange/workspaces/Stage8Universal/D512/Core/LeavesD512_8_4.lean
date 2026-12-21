import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_64 : Nat := baseWord 8 64
theorem init8_64 : initialOK (boxAt 8 64) (cachedGrid 8 64) base8_64 = true ∧
    basicTree 8 64 base8_64 = true := by
  have h : (initialOK (boxAt 8 64) (cachedGrid 8 64) base8_64 &&
      basicTree 8 64 base8_64) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_64 : Prepared 8 64 := Or.inr ⟨base8_64,init8_64⟩
def base8_65 : Nat := baseWord 8 65
theorem init8_65 : initialOK (boxAt 8 65) (cachedGrid 8 65) base8_65 = true ∧
    basicTree 8 65 base8_65 = true := by
  have h : (initialOK (boxAt 8 65) (cachedGrid 8 65) base8_65 &&
      basicTree 8 65 base8_65) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_65 : Prepared 8 65 := Or.inr ⟨base8_65,init8_65⟩
def base8_66 : Nat := baseWord 8 66
theorem init8_66 : initialOK (boxAt 8 66) (cachedGrid 8 66) base8_66 = true ∧
    basicTree 8 66 base8_66 = true := by
  have h : (initialOK (boxAt 8 66) (cachedGrid 8 66) base8_66 &&
      basicTree 8 66 base8_66) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_66 : Prepared 8 66 := Or.inr ⟨base8_66,init8_66⟩
def base8_67 : Nat := baseWord 8 67
theorem init8_67 : initialOK (boxAt 8 67) (cachedGrid 8 67) base8_67 = true ∧
    basicTree 8 67 base8_67 = true := by
  have h : (initialOK (boxAt 8 67) (cachedGrid 8 67) base8_67 &&
      basicTree 8 67 base8_67) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_67 : Prepared 8 67 := Or.inr ⟨base8_67,init8_67⟩
def base8_68 : Nat := baseWord 8 68
theorem init8_68 : initialOK (boxAt 8 68) (cachedGrid 8 68) base8_68 = true ∧
    basicTree 8 68 base8_68 = true := by
  have h : (initialOK (boxAt 8 68) (cachedGrid 8 68) base8_68 &&
      basicTree 8 68 base8_68) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_68 : Prepared 8 68 := Or.inr ⟨base8_68,init8_68⟩
def base8_69 : Nat := baseWord 8 69
theorem init8_69 : initialOK (boxAt 8 69) (cachedGrid 8 69) base8_69 = true ∧
    basicTree 8 69 base8_69 = true := by
  have h : (initialOK (boxAt 8 69) (cachedGrid 8 69) base8_69 &&
      basicTree 8 69 base8_69) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_69 : Prepared 8 69 := Or.inr ⟨base8_69,init8_69⟩
def base8_70 : Nat := baseWord 8 70
theorem init8_70 : initialOK (boxAt 8 70) (cachedGrid 8 70) base8_70 = true ∧
    basicTree 8 70 base8_70 = true := by
  have h : (initialOK (boxAt 8 70) (cachedGrid 8 70) base8_70 &&
      basicTree 8 70 base8_70) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_70 : Prepared 8 70 := Or.inr ⟨base8_70,init8_70⟩
def base8_71 : Nat := baseWord 8 71
theorem init8_71 : initialOK (boxAt 8 71) (cachedGrid 8 71) base8_71 = true ∧
    basicTree 8 71 base8_71 = true := by
  have h : (initialOK (boxAt 8 71) (cachedGrid 8 71) base8_71 &&
      basicTree 8 71 base8_71) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_71 : Prepared 8 71 := Or.inr ⟨base8_71,init8_71⟩
def base8_72 : Nat := baseWord 8 72
theorem init8_72 : initialOK (boxAt 8 72) (cachedGrid 8 72) base8_72 = true ∧
    basicTree 8 72 base8_72 = true := by
  have h : (initialOK (boxAt 8 72) (cachedGrid 8 72) base8_72 &&
      basicTree 8 72 base8_72) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_72 : Prepared 8 72 := Or.inr ⟨base8_72,init8_72⟩
def base8_73 : Nat := baseWord 8 73
theorem init8_73 : initialOK (boxAt 8 73) (cachedGrid 8 73) base8_73 = true ∧
    basicTree 8 73 base8_73 = true := by
  have h : (initialOK (boxAt 8 73) (cachedGrid 8 73) base8_73 &&
      basicTree 8 73 base8_73) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_73 : Prepared 8 73 := Or.inr ⟨base8_73,init8_73⟩
def base8_74 : Nat := baseWord 8 74
theorem init8_74 : initialOK (boxAt 8 74) (cachedGrid 8 74) base8_74 = true ∧
    basicTree 8 74 base8_74 = true := by
  have h : (initialOK (boxAt 8 74) (cachedGrid 8 74) base8_74 &&
      basicTree 8 74 base8_74) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_74 : Prepared 8 74 := Or.inr ⟨base8_74,init8_74⟩
def base8_75 : Nat := baseWord 8 75
theorem init8_75 : initialOK (boxAt 8 75) (cachedGrid 8 75) base8_75 = true ∧
    basicTree 8 75 base8_75 = true := by
  have h : (initialOK (boxAt 8 75) (cachedGrid 8 75) base8_75 &&
      basicTree 8 75 base8_75) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_75 : Prepared 8 75 := Or.inr ⟨base8_75,init8_75⟩
def base8_76 : Nat := baseWord 8 76
theorem init8_76 : initialOK (boxAt 8 76) (cachedGrid 8 76) base8_76 = true ∧
    basicTree 8 76 base8_76 = true := by
  have h : (initialOK (boxAt 8 76) (cachedGrid 8 76) base8_76 &&
      basicTree 8 76 base8_76) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_76 : Prepared 8 76 := Or.inr ⟨base8_76,init8_76⟩
def base8_77 : Nat := baseWord 8 77
theorem init8_77 : initialOK (boxAt 8 77) (cachedGrid 8 77) base8_77 = true ∧
    basicTree 8 77 base8_77 = true := by
  have h : (initialOK (boxAt 8 77) (cachedGrid 8 77) base8_77 &&
      basicTree 8 77 base8_77) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_77 : Prepared 8 77 := Or.inr ⟨base8_77,init8_77⟩
def base8_78 : Nat := baseWord 8 78
theorem init8_78 : initialOK (boxAt 8 78) (cachedGrid 8 78) base8_78 = true ∧
    basicTree 8 78 base8_78 = true := by
  have h : (initialOK (boxAt 8 78) (cachedGrid 8 78) base8_78 &&
      basicTree 8 78 base8_78) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_78 : Prepared 8 78 := Or.inr ⟨base8_78,init8_78⟩
def base8_79 : Nat := baseWord 8 79
theorem init8_79 : initialOK (boxAt 8 79) (cachedGrid 8 79) base8_79 = true ∧
    basicTree 8 79 base8_79 = true := by
  have h : (initialOK (boxAt 8 79) (cachedGrid 8 79) base8_79 &&
      basicTree 8 79 base8_79) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_79 : Prepared 8 79 := Or.inr ⟨base8_79,init8_79⟩

end Stage8Universal.D512
