import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_64 : Nat := baseWord 10 64
theorem init10_64 : initialOK (boxAt 10 64) (cachedGrid 10 64) base10_64 = true ∧
    basicTree 10 64 base10_64 = true := by
  have h : (initialOK (boxAt 10 64) (cachedGrid 10 64) base10_64 &&
      basicTree 10 64 base10_64) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_64 : Prepared 10 64 := Or.inr ⟨base10_64,init10_64⟩
def base10_65 : Nat := baseWord 10 65
theorem init10_65 : initialOK (boxAt 10 65) (cachedGrid 10 65) base10_65 = true ∧
    basicTree 10 65 base10_65 = true := by
  have h : (initialOK (boxAt 10 65) (cachedGrid 10 65) base10_65 &&
      basicTree 10 65 base10_65) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_65 : Prepared 10 65 := Or.inr ⟨base10_65,init10_65⟩
def base10_66 : Nat := baseWord 10 66
theorem init10_66 : initialOK (boxAt 10 66) (cachedGrid 10 66) base10_66 = true ∧
    basicTree 10 66 base10_66 = true := by
  have h : (initialOK (boxAt 10 66) (cachedGrid 10 66) base10_66 &&
      basicTree 10 66 base10_66) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_66 : Prepared 10 66 := Or.inr ⟨base10_66,init10_66⟩
def base10_67 : Nat := baseWord 10 67
theorem init10_67 : initialOK (boxAt 10 67) (cachedGrid 10 67) base10_67 = true ∧
    basicTree 10 67 base10_67 = true := by
  have h : (initialOK (boxAt 10 67) (cachedGrid 10 67) base10_67 &&
      basicTree 10 67 base10_67) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_67 : Prepared 10 67 := Or.inr ⟨base10_67,init10_67⟩
def base10_68 : Nat := baseWord 10 68
theorem init10_68 : initialOK (boxAt 10 68) (cachedGrid 10 68) base10_68 = true ∧
    basicTree 10 68 base10_68 = true := by
  have h : (initialOK (boxAt 10 68) (cachedGrid 10 68) base10_68 &&
      basicTree 10 68 base10_68) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_68 : Prepared 10 68 := Or.inr ⟨base10_68,init10_68⟩
def base10_69 : Nat := baseWord 10 69
theorem init10_69 : initialOK (boxAt 10 69) (cachedGrid 10 69) base10_69 = true ∧
    basicTree 10 69 base10_69 = true := by
  have h : (initialOK (boxAt 10 69) (cachedGrid 10 69) base10_69 &&
      basicTree 10 69 base10_69) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_69 : Prepared 10 69 := Or.inr ⟨base10_69,init10_69⟩
def base10_70 : Nat := baseWord 10 70
theorem init10_70 : initialOK (boxAt 10 70) (cachedGrid 10 70) base10_70 = true ∧
    basicTree 10 70 base10_70 = true := by
  have h : (initialOK (boxAt 10 70) (cachedGrid 10 70) base10_70 &&
      basicTree 10 70 base10_70) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_70 : Prepared 10 70 := Or.inr ⟨base10_70,init10_70⟩
def base10_71 : Nat := baseWord 10 71
theorem init10_71 : initialOK (boxAt 10 71) (cachedGrid 10 71) base10_71 = true ∧
    basicTree 10 71 base10_71 = true := by
  have h : (initialOK (boxAt 10 71) (cachedGrid 10 71) base10_71 &&
      basicTree 10 71 base10_71) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_71 : Prepared 10 71 := Or.inr ⟨base10_71,init10_71⟩
def base10_72 : Nat := baseWord 10 72
theorem init10_72 : initialOK (boxAt 10 72) (cachedGrid 10 72) base10_72 = true ∧
    basicTree 10 72 base10_72 = true := by
  have h : (initialOK (boxAt 10 72) (cachedGrid 10 72) base10_72 &&
      basicTree 10 72 base10_72) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_72 : Prepared 10 72 := Or.inr ⟨base10_72,init10_72⟩
def base10_73 : Nat := baseWord 10 73
theorem init10_73 : initialOK (boxAt 10 73) (cachedGrid 10 73) base10_73 = true ∧
    basicTree 10 73 base10_73 = true := by
  have h : (initialOK (boxAt 10 73) (cachedGrid 10 73) base10_73 &&
      basicTree 10 73 base10_73) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_73 : Prepared 10 73 := Or.inr ⟨base10_73,init10_73⟩
def base10_74 : Nat := baseWord 10 74
theorem init10_74 : initialOK (boxAt 10 74) (cachedGrid 10 74) base10_74 = true ∧
    basicTree 10 74 base10_74 = true := by
  have h : (initialOK (boxAt 10 74) (cachedGrid 10 74) base10_74 &&
      basicTree 10 74 base10_74) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_74 : Prepared 10 74 := Or.inr ⟨base10_74,init10_74⟩
def base10_75 : Nat := baseWord 10 75
theorem init10_75 : initialOK (boxAt 10 75) (cachedGrid 10 75) base10_75 = true ∧
    basicTree 10 75 base10_75 = true := by
  have h : (initialOK (boxAt 10 75) (cachedGrid 10 75) base10_75 &&
      basicTree 10 75 base10_75) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_75 : Prepared 10 75 := Or.inr ⟨base10_75,init10_75⟩
def base10_76 : Nat := baseWord 10 76
theorem init10_76 : initialOK (boxAt 10 76) (cachedGrid 10 76) base10_76 = true ∧
    basicTree 10 76 base10_76 = true := by
  have h : (initialOK (boxAt 10 76) (cachedGrid 10 76) base10_76 &&
      basicTree 10 76 base10_76) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_76 : Prepared 10 76 := Or.inr ⟨base10_76,init10_76⟩
def base10_77 : Nat := baseWord 10 77
theorem init10_77 : initialOK (boxAt 10 77) (cachedGrid 10 77) base10_77 = true ∧
    basicTree 10 77 base10_77 = true := by
  have h : (initialOK (boxAt 10 77) (cachedGrid 10 77) base10_77 &&
      basicTree 10 77 base10_77) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_77 : Prepared 10 77 := Or.inr ⟨base10_77,init10_77⟩
def base10_78 : Nat := baseWord 10 78
theorem init10_78 : initialOK (boxAt 10 78) (cachedGrid 10 78) base10_78 = true ∧
    basicTree 10 78 base10_78 = true := by
  have h : (initialOK (boxAt 10 78) (cachedGrid 10 78) base10_78 &&
      basicTree 10 78 base10_78) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_78 : Prepared 10 78 := Or.inr ⟨base10_78,init10_78⟩
def base10_79 : Nat := baseWord 10 79
theorem init10_79 : initialOK (boxAt 10 79) (cachedGrid 10 79) base10_79 = true ∧
    basicTree 10 79 base10_79 = true := by
  have h : (initialOK (boxAt 10 79) (cachedGrid 10 79) base10_79 &&
      basicTree 10 79 base10_79) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_79 : Prepared 10 79 := Or.inr ⟨base10_79,init10_79⟩

end Stage8Universal.D512
