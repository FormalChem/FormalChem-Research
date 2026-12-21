import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_64 : Nat := baseWord 16 64
theorem init16_64 : initialOK (boxAt 16 64) (cachedGrid 16 64) base16_64 = true ∧
    basicTree 16 64 base16_64 = true := by
  have h : (initialOK (boxAt 16 64) (cachedGrid 16 64) base16_64 &&
      basicTree 16 64 base16_64) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_64 : Prepared 16 64 := Or.inr ⟨base16_64,init16_64⟩
def base16_65 : Nat := baseWord 16 65
theorem init16_65 : initialOK (boxAt 16 65) (cachedGrid 16 65) base16_65 = true ∧
    basicTree 16 65 base16_65 = true := by
  have h : (initialOK (boxAt 16 65) (cachedGrid 16 65) base16_65 &&
      basicTree 16 65 base16_65) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_65 : Prepared 16 65 := Or.inr ⟨base16_65,init16_65⟩
def base16_66 : Nat := baseWord 16 66
theorem init16_66 : initialOK (boxAt 16 66) (cachedGrid 16 66) base16_66 = true ∧
    basicTree 16 66 base16_66 = true := by
  have h : (initialOK (boxAt 16 66) (cachedGrid 16 66) base16_66 &&
      basicTree 16 66 base16_66) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_66 : Prepared 16 66 := Or.inr ⟨base16_66,init16_66⟩
def base16_67 : Nat := baseWord 16 67
theorem init16_67 : initialOK (boxAt 16 67) (cachedGrid 16 67) base16_67 = true ∧
    basicTree 16 67 base16_67 = true := by
  have h : (initialOK (boxAt 16 67) (cachedGrid 16 67) base16_67 &&
      basicTree 16 67 base16_67) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_67 : Prepared 16 67 := Or.inr ⟨base16_67,init16_67⟩
def base16_68 : Nat := baseWord 16 68
theorem init16_68 : initialOK (boxAt 16 68) (cachedGrid 16 68) base16_68 = true ∧
    basicTree 16 68 base16_68 = true := by
  have h : (initialOK (boxAt 16 68) (cachedGrid 16 68) base16_68 &&
      basicTree 16 68 base16_68) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_68 : Prepared 16 68 := Or.inr ⟨base16_68,init16_68⟩
def base16_69 : Nat := baseWord 16 69
theorem init16_69 : initialOK (boxAt 16 69) (cachedGrid 16 69) base16_69 = true ∧
    basicTree 16 69 base16_69 = true := by
  have h : (initialOK (boxAt 16 69) (cachedGrid 16 69) base16_69 &&
      basicTree 16 69 base16_69) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_69 : Prepared 16 69 := Or.inr ⟨base16_69,init16_69⟩
def base16_70 : Nat := baseWord 16 70
theorem init16_70 : initialOK (boxAt 16 70) (cachedGrid 16 70) base16_70 = true ∧
    basicTree 16 70 base16_70 = true := by
  have h : (initialOK (boxAt 16 70) (cachedGrid 16 70) base16_70 &&
      basicTree 16 70 base16_70) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_70 : Prepared 16 70 := Or.inr ⟨base16_70,init16_70⟩
def base16_71 : Nat := baseWord 16 71
theorem init16_71 : initialOK (boxAt 16 71) (cachedGrid 16 71) base16_71 = true ∧
    basicTree 16 71 base16_71 = true := by
  have h : (initialOK (boxAt 16 71) (cachedGrid 16 71) base16_71 &&
      basicTree 16 71 base16_71) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_71 : Prepared 16 71 := Or.inr ⟨base16_71,init16_71⟩
def base16_72 : Nat := baseWord 16 72
theorem init16_72 : initialOK (boxAt 16 72) (cachedGrid 16 72) base16_72 = true ∧
    basicTree 16 72 base16_72 = true := by
  have h : (initialOK (boxAt 16 72) (cachedGrid 16 72) base16_72 &&
      basicTree 16 72 base16_72) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_72 : Prepared 16 72 := Or.inr ⟨base16_72,init16_72⟩
def base16_73 : Nat := baseWord 16 73
theorem init16_73 : initialOK (boxAt 16 73) (cachedGrid 16 73) base16_73 = true ∧
    basicTree 16 73 base16_73 = true := by
  have h : (initialOK (boxAt 16 73) (cachedGrid 16 73) base16_73 &&
      basicTree 16 73 base16_73) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_73 : Prepared 16 73 := Or.inr ⟨base16_73,init16_73⟩
def base16_74 : Nat := baseWord 16 74
theorem init16_74 : initialOK (boxAt 16 74) (cachedGrid 16 74) base16_74 = true ∧
    basicTree 16 74 base16_74 = true := by
  have h : (initialOK (boxAt 16 74) (cachedGrid 16 74) base16_74 &&
      basicTree 16 74 base16_74) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_74 : Prepared 16 74 := Or.inr ⟨base16_74,init16_74⟩
def base16_75 : Nat := baseWord 16 75
theorem init16_75 : initialOK (boxAt 16 75) (cachedGrid 16 75) base16_75 = true ∧
    basicTree 16 75 base16_75 = true := by
  have h : (initialOK (boxAt 16 75) (cachedGrid 16 75) base16_75 &&
      basicTree 16 75 base16_75) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_75 : Prepared 16 75 := Or.inr ⟨base16_75,init16_75⟩
def base16_76 : Nat := baseWord 16 76
theorem init16_76 : initialOK (boxAt 16 76) (cachedGrid 16 76) base16_76 = true ∧
    basicTree 16 76 base16_76 = true := by
  have h : (initialOK (boxAt 16 76) (cachedGrid 16 76) base16_76 &&
      basicTree 16 76 base16_76) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_76 : Prepared 16 76 := Or.inr ⟨base16_76,init16_76⟩
def base16_77 : Nat := baseWord 16 77
theorem init16_77 : initialOK (boxAt 16 77) (cachedGrid 16 77) base16_77 = true ∧
    basicTree 16 77 base16_77 = true := by
  have h : (initialOK (boxAt 16 77) (cachedGrid 16 77) base16_77 &&
      basicTree 16 77 base16_77) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_77 : Prepared 16 77 := Or.inr ⟨base16_77,init16_77⟩
def base16_78 : Nat := baseWord 16 78
theorem init16_78 : initialOK (boxAt 16 78) (cachedGrid 16 78) base16_78 = true ∧
    basicTree 16 78 base16_78 = true := by
  have h : (initialOK (boxAt 16 78) (cachedGrid 16 78) base16_78 &&
      basicTree 16 78 base16_78) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_78 : Prepared 16 78 := Or.inr ⟨base16_78,init16_78⟩
def base16_79 : Nat := baseWord 16 79
theorem init16_79 : initialOK (boxAt 16 79) (cachedGrid 16 79) base16_79 = true ∧
    basicTree 16 79 base16_79 = true := by
  have h : (initialOK (boxAt 16 79) (cachedGrid 16 79) base16_79 &&
      basicTree 16 79 base16_79) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_79 : Prepared 16 79 := Or.inr ⟨base16_79,init16_79⟩

end Stage8Universal.D512
