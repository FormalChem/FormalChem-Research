import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base32_64 : Nat := baseWord 32 64
theorem init32_64 : initialOK (boxAt 32 64) (cachedGrid 32 64) base32_64 = true ∧
    basicTree 32 64 base32_64 = true := by
  have h : (initialOK (boxAt 32 64) (cachedGrid 32 64) base32_64 &&
      basicTree 32 64 base32_64) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_64 : Prepared 32 64 := Or.inr ⟨base32_64,init32_64⟩
def base32_65 : Nat := baseWord 32 65
theorem init32_65 : initialOK (boxAt 32 65) (cachedGrid 32 65) base32_65 = true ∧
    basicTree 32 65 base32_65 = true := by
  have h : (initialOK (boxAt 32 65) (cachedGrid 32 65) base32_65 &&
      basicTree 32 65 base32_65) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_65 : Prepared 32 65 := Or.inr ⟨base32_65,init32_65⟩
def base32_66 : Nat := baseWord 32 66
theorem init32_66 : initialOK (boxAt 32 66) (cachedGrid 32 66) base32_66 = true ∧
    basicTree 32 66 base32_66 = true := by
  have h : (initialOK (boxAt 32 66) (cachedGrid 32 66) base32_66 &&
      basicTree 32 66 base32_66) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_66 : Prepared 32 66 := Or.inr ⟨base32_66,init32_66⟩
def base32_67 : Nat := baseWord 32 67
theorem init32_67 : initialOK (boxAt 32 67) (cachedGrid 32 67) base32_67 = true ∧
    basicTree 32 67 base32_67 = true := by
  have h : (initialOK (boxAt 32 67) (cachedGrid 32 67) base32_67 &&
      basicTree 32 67 base32_67) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_67 : Prepared 32 67 := Or.inr ⟨base32_67,init32_67⟩
def base32_68 : Nat := baseWord 32 68
theorem init32_68 : initialOK (boxAt 32 68) (cachedGrid 32 68) base32_68 = true ∧
    basicTree 32 68 base32_68 = true := by
  have h : (initialOK (boxAt 32 68) (cachedGrid 32 68) base32_68 &&
      basicTree 32 68 base32_68) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_68 : Prepared 32 68 := Or.inr ⟨base32_68,init32_68⟩
def base32_69 : Nat := baseWord 32 69
theorem init32_69 : initialOK (boxAt 32 69) (cachedGrid 32 69) base32_69 = true ∧
    basicTree 32 69 base32_69 = true := by
  have h : (initialOK (boxAt 32 69) (cachedGrid 32 69) base32_69 &&
      basicTree 32 69 base32_69) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_69 : Prepared 32 69 := Or.inr ⟨base32_69,init32_69⟩
def base32_70 : Nat := baseWord 32 70
theorem init32_70 : initialOK (boxAt 32 70) (cachedGrid 32 70) base32_70 = true ∧
    basicTree 32 70 base32_70 = true := by
  have h : (initialOK (boxAt 32 70) (cachedGrid 32 70) base32_70 &&
      basicTree 32 70 base32_70) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_70 : Prepared 32 70 := Or.inr ⟨base32_70,init32_70⟩
def base32_71 : Nat := baseWord 32 71
theorem init32_71 : initialOK (boxAt 32 71) (cachedGrid 32 71) base32_71 = true ∧
    basicTree 32 71 base32_71 = true := by
  have h : (initialOK (boxAt 32 71) (cachedGrid 32 71) base32_71 &&
      basicTree 32 71 base32_71) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_71 : Prepared 32 71 := Or.inr ⟨base32_71,init32_71⟩
def base32_72 : Nat := baseWord 32 72
theorem init32_72 : initialOK (boxAt 32 72) (cachedGrid 32 72) base32_72 = true ∧
    basicTree 32 72 base32_72 = true := by
  have h : (initialOK (boxAt 32 72) (cachedGrid 32 72) base32_72 &&
      basicTree 32 72 base32_72) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_72 : Prepared 32 72 := Or.inr ⟨base32_72,init32_72⟩
def base32_73 : Nat := baseWord 32 73
theorem init32_73 : initialOK (boxAt 32 73) (cachedGrid 32 73) base32_73 = true ∧
    basicTree 32 73 base32_73 = true := by
  have h : (initialOK (boxAt 32 73) (cachedGrid 32 73) base32_73 &&
      basicTree 32 73 base32_73) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_73 : Prepared 32 73 := Or.inr ⟨base32_73,init32_73⟩
def base32_74 : Nat := baseWord 32 74
theorem init32_74 : initialOK (boxAt 32 74) (cachedGrid 32 74) base32_74 = true ∧
    basicTree 32 74 base32_74 = true := by
  have h : (initialOK (boxAt 32 74) (cachedGrid 32 74) base32_74 &&
      basicTree 32 74 base32_74) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_74 : Prepared 32 74 := Or.inr ⟨base32_74,init32_74⟩
def base32_75 : Nat := baseWord 32 75
theorem init32_75 : initialOK (boxAt 32 75) (cachedGrid 32 75) base32_75 = true ∧
    basicTree 32 75 base32_75 = true := by
  have h : (initialOK (boxAt 32 75) (cachedGrid 32 75) base32_75 &&
      basicTree 32 75 base32_75) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_75 : Prepared 32 75 := Or.inr ⟨base32_75,init32_75⟩
def base32_76 : Nat := baseWord 32 76
theorem init32_76 : initialOK (boxAt 32 76) (cachedGrid 32 76) base32_76 = true ∧
    basicTree 32 76 base32_76 = true := by
  have h : (initialOK (boxAt 32 76) (cachedGrid 32 76) base32_76 &&
      basicTree 32 76 base32_76) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_76 : Prepared 32 76 := Or.inr ⟨base32_76,init32_76⟩
def base32_77 : Nat := baseWord 32 77
theorem init32_77 : initialOK (boxAt 32 77) (cachedGrid 32 77) base32_77 = true ∧
    basicTree 32 77 base32_77 = true := by
  have h : (initialOK (boxAt 32 77) (cachedGrid 32 77) base32_77 &&
      basicTree 32 77 base32_77) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_77 : Prepared 32 77 := Or.inr ⟨base32_77,init32_77⟩
def base32_78 : Nat := baseWord 32 78
theorem init32_78 : initialOK (boxAt 32 78) (cachedGrid 32 78) base32_78 = true ∧
    basicTree 32 78 base32_78 = true := by
  have h : (initialOK (boxAt 32 78) (cachedGrid 32 78) base32_78 &&
      basicTree 32 78 base32_78) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_78 : Prepared 32 78 := Or.inr ⟨base32_78,init32_78⟩
def base32_79 : Nat := baseWord 32 79
theorem init32_79 : initialOK (boxAt 32 79) (cachedGrid 32 79) base32_79 = true ∧
    basicTree 32 79 base32_79 = true := by
  have h : (initialOK (boxAt 32 79) (cachedGrid 32 79) base32_79 &&
      basicTree 32 79 base32_79) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_79 : Prepared 32 79 := Or.inr ⟨base32_79,init32_79⟩

end Stage8Universal.D512
