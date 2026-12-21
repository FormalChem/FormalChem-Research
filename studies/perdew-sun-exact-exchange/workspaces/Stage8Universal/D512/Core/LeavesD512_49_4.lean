import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base49_64 : Nat := baseWord 49 64
theorem init49_64 : initialOK (boxAt 49 64) (cachedGrid 49 64) base49_64 = true ∧
    basicTree 49 64 base49_64 = true := by
  have h : (initialOK (boxAt 49 64) (cachedGrid 49 64) base49_64 &&
      basicTree 49 64 base49_64) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_64 : Prepared 49 64 := Or.inr ⟨base49_64,init49_64⟩
def base49_65 : Nat := baseWord 49 65
theorem init49_65 : initialOK (boxAt 49 65) (cachedGrid 49 65) base49_65 = true ∧
    basicTree 49 65 base49_65 = true := by
  have h : (initialOK (boxAt 49 65) (cachedGrid 49 65) base49_65 &&
      basicTree 49 65 base49_65) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_65 : Prepared 49 65 := Or.inr ⟨base49_65,init49_65⟩
def base49_66 : Nat := baseWord 49 66
theorem init49_66 : initialOK (boxAt 49 66) (cachedGrid 49 66) base49_66 = true ∧
    basicTree 49 66 base49_66 = true := by
  have h : (initialOK (boxAt 49 66) (cachedGrid 49 66) base49_66 &&
      basicTree 49 66 base49_66) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_66 : Prepared 49 66 := Or.inr ⟨base49_66,init49_66⟩
def base49_67 : Nat := baseWord 49 67
theorem init49_67 : initialOK (boxAt 49 67) (cachedGrid 49 67) base49_67 = true ∧
    basicTree 49 67 base49_67 = true := by
  have h : (initialOK (boxAt 49 67) (cachedGrid 49 67) base49_67 &&
      basicTree 49 67 base49_67) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_67 : Prepared 49 67 := Or.inr ⟨base49_67,init49_67⟩
def base49_68 : Nat := baseWord 49 68
theorem init49_68 : initialOK (boxAt 49 68) (cachedGrid 49 68) base49_68 = true ∧
    basicTree 49 68 base49_68 = true := by
  have h : (initialOK (boxAt 49 68) (cachedGrid 49 68) base49_68 &&
      basicTree 49 68 base49_68) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_68 : Prepared 49 68 := Or.inr ⟨base49_68,init49_68⟩
def base49_69 : Nat := baseWord 49 69
theorem init49_69 : initialOK (boxAt 49 69) (cachedGrid 49 69) base49_69 = true ∧
    basicTree 49 69 base49_69 = true := by
  have h : (initialOK (boxAt 49 69) (cachedGrid 49 69) base49_69 &&
      basicTree 49 69 base49_69) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_69 : Prepared 49 69 := Or.inr ⟨base49_69,init49_69⟩
def base49_70 : Nat := baseWord 49 70
theorem init49_70 : initialOK (boxAt 49 70) (cachedGrid 49 70) base49_70 = true ∧
    basicTree 49 70 base49_70 = true := by
  have h : (initialOK (boxAt 49 70) (cachedGrid 49 70) base49_70 &&
      basicTree 49 70 base49_70) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_70 : Prepared 49 70 := Or.inr ⟨base49_70,init49_70⟩
def base49_71 : Nat := baseWord 49 71
theorem init49_71 : initialOK (boxAt 49 71) (cachedGrid 49 71) base49_71 = true ∧
    basicTree 49 71 base49_71 = true := by
  have h : (initialOK (boxAt 49 71) (cachedGrid 49 71) base49_71 &&
      basicTree 49 71 base49_71) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_71 : Prepared 49 71 := Or.inr ⟨base49_71,init49_71⟩
def base49_72 : Nat := baseWord 49 72
theorem init49_72 : initialOK (boxAt 49 72) (cachedGrid 49 72) base49_72 = true ∧
    basicTree 49 72 base49_72 = true := by
  have h : (initialOK (boxAt 49 72) (cachedGrid 49 72) base49_72 &&
      basicTree 49 72 base49_72) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_72 : Prepared 49 72 := Or.inr ⟨base49_72,init49_72⟩
def base49_73 : Nat := baseWord 49 73
theorem init49_73 : initialOK (boxAt 49 73) (cachedGrid 49 73) base49_73 = true ∧
    basicTree 49 73 base49_73 = true := by
  have h : (initialOK (boxAt 49 73) (cachedGrid 49 73) base49_73 &&
      basicTree 49 73 base49_73) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_73 : Prepared 49 73 := Or.inr ⟨base49_73,init49_73⟩
def base49_74 : Nat := baseWord 49 74
theorem init49_74 : initialOK (boxAt 49 74) (cachedGrid 49 74) base49_74 = true ∧
    basicTree 49 74 base49_74 = true := by
  have h : (initialOK (boxAt 49 74) (cachedGrid 49 74) base49_74 &&
      basicTree 49 74 base49_74) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_74 : Prepared 49 74 := Or.inr ⟨base49_74,init49_74⟩
def base49_75 : Nat := baseWord 49 75
theorem init49_75 : initialOK (boxAt 49 75) (cachedGrid 49 75) base49_75 = true ∧
    basicTree 49 75 base49_75 = true := by
  have h : (initialOK (boxAt 49 75) (cachedGrid 49 75) base49_75 &&
      basicTree 49 75 base49_75) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_75 : Prepared 49 75 := Or.inr ⟨base49_75,init49_75⟩
def base49_76 : Nat := baseWord 49 76
theorem init49_76 : initialOK (boxAt 49 76) (cachedGrid 49 76) base49_76 = true ∧
    basicTree 49 76 base49_76 = true := by
  have h : (initialOK (boxAt 49 76) (cachedGrid 49 76) base49_76 &&
      basicTree 49 76 base49_76) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_76 : Prepared 49 76 := Or.inr ⟨base49_76,init49_76⟩
def base49_77 : Nat := baseWord 49 77
theorem init49_77 : initialOK (boxAt 49 77) (cachedGrid 49 77) base49_77 = true ∧
    basicTree 49 77 base49_77 = true := by
  have h : (initialOK (boxAt 49 77) (cachedGrid 49 77) base49_77 &&
      basicTree 49 77 base49_77) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_77 : Prepared 49 77 := Or.inr ⟨base49_77,init49_77⟩
def base49_78 : Nat := baseWord 49 78
theorem init49_78 : initialOK (boxAt 49 78) (cachedGrid 49 78) base49_78 = true ∧
    basicTree 49 78 base49_78 = true := by
  have h : (initialOK (boxAt 49 78) (cachedGrid 49 78) base49_78 &&
      basicTree 49 78 base49_78) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_78 : Prepared 49 78 := Or.inr ⟨base49_78,init49_78⟩
def base49_79 : Nat := baseWord 49 79
theorem init49_79 : initialOK (boxAt 49 79) (cachedGrid 49 79) base49_79 = true ∧
    basicTree 49 79 base49_79 = true := by
  have h : (initialOK (boxAt 49 79) (cachedGrid 49 79) base49_79 &&
      basicTree 49 79 base49_79) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_79 : Prepared 49 79 := Or.inr ⟨base49_79,init49_79⟩

end Stage8Universal.D512
