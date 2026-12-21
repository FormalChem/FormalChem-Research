import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base68_0 : Nat := baseWord 68 0
theorem init68_0 : initialOK (boxAt 68 0) (cachedGrid 68 0) base68_0 = true ∧
    basicTree 68 0 base68_0 = true := by
  have h : (initialOK (boxAt 68 0) (cachedGrid 68 0) base68_0 &&
      basicTree 68 0 base68_0) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_0 : Prepared 68 0 := Or.inr ⟨base68_0,init68_0⟩
def base68_1 : Nat := baseWord 68 1
theorem init68_1 : initialOK (boxAt 68 1) (cachedGrid 68 1) base68_1 = true ∧
    basicTree 68 1 base68_1 = true := by
  have h : (initialOK (boxAt 68 1) (cachedGrid 68 1) base68_1 &&
      basicTree 68 1 base68_1) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_1 : Prepared 68 1 := Or.inr ⟨base68_1,init68_1⟩
def base68_2 : Nat := baseWord 68 2
theorem init68_2 : initialOK (boxAt 68 2) (cachedGrid 68 2) base68_2 = true ∧
    basicTree 68 2 base68_2 = true := by
  have h : (initialOK (boxAt 68 2) (cachedGrid 68 2) base68_2 &&
      basicTree 68 2 base68_2) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_2 : Prepared 68 2 := Or.inr ⟨base68_2,init68_2⟩
def base68_3 : Nat := baseWord 68 3
theorem init68_3 : initialOK (boxAt 68 3) (cachedGrid 68 3) base68_3 = true ∧
    basicTree 68 3 base68_3 = true := by
  have h : (initialOK (boxAt 68 3) (cachedGrid 68 3) base68_3 &&
      basicTree 68 3 base68_3) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_3 : Prepared 68 3 := Or.inr ⟨base68_3,init68_3⟩
def base68_4 : Nat := baseWord 68 4
theorem init68_4 : initialOK (boxAt 68 4) (cachedGrid 68 4) base68_4 = true ∧
    basicTree 68 4 base68_4 = true := by
  have h : (initialOK (boxAt 68 4) (cachedGrid 68 4) base68_4 &&
      basicTree 68 4 base68_4) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_4 : Prepared 68 4 := Or.inr ⟨base68_4,init68_4⟩
def base68_5 : Nat := baseWord 68 5
theorem init68_5 : initialOK (boxAt 68 5) (cachedGrid 68 5) base68_5 = true ∧
    basicTree 68 5 base68_5 = true := by
  have h : (initialOK (boxAt 68 5) (cachedGrid 68 5) base68_5 &&
      basicTree 68 5 base68_5) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_5 : Prepared 68 5 := Or.inr ⟨base68_5,init68_5⟩
def base68_6 : Nat := baseWord 68 6
theorem init68_6 : initialOK (boxAt 68 6) (cachedGrid 68 6) base68_6 = true ∧
    basicTree 68 6 base68_6 = true := by
  have h : (initialOK (boxAt 68 6) (cachedGrid 68 6) base68_6 &&
      basicTree 68 6 base68_6) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_6 : Prepared 68 6 := Or.inr ⟨base68_6,init68_6⟩
def base68_7 : Nat := baseWord 68 7
theorem init68_7 : initialOK (boxAt 68 7) (cachedGrid 68 7) base68_7 = true ∧
    basicTree 68 7 base68_7 = true := by
  have h : (initialOK (boxAt 68 7) (cachedGrid 68 7) base68_7 &&
      basicTree 68 7 base68_7) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_7 : Prepared 68 7 := Or.inr ⟨base68_7,init68_7⟩
def base68_8 : Nat := baseWord 68 8
theorem init68_8 : initialOK (boxAt 68 8) (cachedGrid 68 8) base68_8 = true ∧
    basicTree 68 8 base68_8 = true := by
  have h : (initialOK (boxAt 68 8) (cachedGrid 68 8) base68_8 &&
      basicTree 68 8 base68_8) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_8 : Prepared 68 8 := Or.inr ⟨base68_8,init68_8⟩
def base68_9 : Nat := baseWord 68 9
theorem init68_9 : initialOK (boxAt 68 9) (cachedGrid 68 9) base68_9 = true ∧
    basicTree 68 9 base68_9 = true := by
  have h : (initialOK (boxAt 68 9) (cachedGrid 68 9) base68_9 &&
      basicTree 68 9 base68_9) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_9 : Prepared 68 9 := Or.inr ⟨base68_9,init68_9⟩
def base68_10 : Nat := baseWord 68 10
theorem init68_10 : initialOK (boxAt 68 10) (cachedGrid 68 10) base68_10 = true ∧
    basicTree 68 10 base68_10 = true := by
  have h : (initialOK (boxAt 68 10) (cachedGrid 68 10) base68_10 &&
      basicTree 68 10 base68_10) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_10 : Prepared 68 10 := Or.inr ⟨base68_10,init68_10⟩
def base68_11 : Nat := baseWord 68 11
theorem init68_11 : initialOK (boxAt 68 11) (cachedGrid 68 11) base68_11 = true ∧
    basicTree 68 11 base68_11 = true := by
  have h : (initialOK (boxAt 68 11) (cachedGrid 68 11) base68_11 &&
      basicTree 68 11 base68_11) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_11 : Prepared 68 11 := Or.inr ⟨base68_11,init68_11⟩
def base68_12 : Nat := baseWord 68 12
theorem init68_12 : initialOK (boxAt 68 12) (cachedGrid 68 12) base68_12 = true ∧
    basicTree 68 12 base68_12 = true := by
  have h : (initialOK (boxAt 68 12) (cachedGrid 68 12) base68_12 &&
      basicTree 68 12 base68_12) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_12 : Prepared 68 12 := Or.inr ⟨base68_12,init68_12⟩
def base68_13 : Nat := baseWord 68 13
theorem init68_13 : initialOK (boxAt 68 13) (cachedGrid 68 13) base68_13 = true ∧
    basicTree 68 13 base68_13 = true := by
  have h : (initialOK (boxAt 68 13) (cachedGrid 68 13) base68_13 &&
      basicTree 68 13 base68_13) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_13 : Prepared 68 13 := Or.inr ⟨base68_13,init68_13⟩
def base68_14 : Nat := baseWord 68 14
theorem init68_14 : initialOK (boxAt 68 14) (cachedGrid 68 14) base68_14 = true ∧
    basicTree 68 14 base68_14 = true := by
  have h : (initialOK (boxAt 68 14) (cachedGrid 68 14) base68_14 &&
      basicTree 68 14 base68_14) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_14 : Prepared 68 14 := Or.inr ⟨base68_14,init68_14⟩
def base68_15 : Nat := baseWord 68 15
theorem init68_15 : initialOK (boxAt 68 15) (cachedGrid 68 15) base68_15 = true ∧
    basicTree 68 15 base68_15 = true := by
  have h : (initialOK (boxAt 68 15) (cachedGrid 68 15) base68_15 &&
      basicTree 68 15 base68_15) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_15 : Prepared 68 15 := Or.inr ⟨base68_15,init68_15⟩

end Stage8Universal.D512
