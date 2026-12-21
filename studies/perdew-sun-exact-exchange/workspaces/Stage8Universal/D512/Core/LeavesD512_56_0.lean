import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base56_0 : Nat := baseWord 56 0
theorem init56_0 : initialOK (boxAt 56 0) (cachedGrid 56 0) base56_0 = true ∧
    basicTree 56 0 base56_0 = true := by
  have h : (initialOK (boxAt 56 0) (cachedGrid 56 0) base56_0 &&
      basicTree 56 0 base56_0) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_0 : Prepared 56 0 := Or.inr ⟨base56_0,init56_0⟩
def base56_1 : Nat := baseWord 56 1
theorem init56_1 : initialOK (boxAt 56 1) (cachedGrid 56 1) base56_1 = true ∧
    basicTree 56 1 base56_1 = true := by
  have h : (initialOK (boxAt 56 1) (cachedGrid 56 1) base56_1 &&
      basicTree 56 1 base56_1) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_1 : Prepared 56 1 := Or.inr ⟨base56_1,init56_1⟩
def base56_2 : Nat := baseWord 56 2
theorem init56_2 : initialOK (boxAt 56 2) (cachedGrid 56 2) base56_2 = true ∧
    basicTree 56 2 base56_2 = true := by
  have h : (initialOK (boxAt 56 2) (cachedGrid 56 2) base56_2 &&
      basicTree 56 2 base56_2) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_2 : Prepared 56 2 := Or.inr ⟨base56_2,init56_2⟩
def base56_3 : Nat := baseWord 56 3
theorem init56_3 : initialOK (boxAt 56 3) (cachedGrid 56 3) base56_3 = true ∧
    basicTree 56 3 base56_3 = true := by
  have h : (initialOK (boxAt 56 3) (cachedGrid 56 3) base56_3 &&
      basicTree 56 3 base56_3) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_3 : Prepared 56 3 := Or.inr ⟨base56_3,init56_3⟩
def base56_4 : Nat := baseWord 56 4
theorem init56_4 : initialOK (boxAt 56 4) (cachedGrid 56 4) base56_4 = true ∧
    basicTree 56 4 base56_4 = true := by
  have h : (initialOK (boxAt 56 4) (cachedGrid 56 4) base56_4 &&
      basicTree 56 4 base56_4) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_4 : Prepared 56 4 := Or.inr ⟨base56_4,init56_4⟩
def base56_5 : Nat := baseWord 56 5
theorem init56_5 : initialOK (boxAt 56 5) (cachedGrid 56 5) base56_5 = true ∧
    basicTree 56 5 base56_5 = true := by
  have h : (initialOK (boxAt 56 5) (cachedGrid 56 5) base56_5 &&
      basicTree 56 5 base56_5) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_5 : Prepared 56 5 := Or.inr ⟨base56_5,init56_5⟩
def base56_6 : Nat := baseWord 56 6
theorem init56_6 : initialOK (boxAt 56 6) (cachedGrid 56 6) base56_6 = true ∧
    basicTree 56 6 base56_6 = true := by
  have h : (initialOK (boxAt 56 6) (cachedGrid 56 6) base56_6 &&
      basicTree 56 6 base56_6) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_6 : Prepared 56 6 := Or.inr ⟨base56_6,init56_6⟩
def base56_7 : Nat := baseWord 56 7
theorem init56_7 : initialOK (boxAt 56 7) (cachedGrid 56 7) base56_7 = true ∧
    basicTree 56 7 base56_7 = true := by
  have h : (initialOK (boxAt 56 7) (cachedGrid 56 7) base56_7 &&
      basicTree 56 7 base56_7) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_7 : Prepared 56 7 := Or.inr ⟨base56_7,init56_7⟩
def base56_8 : Nat := baseWord 56 8
theorem init56_8 : initialOK (boxAt 56 8) (cachedGrid 56 8) base56_8 = true ∧
    basicTree 56 8 base56_8 = true := by
  have h : (initialOK (boxAt 56 8) (cachedGrid 56 8) base56_8 &&
      basicTree 56 8 base56_8) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_8 : Prepared 56 8 := Or.inr ⟨base56_8,init56_8⟩
def base56_9 : Nat := baseWord 56 9
theorem init56_9 : initialOK (boxAt 56 9) (cachedGrid 56 9) base56_9 = true ∧
    basicTree 56 9 base56_9 = true := by
  have h : (initialOK (boxAt 56 9) (cachedGrid 56 9) base56_9 &&
      basicTree 56 9 base56_9) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_9 : Prepared 56 9 := Or.inr ⟨base56_9,init56_9⟩
def base56_10 : Nat := baseWord 56 10
theorem init56_10 : initialOK (boxAt 56 10) (cachedGrid 56 10) base56_10 = true ∧
    basicTree 56 10 base56_10 = true := by
  have h : (initialOK (boxAt 56 10) (cachedGrid 56 10) base56_10 &&
      basicTree 56 10 base56_10) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_10 : Prepared 56 10 := Or.inr ⟨base56_10,init56_10⟩
def base56_11 : Nat := baseWord 56 11
theorem init56_11 : initialOK (boxAt 56 11) (cachedGrid 56 11) base56_11 = true ∧
    basicTree 56 11 base56_11 = true := by
  have h : (initialOK (boxAt 56 11) (cachedGrid 56 11) base56_11 &&
      basicTree 56 11 base56_11) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_11 : Prepared 56 11 := Or.inr ⟨base56_11,init56_11⟩
def base56_12 : Nat := baseWord 56 12
theorem init56_12 : initialOK (boxAt 56 12) (cachedGrid 56 12) base56_12 = true ∧
    basicTree 56 12 base56_12 = true := by
  have h : (initialOK (boxAt 56 12) (cachedGrid 56 12) base56_12 &&
      basicTree 56 12 base56_12) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_12 : Prepared 56 12 := Or.inr ⟨base56_12,init56_12⟩
def base56_13 : Nat := baseWord 56 13
theorem init56_13 : initialOK (boxAt 56 13) (cachedGrid 56 13) base56_13 = true ∧
    basicTree 56 13 base56_13 = true := by
  have h : (initialOK (boxAt 56 13) (cachedGrid 56 13) base56_13 &&
      basicTree 56 13 base56_13) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_13 : Prepared 56 13 := Or.inr ⟨base56_13,init56_13⟩
def base56_14 : Nat := baseWord 56 14
theorem init56_14 : initialOK (boxAt 56 14) (cachedGrid 56 14) base56_14 = true ∧
    basicTree 56 14 base56_14 = true := by
  have h : (initialOK (boxAt 56 14) (cachedGrid 56 14) base56_14 &&
      basicTree 56 14 base56_14) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_14 : Prepared 56 14 := Or.inr ⟨base56_14,init56_14⟩
def base56_15 : Nat := baseWord 56 15
theorem init56_15 : initialOK (boxAt 56 15) (cachedGrid 56 15) base56_15 = true ∧
    basicTree 56 15 base56_15 = true := by
  have h : (initialOK (boxAt 56 15) (cachedGrid 56 15) base56_15 &&
      basicTree 56 15 base56_15) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_15 : Prepared 56 15 := Or.inr ⟨base56_15,init56_15⟩

end Stage8Universal.D512
