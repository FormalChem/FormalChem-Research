import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base65_0 : Nat := baseWord 65 0
theorem init65_0 : initialOK (boxAt 65 0) (cachedGrid 65 0) base65_0 = true ∧
    basicTree 65 0 base65_0 = true := by
  have h : (initialOK (boxAt 65 0) (cachedGrid 65 0) base65_0 &&
      basicTree 65 0 base65_0) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_0 : Prepared 65 0 := Or.inr ⟨base65_0,init65_0⟩
def base65_1 : Nat := baseWord 65 1
theorem init65_1 : initialOK (boxAt 65 1) (cachedGrid 65 1) base65_1 = true ∧
    basicTree 65 1 base65_1 = true := by
  have h : (initialOK (boxAt 65 1) (cachedGrid 65 1) base65_1 &&
      basicTree 65 1 base65_1) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_1 : Prepared 65 1 := Or.inr ⟨base65_1,init65_1⟩
def base65_2 : Nat := baseWord 65 2
theorem init65_2 : initialOK (boxAt 65 2) (cachedGrid 65 2) base65_2 = true ∧
    basicTree 65 2 base65_2 = true := by
  have h : (initialOK (boxAt 65 2) (cachedGrid 65 2) base65_2 &&
      basicTree 65 2 base65_2) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_2 : Prepared 65 2 := Or.inr ⟨base65_2,init65_2⟩
def base65_3 : Nat := baseWord 65 3
theorem init65_3 : initialOK (boxAt 65 3) (cachedGrid 65 3) base65_3 = true ∧
    basicTree 65 3 base65_3 = true := by
  have h : (initialOK (boxAt 65 3) (cachedGrid 65 3) base65_3 &&
      basicTree 65 3 base65_3) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_3 : Prepared 65 3 := Or.inr ⟨base65_3,init65_3⟩
def base65_4 : Nat := baseWord 65 4
theorem init65_4 : initialOK (boxAt 65 4) (cachedGrid 65 4) base65_4 = true ∧
    basicTree 65 4 base65_4 = true := by
  have h : (initialOK (boxAt 65 4) (cachedGrid 65 4) base65_4 &&
      basicTree 65 4 base65_4) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_4 : Prepared 65 4 := Or.inr ⟨base65_4,init65_4⟩
def base65_5 : Nat := baseWord 65 5
theorem init65_5 : initialOK (boxAt 65 5) (cachedGrid 65 5) base65_5 = true ∧
    basicTree 65 5 base65_5 = true := by
  have h : (initialOK (boxAt 65 5) (cachedGrid 65 5) base65_5 &&
      basicTree 65 5 base65_5) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_5 : Prepared 65 5 := Or.inr ⟨base65_5,init65_5⟩
def base65_6 : Nat := baseWord 65 6
theorem init65_6 : initialOK (boxAt 65 6) (cachedGrid 65 6) base65_6 = true ∧
    basicTree 65 6 base65_6 = true := by
  have h : (initialOK (boxAt 65 6) (cachedGrid 65 6) base65_6 &&
      basicTree 65 6 base65_6) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_6 : Prepared 65 6 := Or.inr ⟨base65_6,init65_6⟩
def base65_7 : Nat := baseWord 65 7
theorem init65_7 : initialOK (boxAt 65 7) (cachedGrid 65 7) base65_7 = true ∧
    basicTree 65 7 base65_7 = true := by
  have h : (initialOK (boxAt 65 7) (cachedGrid 65 7) base65_7 &&
      basicTree 65 7 base65_7) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_7 : Prepared 65 7 := Or.inr ⟨base65_7,init65_7⟩
def base65_8 : Nat := baseWord 65 8
theorem init65_8 : initialOK (boxAt 65 8) (cachedGrid 65 8) base65_8 = true ∧
    basicTree 65 8 base65_8 = true := by
  have h : (initialOK (boxAt 65 8) (cachedGrid 65 8) base65_8 &&
      basicTree 65 8 base65_8) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_8 : Prepared 65 8 := Or.inr ⟨base65_8,init65_8⟩
def base65_9 : Nat := baseWord 65 9
theorem init65_9 : initialOK (boxAt 65 9) (cachedGrid 65 9) base65_9 = true ∧
    basicTree 65 9 base65_9 = true := by
  have h : (initialOK (boxAt 65 9) (cachedGrid 65 9) base65_9 &&
      basicTree 65 9 base65_9) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_9 : Prepared 65 9 := Or.inr ⟨base65_9,init65_9⟩
def base65_10 : Nat := baseWord 65 10
theorem init65_10 : initialOK (boxAt 65 10) (cachedGrid 65 10) base65_10 = true ∧
    basicTree 65 10 base65_10 = true := by
  have h : (initialOK (boxAt 65 10) (cachedGrid 65 10) base65_10 &&
      basicTree 65 10 base65_10) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_10 : Prepared 65 10 := Or.inr ⟨base65_10,init65_10⟩
def base65_11 : Nat := baseWord 65 11
theorem init65_11 : initialOK (boxAt 65 11) (cachedGrid 65 11) base65_11 = true ∧
    basicTree 65 11 base65_11 = true := by
  have h : (initialOK (boxAt 65 11) (cachedGrid 65 11) base65_11 &&
      basicTree 65 11 base65_11) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_11 : Prepared 65 11 := Or.inr ⟨base65_11,init65_11⟩
def base65_12 : Nat := baseWord 65 12
theorem init65_12 : initialOK (boxAt 65 12) (cachedGrid 65 12) base65_12 = true ∧
    basicTree 65 12 base65_12 = true := by
  have h : (initialOK (boxAt 65 12) (cachedGrid 65 12) base65_12 &&
      basicTree 65 12 base65_12) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_12 : Prepared 65 12 := Or.inr ⟨base65_12,init65_12⟩
def base65_13 : Nat := baseWord 65 13
theorem init65_13 : initialOK (boxAt 65 13) (cachedGrid 65 13) base65_13 = true ∧
    basicTree 65 13 base65_13 = true := by
  have h : (initialOK (boxAt 65 13) (cachedGrid 65 13) base65_13 &&
      basicTree 65 13 base65_13) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_13 : Prepared 65 13 := Or.inr ⟨base65_13,init65_13⟩
def base65_14 : Nat := baseWord 65 14
theorem init65_14 : initialOK (boxAt 65 14) (cachedGrid 65 14) base65_14 = true ∧
    basicTree 65 14 base65_14 = true := by
  have h : (initialOK (boxAt 65 14) (cachedGrid 65 14) base65_14 &&
      basicTree 65 14 base65_14) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_14 : Prepared 65 14 := Or.inr ⟨base65_14,init65_14⟩
def base65_15 : Nat := baseWord 65 15
theorem init65_15 : initialOK (boxAt 65 15) (cachedGrid 65 15) base65_15 = true ∧
    basicTree 65 15 base65_15 = true := by
  have h : (initialOK (boxAt 65 15) (cachedGrid 65 15) base65_15 &&
      basicTree 65 15 base65_15) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_15 : Prepared 65 15 := Or.inr ⟨base65_15,init65_15⟩

end Stage8Universal.D512
