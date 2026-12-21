import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base54_0 : Nat := baseWord 54 0
theorem init54_0 : initialOK (boxAt 54 0) (cachedGrid 54 0) base54_0 = true ∧
    basicTree 54 0 base54_0 = true := by
  have h : (initialOK (boxAt 54 0) (cachedGrid 54 0) base54_0 &&
      basicTree 54 0 base54_0) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_0 : Prepared 54 0 := Or.inr ⟨base54_0,init54_0⟩
def base54_1 : Nat := baseWord 54 1
theorem init54_1 : initialOK (boxAt 54 1) (cachedGrid 54 1) base54_1 = true ∧
    basicTree 54 1 base54_1 = true := by
  have h : (initialOK (boxAt 54 1) (cachedGrid 54 1) base54_1 &&
      basicTree 54 1 base54_1) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_1 : Prepared 54 1 := Or.inr ⟨base54_1,init54_1⟩
def base54_2 : Nat := baseWord 54 2
theorem init54_2 : initialOK (boxAt 54 2) (cachedGrid 54 2) base54_2 = true ∧
    basicTree 54 2 base54_2 = true := by
  have h : (initialOK (boxAt 54 2) (cachedGrid 54 2) base54_2 &&
      basicTree 54 2 base54_2) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_2 : Prepared 54 2 := Or.inr ⟨base54_2,init54_2⟩
def base54_3 : Nat := baseWord 54 3
theorem init54_3 : initialOK (boxAt 54 3) (cachedGrid 54 3) base54_3 = true ∧
    basicTree 54 3 base54_3 = true := by
  have h : (initialOK (boxAt 54 3) (cachedGrid 54 3) base54_3 &&
      basicTree 54 3 base54_3) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_3 : Prepared 54 3 := Or.inr ⟨base54_3,init54_3⟩
def base54_4 : Nat := baseWord 54 4
theorem init54_4 : initialOK (boxAt 54 4) (cachedGrid 54 4) base54_4 = true ∧
    basicTree 54 4 base54_4 = true := by
  have h : (initialOK (boxAt 54 4) (cachedGrid 54 4) base54_4 &&
      basicTree 54 4 base54_4) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_4 : Prepared 54 4 := Or.inr ⟨base54_4,init54_4⟩
def base54_5 : Nat := baseWord 54 5
theorem init54_5 : initialOK (boxAt 54 5) (cachedGrid 54 5) base54_5 = true ∧
    basicTree 54 5 base54_5 = true := by
  have h : (initialOK (boxAt 54 5) (cachedGrid 54 5) base54_5 &&
      basicTree 54 5 base54_5) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_5 : Prepared 54 5 := Or.inr ⟨base54_5,init54_5⟩
def base54_6 : Nat := baseWord 54 6
theorem init54_6 : initialOK (boxAt 54 6) (cachedGrid 54 6) base54_6 = true ∧
    basicTree 54 6 base54_6 = true := by
  have h : (initialOK (boxAt 54 6) (cachedGrid 54 6) base54_6 &&
      basicTree 54 6 base54_6) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_6 : Prepared 54 6 := Or.inr ⟨base54_6,init54_6⟩
def base54_7 : Nat := baseWord 54 7
theorem init54_7 : initialOK (boxAt 54 7) (cachedGrid 54 7) base54_7 = true ∧
    basicTree 54 7 base54_7 = true := by
  have h : (initialOK (boxAt 54 7) (cachedGrid 54 7) base54_7 &&
      basicTree 54 7 base54_7) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_7 : Prepared 54 7 := Or.inr ⟨base54_7,init54_7⟩
def base54_8 : Nat := baseWord 54 8
theorem init54_8 : initialOK (boxAt 54 8) (cachedGrid 54 8) base54_8 = true ∧
    basicTree 54 8 base54_8 = true := by
  have h : (initialOK (boxAt 54 8) (cachedGrid 54 8) base54_8 &&
      basicTree 54 8 base54_8) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_8 : Prepared 54 8 := Or.inr ⟨base54_8,init54_8⟩
def base54_9 : Nat := baseWord 54 9
theorem init54_9 : initialOK (boxAt 54 9) (cachedGrid 54 9) base54_9 = true ∧
    basicTree 54 9 base54_9 = true := by
  have h : (initialOK (boxAt 54 9) (cachedGrid 54 9) base54_9 &&
      basicTree 54 9 base54_9) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_9 : Prepared 54 9 := Or.inr ⟨base54_9,init54_9⟩
def base54_10 : Nat := baseWord 54 10
theorem init54_10 : initialOK (boxAt 54 10) (cachedGrid 54 10) base54_10 = true ∧
    basicTree 54 10 base54_10 = true := by
  have h : (initialOK (boxAt 54 10) (cachedGrid 54 10) base54_10 &&
      basicTree 54 10 base54_10) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_10 : Prepared 54 10 := Or.inr ⟨base54_10,init54_10⟩
def base54_11 : Nat := baseWord 54 11
theorem init54_11 : initialOK (boxAt 54 11) (cachedGrid 54 11) base54_11 = true ∧
    basicTree 54 11 base54_11 = true := by
  have h : (initialOK (boxAt 54 11) (cachedGrid 54 11) base54_11 &&
      basicTree 54 11 base54_11) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_11 : Prepared 54 11 := Or.inr ⟨base54_11,init54_11⟩
def base54_12 : Nat := baseWord 54 12
theorem init54_12 : initialOK (boxAt 54 12) (cachedGrid 54 12) base54_12 = true ∧
    basicTree 54 12 base54_12 = true := by
  have h : (initialOK (boxAt 54 12) (cachedGrid 54 12) base54_12 &&
      basicTree 54 12 base54_12) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_12 : Prepared 54 12 := Or.inr ⟨base54_12,init54_12⟩
def base54_13 : Nat := baseWord 54 13
theorem init54_13 : initialOK (boxAt 54 13) (cachedGrid 54 13) base54_13 = true ∧
    basicTree 54 13 base54_13 = true := by
  have h : (initialOK (boxAt 54 13) (cachedGrid 54 13) base54_13 &&
      basicTree 54 13 base54_13) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_13 : Prepared 54 13 := Or.inr ⟨base54_13,init54_13⟩
def base54_14 : Nat := baseWord 54 14
theorem init54_14 : initialOK (boxAt 54 14) (cachedGrid 54 14) base54_14 = true ∧
    basicTree 54 14 base54_14 = true := by
  have h : (initialOK (boxAt 54 14) (cachedGrid 54 14) base54_14 &&
      basicTree 54 14 base54_14) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_14 : Prepared 54 14 := Or.inr ⟨base54_14,init54_14⟩
def base54_15 : Nat := baseWord 54 15
theorem init54_15 : initialOK (boxAt 54 15) (cachedGrid 54 15) base54_15 = true ∧
    basicTree 54 15 base54_15 = true := by
  have h : (initialOK (boxAt 54 15) (cachedGrid 54 15) base54_15 &&
      basicTree 54 15 base54_15) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_15 : Prepared 54 15 := Or.inr ⟨base54_15,init54_15⟩

end Stage8Universal.D512
