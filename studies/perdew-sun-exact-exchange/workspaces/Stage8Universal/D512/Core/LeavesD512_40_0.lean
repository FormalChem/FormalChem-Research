import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base40_0 : Nat := baseWord 40 0
theorem init40_0 : initialOK (boxAt 40 0) (cachedGrid 40 0) base40_0 = true ∧
    basicTree 40 0 base40_0 = true := by
  have h : (initialOK (boxAt 40 0) (cachedGrid 40 0) base40_0 &&
      basicTree 40 0 base40_0) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_0 : Prepared 40 0 := Or.inr ⟨base40_0,init40_0⟩
def base40_1 : Nat := baseWord 40 1
theorem init40_1 : initialOK (boxAt 40 1) (cachedGrid 40 1) base40_1 = true ∧
    basicTree 40 1 base40_1 = true := by
  have h : (initialOK (boxAt 40 1) (cachedGrid 40 1) base40_1 &&
      basicTree 40 1 base40_1) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_1 : Prepared 40 1 := Or.inr ⟨base40_1,init40_1⟩
def base40_2 : Nat := baseWord 40 2
theorem init40_2 : initialOK (boxAt 40 2) (cachedGrid 40 2) base40_2 = true ∧
    basicTree 40 2 base40_2 = true := by
  have h : (initialOK (boxAt 40 2) (cachedGrid 40 2) base40_2 &&
      basicTree 40 2 base40_2) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_2 : Prepared 40 2 := Or.inr ⟨base40_2,init40_2⟩
def base40_3 : Nat := baseWord 40 3
theorem init40_3 : initialOK (boxAt 40 3) (cachedGrid 40 3) base40_3 = true ∧
    basicTree 40 3 base40_3 = true := by
  have h : (initialOK (boxAt 40 3) (cachedGrid 40 3) base40_3 &&
      basicTree 40 3 base40_3) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_3 : Prepared 40 3 := Or.inr ⟨base40_3,init40_3⟩
def base40_4 : Nat := baseWord 40 4
theorem init40_4 : initialOK (boxAt 40 4) (cachedGrid 40 4) base40_4 = true ∧
    basicTree 40 4 base40_4 = true := by
  have h : (initialOK (boxAt 40 4) (cachedGrid 40 4) base40_4 &&
      basicTree 40 4 base40_4) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_4 : Prepared 40 4 := Or.inr ⟨base40_4,init40_4⟩
def base40_5 : Nat := baseWord 40 5
theorem init40_5 : initialOK (boxAt 40 5) (cachedGrid 40 5) base40_5 = true ∧
    basicTree 40 5 base40_5 = true := by
  have h : (initialOK (boxAt 40 5) (cachedGrid 40 5) base40_5 &&
      basicTree 40 5 base40_5) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_5 : Prepared 40 5 := Or.inr ⟨base40_5,init40_5⟩
def base40_6 : Nat := baseWord 40 6
theorem init40_6 : initialOK (boxAt 40 6) (cachedGrid 40 6) base40_6 = true ∧
    basicTree 40 6 base40_6 = true := by
  have h : (initialOK (boxAt 40 6) (cachedGrid 40 6) base40_6 &&
      basicTree 40 6 base40_6) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_6 : Prepared 40 6 := Or.inr ⟨base40_6,init40_6⟩
def base40_7 : Nat := baseWord 40 7
theorem init40_7 : initialOK (boxAt 40 7) (cachedGrid 40 7) base40_7 = true ∧
    basicTree 40 7 base40_7 = true := by
  have h : (initialOK (boxAt 40 7) (cachedGrid 40 7) base40_7 &&
      basicTree 40 7 base40_7) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_7 : Prepared 40 7 := Or.inr ⟨base40_7,init40_7⟩
def base40_8 : Nat := baseWord 40 8
theorem init40_8 : initialOK (boxAt 40 8) (cachedGrid 40 8) base40_8 = true ∧
    basicTree 40 8 base40_8 = true := by
  have h : (initialOK (boxAt 40 8) (cachedGrid 40 8) base40_8 &&
      basicTree 40 8 base40_8) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_8 : Prepared 40 8 := Or.inr ⟨base40_8,init40_8⟩
def base40_9 : Nat := baseWord 40 9
theorem init40_9 : initialOK (boxAt 40 9) (cachedGrid 40 9) base40_9 = true ∧
    basicTree 40 9 base40_9 = true := by
  have h : (initialOK (boxAt 40 9) (cachedGrid 40 9) base40_9 &&
      basicTree 40 9 base40_9) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_9 : Prepared 40 9 := Or.inr ⟨base40_9,init40_9⟩
def base40_10 : Nat := baseWord 40 10
theorem init40_10 : initialOK (boxAt 40 10) (cachedGrid 40 10) base40_10 = true ∧
    basicTree 40 10 base40_10 = true := by
  have h : (initialOK (boxAt 40 10) (cachedGrid 40 10) base40_10 &&
      basicTree 40 10 base40_10) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_10 : Prepared 40 10 := Or.inr ⟨base40_10,init40_10⟩
def base40_11 : Nat := baseWord 40 11
theorem init40_11 : initialOK (boxAt 40 11) (cachedGrid 40 11) base40_11 = true ∧
    basicTree 40 11 base40_11 = true := by
  have h : (initialOK (boxAt 40 11) (cachedGrid 40 11) base40_11 &&
      basicTree 40 11 base40_11) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_11 : Prepared 40 11 := Or.inr ⟨base40_11,init40_11⟩
def base40_12 : Nat := baseWord 40 12
theorem init40_12 : initialOK (boxAt 40 12) (cachedGrid 40 12) base40_12 = true ∧
    basicTree 40 12 base40_12 = true := by
  have h : (initialOK (boxAt 40 12) (cachedGrid 40 12) base40_12 &&
      basicTree 40 12 base40_12) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_12 : Prepared 40 12 := Or.inr ⟨base40_12,init40_12⟩
def base40_13 : Nat := baseWord 40 13
theorem init40_13 : initialOK (boxAt 40 13) (cachedGrid 40 13) base40_13 = true ∧
    basicTree 40 13 base40_13 = true := by
  have h : (initialOK (boxAt 40 13) (cachedGrid 40 13) base40_13 &&
      basicTree 40 13 base40_13) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_13 : Prepared 40 13 := Or.inr ⟨base40_13,init40_13⟩
def base40_14 : Nat := baseWord 40 14
theorem init40_14 : initialOK (boxAt 40 14) (cachedGrid 40 14) base40_14 = true ∧
    basicTree 40 14 base40_14 = true := by
  have h : (initialOK (boxAt 40 14) (cachedGrid 40 14) base40_14 &&
      basicTree 40 14 base40_14) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_14 : Prepared 40 14 := Or.inr ⟨base40_14,init40_14⟩
def base40_15 : Nat := baseWord 40 15
theorem init40_15 : initialOK (boxAt 40 15) (cachedGrid 40 15) base40_15 = true ∧
    basicTree 40 15 base40_15 = true := by
  have h : (initialOK (boxAt 40 15) (cachedGrid 40 15) base40_15 &&
      basicTree 40 15 base40_15) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_15 : Prepared 40 15 := Or.inr ⟨base40_15,init40_15⟩

end Stage8Universal.D512
