import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_0 : Nat := baseWord 4 0
theorem init4_0 : initialOK (boxAt 4 0) (cachedGrid 4 0) base4_0 = true ∧
    basicTree 4 0 base4_0 = true := by
  have h : (initialOK (boxAt 4 0) (cachedGrid 4 0) base4_0 &&
      basicTree 4 0 base4_0) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_0 : Prepared 4 0 := Or.inr ⟨base4_0,init4_0⟩
def base4_1 : Nat := baseWord 4 1
theorem init4_1 : initialOK (boxAt 4 1) (cachedGrid 4 1) base4_1 = true ∧
    basicTree 4 1 base4_1 = true := by
  have h : (initialOK (boxAt 4 1) (cachedGrid 4 1) base4_1 &&
      basicTree 4 1 base4_1) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_1 : Prepared 4 1 := Or.inr ⟨base4_1,init4_1⟩
def base4_2 : Nat := baseWord 4 2
theorem init4_2 : initialOK (boxAt 4 2) (cachedGrid 4 2) base4_2 = true ∧
    basicTree 4 2 base4_2 = true := by
  have h : (initialOK (boxAt 4 2) (cachedGrid 4 2) base4_2 &&
      basicTree 4 2 base4_2) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_2 : Prepared 4 2 := Or.inr ⟨base4_2,init4_2⟩
def base4_3 : Nat := baseWord 4 3
theorem init4_3 : initialOK (boxAt 4 3) (cachedGrid 4 3) base4_3 = true ∧
    basicTree 4 3 base4_3 = true := by
  have h : (initialOK (boxAt 4 3) (cachedGrid 4 3) base4_3 &&
      basicTree 4 3 base4_3) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_3 : Prepared 4 3 := Or.inr ⟨base4_3,init4_3⟩
def base4_4 : Nat := baseWord 4 4
theorem init4_4 : initialOK (boxAt 4 4) (cachedGrid 4 4) base4_4 = true ∧
    basicTree 4 4 base4_4 = true := by
  have h : (initialOK (boxAt 4 4) (cachedGrid 4 4) base4_4 &&
      basicTree 4 4 base4_4) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_4 : Prepared 4 4 := Or.inr ⟨base4_4,init4_4⟩
def base4_5 : Nat := baseWord 4 5
theorem init4_5 : initialOK (boxAt 4 5) (cachedGrid 4 5) base4_5 = true ∧
    basicTree 4 5 base4_5 = true := by
  have h : (initialOK (boxAt 4 5) (cachedGrid 4 5) base4_5 &&
      basicTree 4 5 base4_5) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_5 : Prepared 4 5 := Or.inr ⟨base4_5,init4_5⟩
def base4_6 : Nat := baseWord 4 6
theorem init4_6 : initialOK (boxAt 4 6) (cachedGrid 4 6) base4_6 = true ∧
    basicTree 4 6 base4_6 = true := by
  have h : (initialOK (boxAt 4 6) (cachedGrid 4 6) base4_6 &&
      basicTree 4 6 base4_6) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_6 : Prepared 4 6 := Or.inr ⟨base4_6,init4_6⟩
def base4_7 : Nat := baseWord 4 7
theorem init4_7 : initialOK (boxAt 4 7) (cachedGrid 4 7) base4_7 = true ∧
    basicTree 4 7 base4_7 = true := by
  have h : (initialOK (boxAt 4 7) (cachedGrid 4 7) base4_7 &&
      basicTree 4 7 base4_7) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_7 : Prepared 4 7 := Or.inr ⟨base4_7,init4_7⟩
def base4_8 : Nat := baseWord 4 8
theorem init4_8 : initialOK (boxAt 4 8) (cachedGrid 4 8) base4_8 = true ∧
    basicTree 4 8 base4_8 = true := by
  have h : (initialOK (boxAt 4 8) (cachedGrid 4 8) base4_8 &&
      basicTree 4 8 base4_8) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_8 : Prepared 4 8 := Or.inr ⟨base4_8,init4_8⟩
def base4_9 : Nat := baseWord 4 9
theorem init4_9 : initialOK (boxAt 4 9) (cachedGrid 4 9) base4_9 = true ∧
    basicTree 4 9 base4_9 = true := by
  have h : (initialOK (boxAt 4 9) (cachedGrid 4 9) base4_9 &&
      basicTree 4 9 base4_9) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_9 : Prepared 4 9 := Or.inr ⟨base4_9,init4_9⟩
def base4_10 : Nat := baseWord 4 10
theorem init4_10 : initialOK (boxAt 4 10) (cachedGrid 4 10) base4_10 = true ∧
    basicTree 4 10 base4_10 = true := by
  have h : (initialOK (boxAt 4 10) (cachedGrid 4 10) base4_10 &&
      basicTree 4 10 base4_10) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_10 : Prepared 4 10 := Or.inr ⟨base4_10,init4_10⟩
def base4_11 : Nat := baseWord 4 11
theorem init4_11 : initialOK (boxAt 4 11) (cachedGrid 4 11) base4_11 = true ∧
    basicTree 4 11 base4_11 = true := by
  have h : (initialOK (boxAt 4 11) (cachedGrid 4 11) base4_11 &&
      basicTree 4 11 base4_11) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_11 : Prepared 4 11 := Or.inr ⟨base4_11,init4_11⟩
def base4_12 : Nat := baseWord 4 12
theorem init4_12 : initialOK (boxAt 4 12) (cachedGrid 4 12) base4_12 = true ∧
    basicTree 4 12 base4_12 = true := by
  have h : (initialOK (boxAt 4 12) (cachedGrid 4 12) base4_12 &&
      basicTree 4 12 base4_12) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_12 : Prepared 4 12 := Or.inr ⟨base4_12,init4_12⟩
def base4_13 : Nat := baseWord 4 13
theorem init4_13 : initialOK (boxAt 4 13) (cachedGrid 4 13) base4_13 = true ∧
    basicTree 4 13 base4_13 = true := by
  have h : (initialOK (boxAt 4 13) (cachedGrid 4 13) base4_13 &&
      basicTree 4 13 base4_13) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_13 : Prepared 4 13 := Or.inr ⟨base4_13,init4_13⟩
def base4_14 : Nat := baseWord 4 14
theorem init4_14 : initialOK (boxAt 4 14) (cachedGrid 4 14) base4_14 = true ∧
    basicTree 4 14 base4_14 = true := by
  have h : (initialOK (boxAt 4 14) (cachedGrid 4 14) base4_14 &&
      basicTree 4 14 base4_14) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_14 : Prepared 4 14 := Or.inr ⟨base4_14,init4_14⟩
def base4_15 : Nat := baseWord 4 15
theorem init4_15 : initialOK (boxAt 4 15) (cachedGrid 4 15) base4_15 = true ∧
    basicTree 4 15 base4_15 = true := by
  have h : (initialOK (boxAt 4 15) (cachedGrid 4 15) base4_15 &&
      basicTree 4 15 base4_15) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_15 : Prepared 4 15 := Or.inr ⟨base4_15,init4_15⟩

end Stage8Universal.D512
