import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_0 : Nat := baseWord 19 0
theorem init19_0 : initialOK (boxAt 19 0) (cachedGrid 19 0) base19_0 = true ∧
    basicTree 19 0 base19_0 = true := by
  have h : (initialOK (boxAt 19 0) (cachedGrid 19 0) base19_0 &&
      basicTree 19 0 base19_0) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_0 : Prepared 19 0 := Or.inr ⟨base19_0,init19_0⟩
def base19_1 : Nat := baseWord 19 1
theorem init19_1 : initialOK (boxAt 19 1) (cachedGrid 19 1) base19_1 = true ∧
    basicTree 19 1 base19_1 = true := by
  have h : (initialOK (boxAt 19 1) (cachedGrid 19 1) base19_1 &&
      basicTree 19 1 base19_1) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_1 : Prepared 19 1 := Or.inr ⟨base19_1,init19_1⟩
def base19_2 : Nat := baseWord 19 2
theorem init19_2 : initialOK (boxAt 19 2) (cachedGrid 19 2) base19_2 = true ∧
    basicTree 19 2 base19_2 = true := by
  have h : (initialOK (boxAt 19 2) (cachedGrid 19 2) base19_2 &&
      basicTree 19 2 base19_2) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_2 : Prepared 19 2 := Or.inr ⟨base19_2,init19_2⟩
def base19_3 : Nat := baseWord 19 3
theorem init19_3 : initialOK (boxAt 19 3) (cachedGrid 19 3) base19_3 = true ∧
    basicTree 19 3 base19_3 = true := by
  have h : (initialOK (boxAt 19 3) (cachedGrid 19 3) base19_3 &&
      basicTree 19 3 base19_3) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_3 : Prepared 19 3 := Or.inr ⟨base19_3,init19_3⟩
def base19_4 : Nat := baseWord 19 4
theorem init19_4 : initialOK (boxAt 19 4) (cachedGrid 19 4) base19_4 = true ∧
    basicTree 19 4 base19_4 = true := by
  have h : (initialOK (boxAt 19 4) (cachedGrid 19 4) base19_4 &&
      basicTree 19 4 base19_4) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_4 : Prepared 19 4 := Or.inr ⟨base19_4,init19_4⟩
def base19_5 : Nat := baseWord 19 5
theorem init19_5 : initialOK (boxAt 19 5) (cachedGrid 19 5) base19_5 = true ∧
    basicTree 19 5 base19_5 = true := by
  have h : (initialOK (boxAt 19 5) (cachedGrid 19 5) base19_5 &&
      basicTree 19 5 base19_5) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_5 : Prepared 19 5 := Or.inr ⟨base19_5,init19_5⟩
def base19_6 : Nat := baseWord 19 6
theorem init19_6 : initialOK (boxAt 19 6) (cachedGrid 19 6) base19_6 = true ∧
    basicTree 19 6 base19_6 = true := by
  have h : (initialOK (boxAt 19 6) (cachedGrid 19 6) base19_6 &&
      basicTree 19 6 base19_6) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_6 : Prepared 19 6 := Or.inr ⟨base19_6,init19_6⟩
def base19_7 : Nat := baseWord 19 7
theorem init19_7 : initialOK (boxAt 19 7) (cachedGrid 19 7) base19_7 = true ∧
    basicTree 19 7 base19_7 = true := by
  have h : (initialOK (boxAt 19 7) (cachedGrid 19 7) base19_7 &&
      basicTree 19 7 base19_7) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_7 : Prepared 19 7 := Or.inr ⟨base19_7,init19_7⟩
def base19_8 : Nat := baseWord 19 8
theorem init19_8 : initialOK (boxAt 19 8) (cachedGrid 19 8) base19_8 = true ∧
    basicTree 19 8 base19_8 = true := by
  have h : (initialOK (boxAt 19 8) (cachedGrid 19 8) base19_8 &&
      basicTree 19 8 base19_8) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_8 : Prepared 19 8 := Or.inr ⟨base19_8,init19_8⟩
def base19_9 : Nat := baseWord 19 9
theorem init19_9 : initialOK (boxAt 19 9) (cachedGrid 19 9) base19_9 = true ∧
    basicTree 19 9 base19_9 = true := by
  have h : (initialOK (boxAt 19 9) (cachedGrid 19 9) base19_9 &&
      basicTree 19 9 base19_9) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_9 : Prepared 19 9 := Or.inr ⟨base19_9,init19_9⟩
def base19_10 : Nat := baseWord 19 10
theorem init19_10 : initialOK (boxAt 19 10) (cachedGrid 19 10) base19_10 = true ∧
    basicTree 19 10 base19_10 = true := by
  have h : (initialOK (boxAt 19 10) (cachedGrid 19 10) base19_10 &&
      basicTree 19 10 base19_10) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_10 : Prepared 19 10 := Or.inr ⟨base19_10,init19_10⟩
def base19_11 : Nat := baseWord 19 11
theorem init19_11 : initialOK (boxAt 19 11) (cachedGrid 19 11) base19_11 = true ∧
    basicTree 19 11 base19_11 = true := by
  have h : (initialOK (boxAt 19 11) (cachedGrid 19 11) base19_11 &&
      basicTree 19 11 base19_11) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_11 : Prepared 19 11 := Or.inr ⟨base19_11,init19_11⟩
def base19_12 : Nat := baseWord 19 12
theorem init19_12 : initialOK (boxAt 19 12) (cachedGrid 19 12) base19_12 = true ∧
    basicTree 19 12 base19_12 = true := by
  have h : (initialOK (boxAt 19 12) (cachedGrid 19 12) base19_12 &&
      basicTree 19 12 base19_12) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_12 : Prepared 19 12 := Or.inr ⟨base19_12,init19_12⟩
def base19_13 : Nat := baseWord 19 13
theorem init19_13 : initialOK (boxAt 19 13) (cachedGrid 19 13) base19_13 = true ∧
    basicTree 19 13 base19_13 = true := by
  have h : (initialOK (boxAt 19 13) (cachedGrid 19 13) base19_13 &&
      basicTree 19 13 base19_13) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_13 : Prepared 19 13 := Or.inr ⟨base19_13,init19_13⟩
def base19_14 : Nat := baseWord 19 14
theorem init19_14 : initialOK (boxAt 19 14) (cachedGrid 19 14) base19_14 = true ∧
    basicTree 19 14 base19_14 = true := by
  have h : (initialOK (boxAt 19 14) (cachedGrid 19 14) base19_14 &&
      basicTree 19 14 base19_14) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_14 : Prepared 19 14 := Or.inr ⟨base19_14,init19_14⟩
def base19_15 : Nat := baseWord 19 15
theorem init19_15 : initialOK (boxAt 19 15) (cachedGrid 19 15) base19_15 = true ∧
    basicTree 19 15 base19_15 = true := by
  have h : (initialOK (boxAt 19 15) (cachedGrid 19 15) base19_15 &&
      basicTree 19 15 base19_15) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_15 : Prepared 19 15 := Or.inr ⟨base19_15,init19_15⟩

end Stage8Universal.D512
