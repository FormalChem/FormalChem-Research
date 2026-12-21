import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base41_0 : Nat := baseWord 41 0
theorem init41_0 : initialOK (boxAt 41 0) (cachedGrid 41 0) base41_0 = true ∧
    basicTree 41 0 base41_0 = true := by
  have h : (initialOK (boxAt 41 0) (cachedGrid 41 0) base41_0 &&
      basicTree 41 0 base41_0) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_0 : Prepared 41 0 := Or.inr ⟨base41_0,init41_0⟩
def base41_1 : Nat := baseWord 41 1
theorem init41_1 : initialOK (boxAt 41 1) (cachedGrid 41 1) base41_1 = true ∧
    basicTree 41 1 base41_1 = true := by
  have h : (initialOK (boxAt 41 1) (cachedGrid 41 1) base41_1 &&
      basicTree 41 1 base41_1) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_1 : Prepared 41 1 := Or.inr ⟨base41_1,init41_1⟩
def base41_2 : Nat := baseWord 41 2
theorem init41_2 : initialOK (boxAt 41 2) (cachedGrid 41 2) base41_2 = true ∧
    basicTree 41 2 base41_2 = true := by
  have h : (initialOK (boxAt 41 2) (cachedGrid 41 2) base41_2 &&
      basicTree 41 2 base41_2) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_2 : Prepared 41 2 := Or.inr ⟨base41_2,init41_2⟩
def base41_3 : Nat := baseWord 41 3
theorem init41_3 : initialOK (boxAt 41 3) (cachedGrid 41 3) base41_3 = true ∧
    basicTree 41 3 base41_3 = true := by
  have h : (initialOK (boxAt 41 3) (cachedGrid 41 3) base41_3 &&
      basicTree 41 3 base41_3) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_3 : Prepared 41 3 := Or.inr ⟨base41_3,init41_3⟩
def base41_4 : Nat := baseWord 41 4
theorem init41_4 : initialOK (boxAt 41 4) (cachedGrid 41 4) base41_4 = true ∧
    basicTree 41 4 base41_4 = true := by
  have h : (initialOK (boxAt 41 4) (cachedGrid 41 4) base41_4 &&
      basicTree 41 4 base41_4) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_4 : Prepared 41 4 := Or.inr ⟨base41_4,init41_4⟩
def base41_5 : Nat := baseWord 41 5
theorem init41_5 : initialOK (boxAt 41 5) (cachedGrid 41 5) base41_5 = true ∧
    basicTree 41 5 base41_5 = true := by
  have h : (initialOK (boxAt 41 5) (cachedGrid 41 5) base41_5 &&
      basicTree 41 5 base41_5) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_5 : Prepared 41 5 := Or.inr ⟨base41_5,init41_5⟩
def base41_6 : Nat := baseWord 41 6
theorem init41_6 : initialOK (boxAt 41 6) (cachedGrid 41 6) base41_6 = true ∧
    basicTree 41 6 base41_6 = true := by
  have h : (initialOK (boxAt 41 6) (cachedGrid 41 6) base41_6 &&
      basicTree 41 6 base41_6) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_6 : Prepared 41 6 := Or.inr ⟨base41_6,init41_6⟩
def base41_7 : Nat := baseWord 41 7
theorem init41_7 : initialOK (boxAt 41 7) (cachedGrid 41 7) base41_7 = true ∧
    basicTree 41 7 base41_7 = true := by
  have h : (initialOK (boxAt 41 7) (cachedGrid 41 7) base41_7 &&
      basicTree 41 7 base41_7) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_7 : Prepared 41 7 := Or.inr ⟨base41_7,init41_7⟩
def base41_8 : Nat := baseWord 41 8
theorem init41_8 : initialOK (boxAt 41 8) (cachedGrid 41 8) base41_8 = true ∧
    basicTree 41 8 base41_8 = true := by
  have h : (initialOK (boxAt 41 8) (cachedGrid 41 8) base41_8 &&
      basicTree 41 8 base41_8) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_8 : Prepared 41 8 := Or.inr ⟨base41_8,init41_8⟩
def base41_9 : Nat := baseWord 41 9
theorem init41_9 : initialOK (boxAt 41 9) (cachedGrid 41 9) base41_9 = true ∧
    basicTree 41 9 base41_9 = true := by
  have h : (initialOK (boxAt 41 9) (cachedGrid 41 9) base41_9 &&
      basicTree 41 9 base41_9) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_9 : Prepared 41 9 := Or.inr ⟨base41_9,init41_9⟩
def base41_10 : Nat := baseWord 41 10
theorem init41_10 : initialOK (boxAt 41 10) (cachedGrid 41 10) base41_10 = true ∧
    basicTree 41 10 base41_10 = true := by
  have h : (initialOK (boxAt 41 10) (cachedGrid 41 10) base41_10 &&
      basicTree 41 10 base41_10) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_10 : Prepared 41 10 := Or.inr ⟨base41_10,init41_10⟩
def base41_11 : Nat := baseWord 41 11
theorem init41_11 : initialOK (boxAt 41 11) (cachedGrid 41 11) base41_11 = true ∧
    basicTree 41 11 base41_11 = true := by
  have h : (initialOK (boxAt 41 11) (cachedGrid 41 11) base41_11 &&
      basicTree 41 11 base41_11) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_11 : Prepared 41 11 := Or.inr ⟨base41_11,init41_11⟩
def base41_12 : Nat := baseWord 41 12
theorem init41_12 : initialOK (boxAt 41 12) (cachedGrid 41 12) base41_12 = true ∧
    basicTree 41 12 base41_12 = true := by
  have h : (initialOK (boxAt 41 12) (cachedGrid 41 12) base41_12 &&
      basicTree 41 12 base41_12) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_12 : Prepared 41 12 := Or.inr ⟨base41_12,init41_12⟩
def base41_13 : Nat := baseWord 41 13
theorem init41_13 : initialOK (boxAt 41 13) (cachedGrid 41 13) base41_13 = true ∧
    basicTree 41 13 base41_13 = true := by
  have h : (initialOK (boxAt 41 13) (cachedGrid 41 13) base41_13 &&
      basicTree 41 13 base41_13) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_13 : Prepared 41 13 := Or.inr ⟨base41_13,init41_13⟩
def base41_14 : Nat := baseWord 41 14
theorem init41_14 : initialOK (boxAt 41 14) (cachedGrid 41 14) base41_14 = true ∧
    basicTree 41 14 base41_14 = true := by
  have h : (initialOK (boxAt 41 14) (cachedGrid 41 14) base41_14 &&
      basicTree 41 14 base41_14) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_14 : Prepared 41 14 := Or.inr ⟨base41_14,init41_14⟩
def base41_15 : Nat := baseWord 41 15
theorem init41_15 : initialOK (boxAt 41 15) (cachedGrid 41 15) base41_15 = true ∧
    basicTree 41 15 base41_15 = true := by
  have h : (initialOK (boxAt 41 15) (cachedGrid 41 15) base41_15 &&
      basicTree 41 15 base41_15) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_15 : Prepared 41 15 := Or.inr ⟨base41_15,init41_15⟩

end Stage8Universal.D512
