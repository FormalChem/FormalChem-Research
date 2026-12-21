import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base55_0 : Nat := baseWord 55 0
theorem init55_0 : initialOK (boxAt 55 0) (cachedGrid 55 0) base55_0 = true ∧
    basicTree 55 0 base55_0 = true := by
  have h : (initialOK (boxAt 55 0) (cachedGrid 55 0) base55_0 &&
      basicTree 55 0 base55_0) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_0 : Prepared 55 0 := Or.inr ⟨base55_0,init55_0⟩
def base55_1 : Nat := baseWord 55 1
theorem init55_1 : initialOK (boxAt 55 1) (cachedGrid 55 1) base55_1 = true ∧
    basicTree 55 1 base55_1 = true := by
  have h : (initialOK (boxAt 55 1) (cachedGrid 55 1) base55_1 &&
      basicTree 55 1 base55_1) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_1 : Prepared 55 1 := Or.inr ⟨base55_1,init55_1⟩
def base55_2 : Nat := baseWord 55 2
theorem init55_2 : initialOK (boxAt 55 2) (cachedGrid 55 2) base55_2 = true ∧
    basicTree 55 2 base55_2 = true := by
  have h : (initialOK (boxAt 55 2) (cachedGrid 55 2) base55_2 &&
      basicTree 55 2 base55_2) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_2 : Prepared 55 2 := Or.inr ⟨base55_2,init55_2⟩
def base55_3 : Nat := baseWord 55 3
theorem init55_3 : initialOK (boxAt 55 3) (cachedGrid 55 3) base55_3 = true ∧
    basicTree 55 3 base55_3 = true := by
  have h : (initialOK (boxAt 55 3) (cachedGrid 55 3) base55_3 &&
      basicTree 55 3 base55_3) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_3 : Prepared 55 3 := Or.inr ⟨base55_3,init55_3⟩
def base55_4 : Nat := baseWord 55 4
theorem init55_4 : initialOK (boxAt 55 4) (cachedGrid 55 4) base55_4 = true ∧
    basicTree 55 4 base55_4 = true := by
  have h : (initialOK (boxAt 55 4) (cachedGrid 55 4) base55_4 &&
      basicTree 55 4 base55_4) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_4 : Prepared 55 4 := Or.inr ⟨base55_4,init55_4⟩
def base55_5 : Nat := baseWord 55 5
theorem init55_5 : initialOK (boxAt 55 5) (cachedGrid 55 5) base55_5 = true ∧
    basicTree 55 5 base55_5 = true := by
  have h : (initialOK (boxAt 55 5) (cachedGrid 55 5) base55_5 &&
      basicTree 55 5 base55_5) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_5 : Prepared 55 5 := Or.inr ⟨base55_5,init55_5⟩
def base55_6 : Nat := baseWord 55 6
theorem init55_6 : initialOK (boxAt 55 6) (cachedGrid 55 6) base55_6 = true ∧
    basicTree 55 6 base55_6 = true := by
  have h : (initialOK (boxAt 55 6) (cachedGrid 55 6) base55_6 &&
      basicTree 55 6 base55_6) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_6 : Prepared 55 6 := Or.inr ⟨base55_6,init55_6⟩
def base55_7 : Nat := baseWord 55 7
theorem init55_7 : initialOK (boxAt 55 7) (cachedGrid 55 7) base55_7 = true ∧
    basicTree 55 7 base55_7 = true := by
  have h : (initialOK (boxAt 55 7) (cachedGrid 55 7) base55_7 &&
      basicTree 55 7 base55_7) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_7 : Prepared 55 7 := Or.inr ⟨base55_7,init55_7⟩
def base55_8 : Nat := baseWord 55 8
theorem init55_8 : initialOK (boxAt 55 8) (cachedGrid 55 8) base55_8 = true ∧
    basicTree 55 8 base55_8 = true := by
  have h : (initialOK (boxAt 55 8) (cachedGrid 55 8) base55_8 &&
      basicTree 55 8 base55_8) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_8 : Prepared 55 8 := Or.inr ⟨base55_8,init55_8⟩
def base55_9 : Nat := baseWord 55 9
theorem init55_9 : initialOK (boxAt 55 9) (cachedGrid 55 9) base55_9 = true ∧
    basicTree 55 9 base55_9 = true := by
  have h : (initialOK (boxAt 55 9) (cachedGrid 55 9) base55_9 &&
      basicTree 55 9 base55_9) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_9 : Prepared 55 9 := Or.inr ⟨base55_9,init55_9⟩
def base55_10 : Nat := baseWord 55 10
theorem init55_10 : initialOK (boxAt 55 10) (cachedGrid 55 10) base55_10 = true ∧
    basicTree 55 10 base55_10 = true := by
  have h : (initialOK (boxAt 55 10) (cachedGrid 55 10) base55_10 &&
      basicTree 55 10 base55_10) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_10 : Prepared 55 10 := Or.inr ⟨base55_10,init55_10⟩
def base55_11 : Nat := baseWord 55 11
theorem init55_11 : initialOK (boxAt 55 11) (cachedGrid 55 11) base55_11 = true ∧
    basicTree 55 11 base55_11 = true := by
  have h : (initialOK (boxAt 55 11) (cachedGrid 55 11) base55_11 &&
      basicTree 55 11 base55_11) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_11 : Prepared 55 11 := Or.inr ⟨base55_11,init55_11⟩
def base55_12 : Nat := baseWord 55 12
theorem init55_12 : initialOK (boxAt 55 12) (cachedGrid 55 12) base55_12 = true ∧
    basicTree 55 12 base55_12 = true := by
  have h : (initialOK (boxAt 55 12) (cachedGrid 55 12) base55_12 &&
      basicTree 55 12 base55_12) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_12 : Prepared 55 12 := Or.inr ⟨base55_12,init55_12⟩
def base55_13 : Nat := baseWord 55 13
theorem init55_13 : initialOK (boxAt 55 13) (cachedGrid 55 13) base55_13 = true ∧
    basicTree 55 13 base55_13 = true := by
  have h : (initialOK (boxAt 55 13) (cachedGrid 55 13) base55_13 &&
      basicTree 55 13 base55_13) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_13 : Prepared 55 13 := Or.inr ⟨base55_13,init55_13⟩
def base55_14 : Nat := baseWord 55 14
theorem init55_14 : initialOK (boxAt 55 14) (cachedGrid 55 14) base55_14 = true ∧
    basicTree 55 14 base55_14 = true := by
  have h : (initialOK (boxAt 55 14) (cachedGrid 55 14) base55_14 &&
      basicTree 55 14 base55_14) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_14 : Prepared 55 14 := Or.inr ⟨base55_14,init55_14⟩
def base55_15 : Nat := baseWord 55 15
theorem init55_15 : initialOK (boxAt 55 15) (cachedGrid 55 15) base55_15 = true ∧
    basicTree 55 15 base55_15 = true := by
  have h : (initialOK (boxAt 55 15) (cachedGrid 55 15) base55_15 &&
      basicTree 55 15 base55_15) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_15 : Prepared 55 15 := Or.inr ⟨base55_15,init55_15⟩

end Stage8Universal.D512
