import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base61_0 : Nat := baseWord 61 0
theorem init61_0 : initialOK (boxAt 61 0) (cachedGrid 61 0) base61_0 = true ∧
    basicTree 61 0 base61_0 = true := by
  have h : (initialOK (boxAt 61 0) (cachedGrid 61 0) base61_0 &&
      basicTree 61 0 base61_0) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_0 : Prepared 61 0 := Or.inr ⟨base61_0,init61_0⟩
def base61_1 : Nat := baseWord 61 1
theorem init61_1 : initialOK (boxAt 61 1) (cachedGrid 61 1) base61_1 = true ∧
    basicTree 61 1 base61_1 = true := by
  have h : (initialOK (boxAt 61 1) (cachedGrid 61 1) base61_1 &&
      basicTree 61 1 base61_1) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_1 : Prepared 61 1 := Or.inr ⟨base61_1,init61_1⟩
def base61_2 : Nat := baseWord 61 2
theorem init61_2 : initialOK (boxAt 61 2) (cachedGrid 61 2) base61_2 = true ∧
    basicTree 61 2 base61_2 = true := by
  have h : (initialOK (boxAt 61 2) (cachedGrid 61 2) base61_2 &&
      basicTree 61 2 base61_2) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_2 : Prepared 61 2 := Or.inr ⟨base61_2,init61_2⟩
def base61_3 : Nat := baseWord 61 3
theorem init61_3 : initialOK (boxAt 61 3) (cachedGrid 61 3) base61_3 = true ∧
    basicTree 61 3 base61_3 = true := by
  have h : (initialOK (boxAt 61 3) (cachedGrid 61 3) base61_3 &&
      basicTree 61 3 base61_3) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_3 : Prepared 61 3 := Or.inr ⟨base61_3,init61_3⟩
def base61_4 : Nat := baseWord 61 4
theorem init61_4 : initialOK (boxAt 61 4) (cachedGrid 61 4) base61_4 = true ∧
    basicTree 61 4 base61_4 = true := by
  have h : (initialOK (boxAt 61 4) (cachedGrid 61 4) base61_4 &&
      basicTree 61 4 base61_4) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_4 : Prepared 61 4 := Or.inr ⟨base61_4,init61_4⟩
def base61_5 : Nat := baseWord 61 5
theorem init61_5 : initialOK (boxAt 61 5) (cachedGrid 61 5) base61_5 = true ∧
    basicTree 61 5 base61_5 = true := by
  have h : (initialOK (boxAt 61 5) (cachedGrid 61 5) base61_5 &&
      basicTree 61 5 base61_5) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_5 : Prepared 61 5 := Or.inr ⟨base61_5,init61_5⟩
def base61_6 : Nat := baseWord 61 6
theorem init61_6 : initialOK (boxAt 61 6) (cachedGrid 61 6) base61_6 = true ∧
    basicTree 61 6 base61_6 = true := by
  have h : (initialOK (boxAt 61 6) (cachedGrid 61 6) base61_6 &&
      basicTree 61 6 base61_6) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_6 : Prepared 61 6 := Or.inr ⟨base61_6,init61_6⟩
def base61_7 : Nat := baseWord 61 7
theorem init61_7 : initialOK (boxAt 61 7) (cachedGrid 61 7) base61_7 = true ∧
    basicTree 61 7 base61_7 = true := by
  have h : (initialOK (boxAt 61 7) (cachedGrid 61 7) base61_7 &&
      basicTree 61 7 base61_7) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_7 : Prepared 61 7 := Or.inr ⟨base61_7,init61_7⟩
def base61_8 : Nat := baseWord 61 8
theorem init61_8 : initialOK (boxAt 61 8) (cachedGrid 61 8) base61_8 = true ∧
    basicTree 61 8 base61_8 = true := by
  have h : (initialOK (boxAt 61 8) (cachedGrid 61 8) base61_8 &&
      basicTree 61 8 base61_8) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_8 : Prepared 61 8 := Or.inr ⟨base61_8,init61_8⟩
def base61_9 : Nat := baseWord 61 9
theorem init61_9 : initialOK (boxAt 61 9) (cachedGrid 61 9) base61_9 = true ∧
    basicTree 61 9 base61_9 = true := by
  have h : (initialOK (boxAt 61 9) (cachedGrid 61 9) base61_9 &&
      basicTree 61 9 base61_9) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_9 : Prepared 61 9 := Or.inr ⟨base61_9,init61_9⟩
def base61_10 : Nat := baseWord 61 10
theorem init61_10 : initialOK (boxAt 61 10) (cachedGrid 61 10) base61_10 = true ∧
    basicTree 61 10 base61_10 = true := by
  have h : (initialOK (boxAt 61 10) (cachedGrid 61 10) base61_10 &&
      basicTree 61 10 base61_10) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_10 : Prepared 61 10 := Or.inr ⟨base61_10,init61_10⟩
def base61_11 : Nat := baseWord 61 11
theorem init61_11 : initialOK (boxAt 61 11) (cachedGrid 61 11) base61_11 = true ∧
    basicTree 61 11 base61_11 = true := by
  have h : (initialOK (boxAt 61 11) (cachedGrid 61 11) base61_11 &&
      basicTree 61 11 base61_11) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_11 : Prepared 61 11 := Or.inr ⟨base61_11,init61_11⟩
def base61_12 : Nat := baseWord 61 12
theorem init61_12 : initialOK (boxAt 61 12) (cachedGrid 61 12) base61_12 = true ∧
    basicTree 61 12 base61_12 = true := by
  have h : (initialOK (boxAt 61 12) (cachedGrid 61 12) base61_12 &&
      basicTree 61 12 base61_12) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_12 : Prepared 61 12 := Or.inr ⟨base61_12,init61_12⟩
def base61_13 : Nat := baseWord 61 13
theorem init61_13 : initialOK (boxAt 61 13) (cachedGrid 61 13) base61_13 = true ∧
    basicTree 61 13 base61_13 = true := by
  have h : (initialOK (boxAt 61 13) (cachedGrid 61 13) base61_13 &&
      basicTree 61 13 base61_13) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_13 : Prepared 61 13 := Or.inr ⟨base61_13,init61_13⟩
def base61_14 : Nat := baseWord 61 14
theorem init61_14 : initialOK (boxAt 61 14) (cachedGrid 61 14) base61_14 = true ∧
    basicTree 61 14 base61_14 = true := by
  have h : (initialOK (boxAt 61 14) (cachedGrid 61 14) base61_14 &&
      basicTree 61 14 base61_14) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_14 : Prepared 61 14 := Or.inr ⟨base61_14,init61_14⟩
def base61_15 : Nat := baseWord 61 15
theorem init61_15 : initialOK (boxAt 61 15) (cachedGrid 61 15) base61_15 = true ∧
    basicTree 61 15 base61_15 = true := by
  have h : (initialOK (boxAt 61 15) (cachedGrid 61 15) base61_15 &&
      basicTree 61 15 base61_15) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_15 : Prepared 61 15 := Or.inr ⟨base61_15,init61_15⟩

end Stage8Universal.D512
