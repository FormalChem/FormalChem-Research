import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base38_0 : Nat := baseWord 38 0
theorem init38_0 : initialOK (boxAt 38 0) (cachedGrid 38 0) base38_0 = true ∧
    basicTree 38 0 base38_0 = true := by
  have h : (initialOK (boxAt 38 0) (cachedGrid 38 0) base38_0 &&
      basicTree 38 0 base38_0) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_0 : Prepared 38 0 := Or.inr ⟨base38_0,init38_0⟩
def base38_1 : Nat := baseWord 38 1
theorem init38_1 : initialOK (boxAt 38 1) (cachedGrid 38 1) base38_1 = true ∧
    basicTree 38 1 base38_1 = true := by
  have h : (initialOK (boxAt 38 1) (cachedGrid 38 1) base38_1 &&
      basicTree 38 1 base38_1) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_1 : Prepared 38 1 := Or.inr ⟨base38_1,init38_1⟩
def base38_2 : Nat := baseWord 38 2
theorem init38_2 : initialOK (boxAt 38 2) (cachedGrid 38 2) base38_2 = true ∧
    basicTree 38 2 base38_2 = true := by
  have h : (initialOK (boxAt 38 2) (cachedGrid 38 2) base38_2 &&
      basicTree 38 2 base38_2) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_2 : Prepared 38 2 := Or.inr ⟨base38_2,init38_2⟩
def base38_3 : Nat := baseWord 38 3
theorem init38_3 : initialOK (boxAt 38 3) (cachedGrid 38 3) base38_3 = true ∧
    basicTree 38 3 base38_3 = true := by
  have h : (initialOK (boxAt 38 3) (cachedGrid 38 3) base38_3 &&
      basicTree 38 3 base38_3) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_3 : Prepared 38 3 := Or.inr ⟨base38_3,init38_3⟩
def base38_4 : Nat := baseWord 38 4
theorem init38_4 : initialOK (boxAt 38 4) (cachedGrid 38 4) base38_4 = true ∧
    basicTree 38 4 base38_4 = true := by
  have h : (initialOK (boxAt 38 4) (cachedGrid 38 4) base38_4 &&
      basicTree 38 4 base38_4) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_4 : Prepared 38 4 := Or.inr ⟨base38_4,init38_4⟩
def base38_5 : Nat := baseWord 38 5
theorem init38_5 : initialOK (boxAt 38 5) (cachedGrid 38 5) base38_5 = true ∧
    basicTree 38 5 base38_5 = true := by
  have h : (initialOK (boxAt 38 5) (cachedGrid 38 5) base38_5 &&
      basicTree 38 5 base38_5) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_5 : Prepared 38 5 := Or.inr ⟨base38_5,init38_5⟩
def base38_6 : Nat := baseWord 38 6
theorem init38_6 : initialOK (boxAt 38 6) (cachedGrid 38 6) base38_6 = true ∧
    basicTree 38 6 base38_6 = true := by
  have h : (initialOK (boxAt 38 6) (cachedGrid 38 6) base38_6 &&
      basicTree 38 6 base38_6) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_6 : Prepared 38 6 := Or.inr ⟨base38_6,init38_6⟩
def base38_7 : Nat := baseWord 38 7
theorem init38_7 : initialOK (boxAt 38 7) (cachedGrid 38 7) base38_7 = true ∧
    basicTree 38 7 base38_7 = true := by
  have h : (initialOK (boxAt 38 7) (cachedGrid 38 7) base38_7 &&
      basicTree 38 7 base38_7) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_7 : Prepared 38 7 := Or.inr ⟨base38_7,init38_7⟩
def base38_8 : Nat := baseWord 38 8
theorem init38_8 : initialOK (boxAt 38 8) (cachedGrid 38 8) base38_8 = true ∧
    basicTree 38 8 base38_8 = true := by
  have h : (initialOK (boxAt 38 8) (cachedGrid 38 8) base38_8 &&
      basicTree 38 8 base38_8) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_8 : Prepared 38 8 := Or.inr ⟨base38_8,init38_8⟩
def base38_9 : Nat := baseWord 38 9
theorem init38_9 : initialOK (boxAt 38 9) (cachedGrid 38 9) base38_9 = true ∧
    basicTree 38 9 base38_9 = true := by
  have h : (initialOK (boxAt 38 9) (cachedGrid 38 9) base38_9 &&
      basicTree 38 9 base38_9) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_9 : Prepared 38 9 := Or.inr ⟨base38_9,init38_9⟩
def base38_10 : Nat := baseWord 38 10
theorem init38_10 : initialOK (boxAt 38 10) (cachedGrid 38 10) base38_10 = true ∧
    basicTree 38 10 base38_10 = true := by
  have h : (initialOK (boxAt 38 10) (cachedGrid 38 10) base38_10 &&
      basicTree 38 10 base38_10) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_10 : Prepared 38 10 := Or.inr ⟨base38_10,init38_10⟩
def base38_11 : Nat := baseWord 38 11
theorem init38_11 : initialOK (boxAt 38 11) (cachedGrid 38 11) base38_11 = true ∧
    basicTree 38 11 base38_11 = true := by
  have h : (initialOK (boxAt 38 11) (cachedGrid 38 11) base38_11 &&
      basicTree 38 11 base38_11) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_11 : Prepared 38 11 := Or.inr ⟨base38_11,init38_11⟩
def base38_12 : Nat := baseWord 38 12
theorem init38_12 : initialOK (boxAt 38 12) (cachedGrid 38 12) base38_12 = true ∧
    basicTree 38 12 base38_12 = true := by
  have h : (initialOK (boxAt 38 12) (cachedGrid 38 12) base38_12 &&
      basicTree 38 12 base38_12) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_12 : Prepared 38 12 := Or.inr ⟨base38_12,init38_12⟩
def base38_13 : Nat := baseWord 38 13
theorem init38_13 : initialOK (boxAt 38 13) (cachedGrid 38 13) base38_13 = true ∧
    basicTree 38 13 base38_13 = true := by
  have h : (initialOK (boxAt 38 13) (cachedGrid 38 13) base38_13 &&
      basicTree 38 13 base38_13) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_13 : Prepared 38 13 := Or.inr ⟨base38_13,init38_13⟩
def base38_14 : Nat := baseWord 38 14
theorem init38_14 : initialOK (boxAt 38 14) (cachedGrid 38 14) base38_14 = true ∧
    basicTree 38 14 base38_14 = true := by
  have h : (initialOK (boxAt 38 14) (cachedGrid 38 14) base38_14 &&
      basicTree 38 14 base38_14) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_14 : Prepared 38 14 := Or.inr ⟨base38_14,init38_14⟩
def base38_15 : Nat := baseWord 38 15
theorem init38_15 : initialOK (boxAt 38 15) (cachedGrid 38 15) base38_15 = true ∧
    basicTree 38 15 base38_15 = true := by
  have h : (initialOK (boxAt 38 15) (cachedGrid 38 15) base38_15 &&
      basicTree 38 15 base38_15) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_15 : Prepared 38 15 := Or.inr ⟨base38_15,init38_15⟩

end Stage8Universal.D512
