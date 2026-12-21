import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base39_0 : Nat := baseWord 39 0
theorem init39_0 : initialOK (boxAt 39 0) (cachedGrid 39 0) base39_0 = true ∧
    basicTree 39 0 base39_0 = true := by
  have h : (initialOK (boxAt 39 0) (cachedGrid 39 0) base39_0 &&
      basicTree 39 0 base39_0) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_0 : Prepared 39 0 := Or.inr ⟨base39_0,init39_0⟩
def base39_1 : Nat := baseWord 39 1
theorem init39_1 : initialOK (boxAt 39 1) (cachedGrid 39 1) base39_1 = true ∧
    basicTree 39 1 base39_1 = true := by
  have h : (initialOK (boxAt 39 1) (cachedGrid 39 1) base39_1 &&
      basicTree 39 1 base39_1) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_1 : Prepared 39 1 := Or.inr ⟨base39_1,init39_1⟩
def base39_2 : Nat := baseWord 39 2
theorem init39_2 : initialOK (boxAt 39 2) (cachedGrid 39 2) base39_2 = true ∧
    basicTree 39 2 base39_2 = true := by
  have h : (initialOK (boxAt 39 2) (cachedGrid 39 2) base39_2 &&
      basicTree 39 2 base39_2) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_2 : Prepared 39 2 := Or.inr ⟨base39_2,init39_2⟩
def base39_3 : Nat := baseWord 39 3
theorem init39_3 : initialOK (boxAt 39 3) (cachedGrid 39 3) base39_3 = true ∧
    basicTree 39 3 base39_3 = true := by
  have h : (initialOK (boxAt 39 3) (cachedGrid 39 3) base39_3 &&
      basicTree 39 3 base39_3) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_3 : Prepared 39 3 := Or.inr ⟨base39_3,init39_3⟩
def base39_4 : Nat := baseWord 39 4
theorem init39_4 : initialOK (boxAt 39 4) (cachedGrid 39 4) base39_4 = true ∧
    basicTree 39 4 base39_4 = true := by
  have h : (initialOK (boxAt 39 4) (cachedGrid 39 4) base39_4 &&
      basicTree 39 4 base39_4) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_4 : Prepared 39 4 := Or.inr ⟨base39_4,init39_4⟩
def base39_5 : Nat := baseWord 39 5
theorem init39_5 : initialOK (boxAt 39 5) (cachedGrid 39 5) base39_5 = true ∧
    basicTree 39 5 base39_5 = true := by
  have h : (initialOK (boxAt 39 5) (cachedGrid 39 5) base39_5 &&
      basicTree 39 5 base39_5) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_5 : Prepared 39 5 := Or.inr ⟨base39_5,init39_5⟩
def base39_6 : Nat := baseWord 39 6
theorem init39_6 : initialOK (boxAt 39 6) (cachedGrid 39 6) base39_6 = true ∧
    basicTree 39 6 base39_6 = true := by
  have h : (initialOK (boxAt 39 6) (cachedGrid 39 6) base39_6 &&
      basicTree 39 6 base39_6) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_6 : Prepared 39 6 := Or.inr ⟨base39_6,init39_6⟩
def base39_7 : Nat := baseWord 39 7
theorem init39_7 : initialOK (boxAt 39 7) (cachedGrid 39 7) base39_7 = true ∧
    basicTree 39 7 base39_7 = true := by
  have h : (initialOK (boxAt 39 7) (cachedGrid 39 7) base39_7 &&
      basicTree 39 7 base39_7) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_7 : Prepared 39 7 := Or.inr ⟨base39_7,init39_7⟩
def base39_8 : Nat := baseWord 39 8
theorem init39_8 : initialOK (boxAt 39 8) (cachedGrid 39 8) base39_8 = true ∧
    basicTree 39 8 base39_8 = true := by
  have h : (initialOK (boxAt 39 8) (cachedGrid 39 8) base39_8 &&
      basicTree 39 8 base39_8) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_8 : Prepared 39 8 := Or.inr ⟨base39_8,init39_8⟩
def base39_9 : Nat := baseWord 39 9
theorem init39_9 : initialOK (boxAt 39 9) (cachedGrid 39 9) base39_9 = true ∧
    basicTree 39 9 base39_9 = true := by
  have h : (initialOK (boxAt 39 9) (cachedGrid 39 9) base39_9 &&
      basicTree 39 9 base39_9) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_9 : Prepared 39 9 := Or.inr ⟨base39_9,init39_9⟩
def base39_10 : Nat := baseWord 39 10
theorem init39_10 : initialOK (boxAt 39 10) (cachedGrid 39 10) base39_10 = true ∧
    basicTree 39 10 base39_10 = true := by
  have h : (initialOK (boxAt 39 10) (cachedGrid 39 10) base39_10 &&
      basicTree 39 10 base39_10) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_10 : Prepared 39 10 := Or.inr ⟨base39_10,init39_10⟩
def base39_11 : Nat := baseWord 39 11
theorem init39_11 : initialOK (boxAt 39 11) (cachedGrid 39 11) base39_11 = true ∧
    basicTree 39 11 base39_11 = true := by
  have h : (initialOK (boxAt 39 11) (cachedGrid 39 11) base39_11 &&
      basicTree 39 11 base39_11) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_11 : Prepared 39 11 := Or.inr ⟨base39_11,init39_11⟩
def base39_12 : Nat := baseWord 39 12
theorem init39_12 : initialOK (boxAt 39 12) (cachedGrid 39 12) base39_12 = true ∧
    basicTree 39 12 base39_12 = true := by
  have h : (initialOK (boxAt 39 12) (cachedGrid 39 12) base39_12 &&
      basicTree 39 12 base39_12) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_12 : Prepared 39 12 := Or.inr ⟨base39_12,init39_12⟩
def base39_13 : Nat := baseWord 39 13
theorem init39_13 : initialOK (boxAt 39 13) (cachedGrid 39 13) base39_13 = true ∧
    basicTree 39 13 base39_13 = true := by
  have h : (initialOK (boxAt 39 13) (cachedGrid 39 13) base39_13 &&
      basicTree 39 13 base39_13) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_13 : Prepared 39 13 := Or.inr ⟨base39_13,init39_13⟩
def base39_14 : Nat := baseWord 39 14
theorem init39_14 : initialOK (boxAt 39 14) (cachedGrid 39 14) base39_14 = true ∧
    basicTree 39 14 base39_14 = true := by
  have h : (initialOK (boxAt 39 14) (cachedGrid 39 14) base39_14 &&
      basicTree 39 14 base39_14) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_14 : Prepared 39 14 := Or.inr ⟨base39_14,init39_14⟩
def base39_15 : Nat := baseWord 39 15
theorem init39_15 : initialOK (boxAt 39 15) (cachedGrid 39 15) base39_15 = true ∧
    basicTree 39 15 base39_15 = true := by
  have h : (initialOK (boxAt 39 15) (cachedGrid 39 15) base39_15 &&
      basicTree 39 15 base39_15) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_15 : Prepared 39 15 := Or.inr ⟨base39_15,init39_15⟩

end Stage8Universal.D512
