import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_0 : Nat := baseWord 23 0
theorem init23_0 : initialOK (boxAt 23 0) (cachedGrid 23 0) base23_0 = true ∧
    basicTree 23 0 base23_0 = true := by
  have h : (initialOK (boxAt 23 0) (cachedGrid 23 0) base23_0 &&
      basicTree 23 0 base23_0) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_0 : Prepared 23 0 := Or.inr ⟨base23_0,init23_0⟩
def base23_1 : Nat := baseWord 23 1
theorem init23_1 : initialOK (boxAt 23 1) (cachedGrid 23 1) base23_1 = true ∧
    basicTree 23 1 base23_1 = true := by
  have h : (initialOK (boxAt 23 1) (cachedGrid 23 1) base23_1 &&
      basicTree 23 1 base23_1) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_1 : Prepared 23 1 := Or.inr ⟨base23_1,init23_1⟩
def base23_2 : Nat := baseWord 23 2
theorem init23_2 : initialOK (boxAt 23 2) (cachedGrid 23 2) base23_2 = true ∧
    basicTree 23 2 base23_2 = true := by
  have h : (initialOK (boxAt 23 2) (cachedGrid 23 2) base23_2 &&
      basicTree 23 2 base23_2) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_2 : Prepared 23 2 := Or.inr ⟨base23_2,init23_2⟩
def base23_3 : Nat := baseWord 23 3
theorem init23_3 : initialOK (boxAt 23 3) (cachedGrid 23 3) base23_3 = true ∧
    basicTree 23 3 base23_3 = true := by
  have h : (initialOK (boxAt 23 3) (cachedGrid 23 3) base23_3 &&
      basicTree 23 3 base23_3) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_3 : Prepared 23 3 := Or.inr ⟨base23_3,init23_3⟩
def base23_4 : Nat := baseWord 23 4
theorem init23_4 : initialOK (boxAt 23 4) (cachedGrid 23 4) base23_4 = true ∧
    basicTree 23 4 base23_4 = true := by
  have h : (initialOK (boxAt 23 4) (cachedGrid 23 4) base23_4 &&
      basicTree 23 4 base23_4) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_4 : Prepared 23 4 := Or.inr ⟨base23_4,init23_4⟩
def base23_5 : Nat := baseWord 23 5
theorem init23_5 : initialOK (boxAt 23 5) (cachedGrid 23 5) base23_5 = true ∧
    basicTree 23 5 base23_5 = true := by
  have h : (initialOK (boxAt 23 5) (cachedGrid 23 5) base23_5 &&
      basicTree 23 5 base23_5) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_5 : Prepared 23 5 := Or.inr ⟨base23_5,init23_5⟩
def base23_6 : Nat := baseWord 23 6
theorem init23_6 : initialOK (boxAt 23 6) (cachedGrid 23 6) base23_6 = true ∧
    basicTree 23 6 base23_6 = true := by
  have h : (initialOK (boxAt 23 6) (cachedGrid 23 6) base23_6 &&
      basicTree 23 6 base23_6) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_6 : Prepared 23 6 := Or.inr ⟨base23_6,init23_6⟩
def base23_7 : Nat := baseWord 23 7
theorem init23_7 : initialOK (boxAt 23 7) (cachedGrid 23 7) base23_7 = true ∧
    basicTree 23 7 base23_7 = true := by
  have h : (initialOK (boxAt 23 7) (cachedGrid 23 7) base23_7 &&
      basicTree 23 7 base23_7) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_7 : Prepared 23 7 := Or.inr ⟨base23_7,init23_7⟩
def base23_8 : Nat := baseWord 23 8
theorem init23_8 : initialOK (boxAt 23 8) (cachedGrid 23 8) base23_8 = true ∧
    basicTree 23 8 base23_8 = true := by
  have h : (initialOK (boxAt 23 8) (cachedGrid 23 8) base23_8 &&
      basicTree 23 8 base23_8) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_8 : Prepared 23 8 := Or.inr ⟨base23_8,init23_8⟩
def base23_9 : Nat := baseWord 23 9
theorem init23_9 : initialOK (boxAt 23 9) (cachedGrid 23 9) base23_9 = true ∧
    basicTree 23 9 base23_9 = true := by
  have h : (initialOK (boxAt 23 9) (cachedGrid 23 9) base23_9 &&
      basicTree 23 9 base23_9) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_9 : Prepared 23 9 := Or.inr ⟨base23_9,init23_9⟩
def base23_10 : Nat := baseWord 23 10
theorem init23_10 : initialOK (boxAt 23 10) (cachedGrid 23 10) base23_10 = true ∧
    basicTree 23 10 base23_10 = true := by
  have h : (initialOK (boxAt 23 10) (cachedGrid 23 10) base23_10 &&
      basicTree 23 10 base23_10) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_10 : Prepared 23 10 := Or.inr ⟨base23_10,init23_10⟩
def base23_11 : Nat := baseWord 23 11
theorem init23_11 : initialOK (boxAt 23 11) (cachedGrid 23 11) base23_11 = true ∧
    basicTree 23 11 base23_11 = true := by
  have h : (initialOK (boxAt 23 11) (cachedGrid 23 11) base23_11 &&
      basicTree 23 11 base23_11) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_11 : Prepared 23 11 := Or.inr ⟨base23_11,init23_11⟩
def base23_12 : Nat := baseWord 23 12
theorem init23_12 : initialOK (boxAt 23 12) (cachedGrid 23 12) base23_12 = true ∧
    basicTree 23 12 base23_12 = true := by
  have h : (initialOK (boxAt 23 12) (cachedGrid 23 12) base23_12 &&
      basicTree 23 12 base23_12) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_12 : Prepared 23 12 := Or.inr ⟨base23_12,init23_12⟩
def base23_13 : Nat := baseWord 23 13
theorem init23_13 : initialOK (boxAt 23 13) (cachedGrid 23 13) base23_13 = true ∧
    basicTree 23 13 base23_13 = true := by
  have h : (initialOK (boxAt 23 13) (cachedGrid 23 13) base23_13 &&
      basicTree 23 13 base23_13) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_13 : Prepared 23 13 := Or.inr ⟨base23_13,init23_13⟩
def base23_14 : Nat := baseWord 23 14
theorem init23_14 : initialOK (boxAt 23 14) (cachedGrid 23 14) base23_14 = true ∧
    basicTree 23 14 base23_14 = true := by
  have h : (initialOK (boxAt 23 14) (cachedGrid 23 14) base23_14 &&
      basicTree 23 14 base23_14) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_14 : Prepared 23 14 := Or.inr ⟨base23_14,init23_14⟩
def base23_15 : Nat := baseWord 23 15
theorem init23_15 : initialOK (boxAt 23 15) (cachedGrid 23 15) base23_15 = true ∧
    basicTree 23 15 base23_15 = true := by
  have h : (initialOK (boxAt 23 15) (cachedGrid 23 15) base23_15 &&
      basicTree 23 15 base23_15) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_15 : Prepared 23 15 := Or.inr ⟨base23_15,init23_15⟩

end Stage8Universal.D512
