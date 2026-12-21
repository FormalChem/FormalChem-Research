import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base66_0 : Nat := baseWord 66 0
theorem init66_0 : initialOK (boxAt 66 0) (cachedGrid 66 0) base66_0 = true ∧
    basicTree 66 0 base66_0 = true := by
  have h : (initialOK (boxAt 66 0) (cachedGrid 66 0) base66_0 &&
      basicTree 66 0 base66_0) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_0 : Prepared 66 0 := Or.inr ⟨base66_0,init66_0⟩
def base66_1 : Nat := baseWord 66 1
theorem init66_1 : initialOK (boxAt 66 1) (cachedGrid 66 1) base66_1 = true ∧
    basicTree 66 1 base66_1 = true := by
  have h : (initialOK (boxAt 66 1) (cachedGrid 66 1) base66_1 &&
      basicTree 66 1 base66_1) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_1 : Prepared 66 1 := Or.inr ⟨base66_1,init66_1⟩
def base66_2 : Nat := baseWord 66 2
theorem init66_2 : initialOK (boxAt 66 2) (cachedGrid 66 2) base66_2 = true ∧
    basicTree 66 2 base66_2 = true := by
  have h : (initialOK (boxAt 66 2) (cachedGrid 66 2) base66_2 &&
      basicTree 66 2 base66_2) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_2 : Prepared 66 2 := Or.inr ⟨base66_2,init66_2⟩
def base66_3 : Nat := baseWord 66 3
theorem init66_3 : initialOK (boxAt 66 3) (cachedGrid 66 3) base66_3 = true ∧
    basicTree 66 3 base66_3 = true := by
  have h : (initialOK (boxAt 66 3) (cachedGrid 66 3) base66_3 &&
      basicTree 66 3 base66_3) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_3 : Prepared 66 3 := Or.inr ⟨base66_3,init66_3⟩
def base66_4 : Nat := baseWord 66 4
theorem init66_4 : initialOK (boxAt 66 4) (cachedGrid 66 4) base66_4 = true ∧
    basicTree 66 4 base66_4 = true := by
  have h : (initialOK (boxAt 66 4) (cachedGrid 66 4) base66_4 &&
      basicTree 66 4 base66_4) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_4 : Prepared 66 4 := Or.inr ⟨base66_4,init66_4⟩
def base66_5 : Nat := baseWord 66 5
theorem init66_5 : initialOK (boxAt 66 5) (cachedGrid 66 5) base66_5 = true ∧
    basicTree 66 5 base66_5 = true := by
  have h : (initialOK (boxAt 66 5) (cachedGrid 66 5) base66_5 &&
      basicTree 66 5 base66_5) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_5 : Prepared 66 5 := Or.inr ⟨base66_5,init66_5⟩
def base66_6 : Nat := baseWord 66 6
theorem init66_6 : initialOK (boxAt 66 6) (cachedGrid 66 6) base66_6 = true ∧
    basicTree 66 6 base66_6 = true := by
  have h : (initialOK (boxAt 66 6) (cachedGrid 66 6) base66_6 &&
      basicTree 66 6 base66_6) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_6 : Prepared 66 6 := Or.inr ⟨base66_6,init66_6⟩
def base66_7 : Nat := baseWord 66 7
theorem init66_7 : initialOK (boxAt 66 7) (cachedGrid 66 7) base66_7 = true ∧
    basicTree 66 7 base66_7 = true := by
  have h : (initialOK (boxAt 66 7) (cachedGrid 66 7) base66_7 &&
      basicTree 66 7 base66_7) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_7 : Prepared 66 7 := Or.inr ⟨base66_7,init66_7⟩
def base66_8 : Nat := baseWord 66 8
theorem init66_8 : initialOK (boxAt 66 8) (cachedGrid 66 8) base66_8 = true ∧
    basicTree 66 8 base66_8 = true := by
  have h : (initialOK (boxAt 66 8) (cachedGrid 66 8) base66_8 &&
      basicTree 66 8 base66_8) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_8 : Prepared 66 8 := Or.inr ⟨base66_8,init66_8⟩
def base66_9 : Nat := baseWord 66 9
theorem init66_9 : initialOK (boxAt 66 9) (cachedGrid 66 9) base66_9 = true ∧
    basicTree 66 9 base66_9 = true := by
  have h : (initialOK (boxAt 66 9) (cachedGrid 66 9) base66_9 &&
      basicTree 66 9 base66_9) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_9 : Prepared 66 9 := Or.inr ⟨base66_9,init66_9⟩
def base66_10 : Nat := baseWord 66 10
theorem init66_10 : initialOK (boxAt 66 10) (cachedGrid 66 10) base66_10 = true ∧
    basicTree 66 10 base66_10 = true := by
  have h : (initialOK (boxAt 66 10) (cachedGrid 66 10) base66_10 &&
      basicTree 66 10 base66_10) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_10 : Prepared 66 10 := Or.inr ⟨base66_10,init66_10⟩
def base66_11 : Nat := baseWord 66 11
theorem init66_11 : initialOK (boxAt 66 11) (cachedGrid 66 11) base66_11 = true ∧
    basicTree 66 11 base66_11 = true := by
  have h : (initialOK (boxAt 66 11) (cachedGrid 66 11) base66_11 &&
      basicTree 66 11 base66_11) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_11 : Prepared 66 11 := Or.inr ⟨base66_11,init66_11⟩
def base66_12 : Nat := baseWord 66 12
theorem init66_12 : initialOK (boxAt 66 12) (cachedGrid 66 12) base66_12 = true ∧
    basicTree 66 12 base66_12 = true := by
  have h : (initialOK (boxAt 66 12) (cachedGrid 66 12) base66_12 &&
      basicTree 66 12 base66_12) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_12 : Prepared 66 12 := Or.inr ⟨base66_12,init66_12⟩
def base66_13 : Nat := baseWord 66 13
theorem init66_13 : initialOK (boxAt 66 13) (cachedGrid 66 13) base66_13 = true ∧
    basicTree 66 13 base66_13 = true := by
  have h : (initialOK (boxAt 66 13) (cachedGrid 66 13) base66_13 &&
      basicTree 66 13 base66_13) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_13 : Prepared 66 13 := Or.inr ⟨base66_13,init66_13⟩
def base66_14 : Nat := baseWord 66 14
theorem init66_14 : initialOK (boxAt 66 14) (cachedGrid 66 14) base66_14 = true ∧
    basicTree 66 14 base66_14 = true := by
  have h : (initialOK (boxAt 66 14) (cachedGrid 66 14) base66_14 &&
      basicTree 66 14 base66_14) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_14 : Prepared 66 14 := Or.inr ⟨base66_14,init66_14⟩
def base66_15 : Nat := baseWord 66 15
theorem init66_15 : initialOK (boxAt 66 15) (cachedGrid 66 15) base66_15 = true ∧
    basicTree 66 15 base66_15 = true := by
  have h : (initialOK (boxAt 66 15) (cachedGrid 66 15) base66_15 &&
      basicTree 66 15 base66_15) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_15 : Prepared 66 15 := Or.inr ⟨base66_15,init66_15⟩

end Stage8Universal.D512
