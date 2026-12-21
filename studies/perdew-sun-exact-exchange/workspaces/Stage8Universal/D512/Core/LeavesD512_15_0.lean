import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_0 : Nat := baseWord 15 0
theorem init15_0 : initialOK (boxAt 15 0) (cachedGrid 15 0) base15_0 = true ∧
    basicTree 15 0 base15_0 = true := by
  have h : (initialOK (boxAt 15 0) (cachedGrid 15 0) base15_0 &&
      basicTree 15 0 base15_0) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_0 : Prepared 15 0 := Or.inr ⟨base15_0,init15_0⟩
def base15_1 : Nat := baseWord 15 1
theorem init15_1 : initialOK (boxAt 15 1) (cachedGrid 15 1) base15_1 = true ∧
    basicTree 15 1 base15_1 = true := by
  have h : (initialOK (boxAt 15 1) (cachedGrid 15 1) base15_1 &&
      basicTree 15 1 base15_1) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_1 : Prepared 15 1 := Or.inr ⟨base15_1,init15_1⟩
def base15_2 : Nat := baseWord 15 2
theorem init15_2 : initialOK (boxAt 15 2) (cachedGrid 15 2) base15_2 = true ∧
    basicTree 15 2 base15_2 = true := by
  have h : (initialOK (boxAt 15 2) (cachedGrid 15 2) base15_2 &&
      basicTree 15 2 base15_2) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_2 : Prepared 15 2 := Or.inr ⟨base15_2,init15_2⟩
def base15_3 : Nat := baseWord 15 3
theorem init15_3 : initialOK (boxAt 15 3) (cachedGrid 15 3) base15_3 = true ∧
    basicTree 15 3 base15_3 = true := by
  have h : (initialOK (boxAt 15 3) (cachedGrid 15 3) base15_3 &&
      basicTree 15 3 base15_3) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_3 : Prepared 15 3 := Or.inr ⟨base15_3,init15_3⟩
def base15_4 : Nat := baseWord 15 4
theorem init15_4 : initialOK (boxAt 15 4) (cachedGrid 15 4) base15_4 = true ∧
    basicTree 15 4 base15_4 = true := by
  have h : (initialOK (boxAt 15 4) (cachedGrid 15 4) base15_4 &&
      basicTree 15 4 base15_4) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_4 : Prepared 15 4 := Or.inr ⟨base15_4,init15_4⟩
def base15_5 : Nat := baseWord 15 5
theorem init15_5 : initialOK (boxAt 15 5) (cachedGrid 15 5) base15_5 = true ∧
    basicTree 15 5 base15_5 = true := by
  have h : (initialOK (boxAt 15 5) (cachedGrid 15 5) base15_5 &&
      basicTree 15 5 base15_5) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_5 : Prepared 15 5 := Or.inr ⟨base15_5,init15_5⟩
def base15_6 : Nat := baseWord 15 6
theorem init15_6 : initialOK (boxAt 15 6) (cachedGrid 15 6) base15_6 = true ∧
    basicTree 15 6 base15_6 = true := by
  have h : (initialOK (boxAt 15 6) (cachedGrid 15 6) base15_6 &&
      basicTree 15 6 base15_6) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_6 : Prepared 15 6 := Or.inr ⟨base15_6,init15_6⟩
def base15_7 : Nat := baseWord 15 7
theorem init15_7 : initialOK (boxAt 15 7) (cachedGrid 15 7) base15_7 = true ∧
    basicTree 15 7 base15_7 = true := by
  have h : (initialOK (boxAt 15 7) (cachedGrid 15 7) base15_7 &&
      basicTree 15 7 base15_7) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_7 : Prepared 15 7 := Or.inr ⟨base15_7,init15_7⟩
def base15_8 : Nat := baseWord 15 8
theorem init15_8 : initialOK (boxAt 15 8) (cachedGrid 15 8) base15_8 = true ∧
    basicTree 15 8 base15_8 = true := by
  have h : (initialOK (boxAt 15 8) (cachedGrid 15 8) base15_8 &&
      basicTree 15 8 base15_8) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_8 : Prepared 15 8 := Or.inr ⟨base15_8,init15_8⟩
def base15_9 : Nat := baseWord 15 9
theorem init15_9 : initialOK (boxAt 15 9) (cachedGrid 15 9) base15_9 = true ∧
    basicTree 15 9 base15_9 = true := by
  have h : (initialOK (boxAt 15 9) (cachedGrid 15 9) base15_9 &&
      basicTree 15 9 base15_9) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_9 : Prepared 15 9 := Or.inr ⟨base15_9,init15_9⟩
def base15_10 : Nat := baseWord 15 10
theorem init15_10 : initialOK (boxAt 15 10) (cachedGrid 15 10) base15_10 = true ∧
    basicTree 15 10 base15_10 = true := by
  have h : (initialOK (boxAt 15 10) (cachedGrid 15 10) base15_10 &&
      basicTree 15 10 base15_10) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_10 : Prepared 15 10 := Or.inr ⟨base15_10,init15_10⟩
def base15_11 : Nat := baseWord 15 11
theorem init15_11 : initialOK (boxAt 15 11) (cachedGrid 15 11) base15_11 = true ∧
    basicTree 15 11 base15_11 = true := by
  have h : (initialOK (boxAt 15 11) (cachedGrid 15 11) base15_11 &&
      basicTree 15 11 base15_11) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_11 : Prepared 15 11 := Or.inr ⟨base15_11,init15_11⟩
def base15_12 : Nat := baseWord 15 12
theorem init15_12 : initialOK (boxAt 15 12) (cachedGrid 15 12) base15_12 = true ∧
    basicTree 15 12 base15_12 = true := by
  have h : (initialOK (boxAt 15 12) (cachedGrid 15 12) base15_12 &&
      basicTree 15 12 base15_12) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_12 : Prepared 15 12 := Or.inr ⟨base15_12,init15_12⟩
def base15_13 : Nat := baseWord 15 13
theorem init15_13 : initialOK (boxAt 15 13) (cachedGrid 15 13) base15_13 = true ∧
    basicTree 15 13 base15_13 = true := by
  have h : (initialOK (boxAt 15 13) (cachedGrid 15 13) base15_13 &&
      basicTree 15 13 base15_13) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_13 : Prepared 15 13 := Or.inr ⟨base15_13,init15_13⟩
def base15_14 : Nat := baseWord 15 14
theorem init15_14 : initialOK (boxAt 15 14) (cachedGrid 15 14) base15_14 = true ∧
    basicTree 15 14 base15_14 = true := by
  have h : (initialOK (boxAt 15 14) (cachedGrid 15 14) base15_14 &&
      basicTree 15 14 base15_14) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_14 : Prepared 15 14 := Or.inr ⟨base15_14,init15_14⟩
def base15_15 : Nat := baseWord 15 15
theorem init15_15 : initialOK (boxAt 15 15) (cachedGrid 15 15) base15_15 = true ∧
    basicTree 15 15 base15_15 = true := by
  have h : (initialOK (boxAt 15 15) (cachedGrid 15 15) base15_15 &&
      basicTree 15 15 base15_15) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_15 : Prepared 15 15 := Or.inr ⟨base15_15,init15_15⟩

end Stage8Universal.D512
