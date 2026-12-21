import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base71_0 : Nat := baseWord 71 0
theorem init71_0 : initialOK (boxAt 71 0) (cachedGrid 71 0) base71_0 = true ∧
    basicTree 71 0 base71_0 = true := by
  have h : (initialOK (boxAt 71 0) (cachedGrid 71 0) base71_0 &&
      basicTree 71 0 base71_0) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_0 : Prepared 71 0 := Or.inr ⟨base71_0,init71_0⟩
def base71_1 : Nat := baseWord 71 1
theorem init71_1 : initialOK (boxAt 71 1) (cachedGrid 71 1) base71_1 = true ∧
    basicTree 71 1 base71_1 = true := by
  have h : (initialOK (boxAt 71 1) (cachedGrid 71 1) base71_1 &&
      basicTree 71 1 base71_1) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_1 : Prepared 71 1 := Or.inr ⟨base71_1,init71_1⟩
def base71_2 : Nat := baseWord 71 2
theorem init71_2 : initialOK (boxAt 71 2) (cachedGrid 71 2) base71_2 = true ∧
    basicTree 71 2 base71_2 = true := by
  have h : (initialOK (boxAt 71 2) (cachedGrid 71 2) base71_2 &&
      basicTree 71 2 base71_2) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_2 : Prepared 71 2 := Or.inr ⟨base71_2,init71_2⟩
def base71_3 : Nat := baseWord 71 3
theorem init71_3 : initialOK (boxAt 71 3) (cachedGrid 71 3) base71_3 = true ∧
    basicTree 71 3 base71_3 = true := by
  have h : (initialOK (boxAt 71 3) (cachedGrid 71 3) base71_3 &&
      basicTree 71 3 base71_3) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_3 : Prepared 71 3 := Or.inr ⟨base71_3,init71_3⟩
def base71_4 : Nat := baseWord 71 4
theorem init71_4 : initialOK (boxAt 71 4) (cachedGrid 71 4) base71_4 = true ∧
    basicTree 71 4 base71_4 = true := by
  have h : (initialOK (boxAt 71 4) (cachedGrid 71 4) base71_4 &&
      basicTree 71 4 base71_4) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_4 : Prepared 71 4 := Or.inr ⟨base71_4,init71_4⟩
def base71_5 : Nat := baseWord 71 5
theorem init71_5 : initialOK (boxAt 71 5) (cachedGrid 71 5) base71_5 = true ∧
    basicTree 71 5 base71_5 = true := by
  have h : (initialOK (boxAt 71 5) (cachedGrid 71 5) base71_5 &&
      basicTree 71 5 base71_5) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_5 : Prepared 71 5 := Or.inr ⟨base71_5,init71_5⟩
def base71_6 : Nat := baseWord 71 6
theorem init71_6 : initialOK (boxAt 71 6) (cachedGrid 71 6) base71_6 = true ∧
    basicTree 71 6 base71_6 = true := by
  have h : (initialOK (boxAt 71 6) (cachedGrid 71 6) base71_6 &&
      basicTree 71 6 base71_6) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_6 : Prepared 71 6 := Or.inr ⟨base71_6,init71_6⟩
def base71_7 : Nat := baseWord 71 7
theorem init71_7 : initialOK (boxAt 71 7) (cachedGrid 71 7) base71_7 = true ∧
    basicTree 71 7 base71_7 = true := by
  have h : (initialOK (boxAt 71 7) (cachedGrid 71 7) base71_7 &&
      basicTree 71 7 base71_7) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_7 : Prepared 71 7 := Or.inr ⟨base71_7,init71_7⟩
def base71_8 : Nat := baseWord 71 8
theorem init71_8 : initialOK (boxAt 71 8) (cachedGrid 71 8) base71_8 = true ∧
    basicTree 71 8 base71_8 = true := by
  have h : (initialOK (boxAt 71 8) (cachedGrid 71 8) base71_8 &&
      basicTree 71 8 base71_8) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_8 : Prepared 71 8 := Or.inr ⟨base71_8,init71_8⟩
def base71_9 : Nat := baseWord 71 9
theorem init71_9 : initialOK (boxAt 71 9) (cachedGrid 71 9) base71_9 = true ∧
    basicTree 71 9 base71_9 = true := by
  have h : (initialOK (boxAt 71 9) (cachedGrid 71 9) base71_9 &&
      basicTree 71 9 base71_9) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_9 : Prepared 71 9 := Or.inr ⟨base71_9,init71_9⟩
def base71_10 : Nat := baseWord 71 10
theorem init71_10 : initialOK (boxAt 71 10) (cachedGrid 71 10) base71_10 = true ∧
    basicTree 71 10 base71_10 = true := by
  have h : (initialOK (boxAt 71 10) (cachedGrid 71 10) base71_10 &&
      basicTree 71 10 base71_10) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_10 : Prepared 71 10 := Or.inr ⟨base71_10,init71_10⟩
def base71_11 : Nat := baseWord 71 11
theorem init71_11 : initialOK (boxAt 71 11) (cachedGrid 71 11) base71_11 = true ∧
    basicTree 71 11 base71_11 = true := by
  have h : (initialOK (boxAt 71 11) (cachedGrid 71 11) base71_11 &&
      basicTree 71 11 base71_11) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_11 : Prepared 71 11 := Or.inr ⟨base71_11,init71_11⟩
def base71_12 : Nat := baseWord 71 12
theorem init71_12 : initialOK (boxAt 71 12) (cachedGrid 71 12) base71_12 = true ∧
    basicTree 71 12 base71_12 = true := by
  have h : (initialOK (boxAt 71 12) (cachedGrid 71 12) base71_12 &&
      basicTree 71 12 base71_12) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_12 : Prepared 71 12 := Or.inr ⟨base71_12,init71_12⟩
def base71_13 : Nat := baseWord 71 13
theorem init71_13 : initialOK (boxAt 71 13) (cachedGrid 71 13) base71_13 = true ∧
    basicTree 71 13 base71_13 = true := by
  have h : (initialOK (boxAt 71 13) (cachedGrid 71 13) base71_13 &&
      basicTree 71 13 base71_13) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_13 : Prepared 71 13 := Or.inr ⟨base71_13,init71_13⟩
def base71_14 : Nat := baseWord 71 14
theorem init71_14 : initialOK (boxAt 71 14) (cachedGrid 71 14) base71_14 = true ∧
    basicTree 71 14 base71_14 = true := by
  have h : (initialOK (boxAt 71 14) (cachedGrid 71 14) base71_14 &&
      basicTree 71 14 base71_14) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_14 : Prepared 71 14 := Or.inr ⟨base71_14,init71_14⟩
def base71_15 : Nat := baseWord 71 15
theorem init71_15 : initialOK (boxAt 71 15) (cachedGrid 71 15) base71_15 = true ∧
    basicTree 71 15 base71_15 = true := by
  have h : (initialOK (boxAt 71 15) (cachedGrid 71 15) base71_15 &&
      basicTree 71 15 base71_15) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_15 : Prepared 71 15 := Or.inr ⟨base71_15,init71_15⟩

end Stage8Universal.D512
