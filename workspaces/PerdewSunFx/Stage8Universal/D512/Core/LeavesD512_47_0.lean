import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base47_0 : Nat := baseWord 47 0
theorem init47_0 : initialOK (boxAt 47 0) (cachedGrid 47 0) base47_0 = true ∧
    basicTree 47 0 base47_0 = true := by
  have h : (initialOK (boxAt 47 0) (cachedGrid 47 0) base47_0 &&
      basicTree 47 0 base47_0) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_0 : Prepared 47 0 := Or.inr ⟨base47_0,init47_0⟩
def base47_1 : Nat := baseWord 47 1
theorem init47_1 : initialOK (boxAt 47 1) (cachedGrid 47 1) base47_1 = true ∧
    basicTree 47 1 base47_1 = true := by
  have h : (initialOK (boxAt 47 1) (cachedGrid 47 1) base47_1 &&
      basicTree 47 1 base47_1) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_1 : Prepared 47 1 := Or.inr ⟨base47_1,init47_1⟩
def base47_2 : Nat := baseWord 47 2
theorem init47_2 : initialOK (boxAt 47 2) (cachedGrid 47 2) base47_2 = true ∧
    basicTree 47 2 base47_2 = true := by
  have h : (initialOK (boxAt 47 2) (cachedGrid 47 2) base47_2 &&
      basicTree 47 2 base47_2) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_2 : Prepared 47 2 := Or.inr ⟨base47_2,init47_2⟩
def base47_3 : Nat := baseWord 47 3
theorem init47_3 : initialOK (boxAt 47 3) (cachedGrid 47 3) base47_3 = true ∧
    basicTree 47 3 base47_3 = true := by
  have h : (initialOK (boxAt 47 3) (cachedGrid 47 3) base47_3 &&
      basicTree 47 3 base47_3) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_3 : Prepared 47 3 := Or.inr ⟨base47_3,init47_3⟩
def base47_4 : Nat := baseWord 47 4
theorem init47_4 : initialOK (boxAt 47 4) (cachedGrid 47 4) base47_4 = true ∧
    basicTree 47 4 base47_4 = true := by
  have h : (initialOK (boxAt 47 4) (cachedGrid 47 4) base47_4 &&
      basicTree 47 4 base47_4) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_4 : Prepared 47 4 := Or.inr ⟨base47_4,init47_4⟩
def base47_5 : Nat := baseWord 47 5
theorem init47_5 : initialOK (boxAt 47 5) (cachedGrid 47 5) base47_5 = true ∧
    basicTree 47 5 base47_5 = true := by
  have h : (initialOK (boxAt 47 5) (cachedGrid 47 5) base47_5 &&
      basicTree 47 5 base47_5) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_5 : Prepared 47 5 := Or.inr ⟨base47_5,init47_5⟩
def base47_6 : Nat := baseWord 47 6
theorem init47_6 : initialOK (boxAt 47 6) (cachedGrid 47 6) base47_6 = true ∧
    basicTree 47 6 base47_6 = true := by
  have h : (initialOK (boxAt 47 6) (cachedGrid 47 6) base47_6 &&
      basicTree 47 6 base47_6) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_6 : Prepared 47 6 := Or.inr ⟨base47_6,init47_6⟩
def base47_7 : Nat := baseWord 47 7
theorem init47_7 : initialOK (boxAt 47 7) (cachedGrid 47 7) base47_7 = true ∧
    basicTree 47 7 base47_7 = true := by
  have h : (initialOK (boxAt 47 7) (cachedGrid 47 7) base47_7 &&
      basicTree 47 7 base47_7) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_7 : Prepared 47 7 := Or.inr ⟨base47_7,init47_7⟩
def base47_8 : Nat := baseWord 47 8
theorem init47_8 : initialOK (boxAt 47 8) (cachedGrid 47 8) base47_8 = true ∧
    basicTree 47 8 base47_8 = true := by
  have h : (initialOK (boxAt 47 8) (cachedGrid 47 8) base47_8 &&
      basicTree 47 8 base47_8) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_8 : Prepared 47 8 := Or.inr ⟨base47_8,init47_8⟩
def base47_9 : Nat := baseWord 47 9
theorem init47_9 : initialOK (boxAt 47 9) (cachedGrid 47 9) base47_9 = true ∧
    basicTree 47 9 base47_9 = true := by
  have h : (initialOK (boxAt 47 9) (cachedGrid 47 9) base47_9 &&
      basicTree 47 9 base47_9) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_9 : Prepared 47 9 := Or.inr ⟨base47_9,init47_9⟩
def base47_10 : Nat := baseWord 47 10
theorem init47_10 : initialOK (boxAt 47 10) (cachedGrid 47 10) base47_10 = true ∧
    basicTree 47 10 base47_10 = true := by
  have h : (initialOK (boxAt 47 10) (cachedGrid 47 10) base47_10 &&
      basicTree 47 10 base47_10) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_10 : Prepared 47 10 := Or.inr ⟨base47_10,init47_10⟩
def base47_11 : Nat := baseWord 47 11
theorem init47_11 : initialOK (boxAt 47 11) (cachedGrid 47 11) base47_11 = true ∧
    basicTree 47 11 base47_11 = true := by
  have h : (initialOK (boxAt 47 11) (cachedGrid 47 11) base47_11 &&
      basicTree 47 11 base47_11) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_11 : Prepared 47 11 := Or.inr ⟨base47_11,init47_11⟩
def base47_12 : Nat := baseWord 47 12
theorem init47_12 : initialOK (boxAt 47 12) (cachedGrid 47 12) base47_12 = true ∧
    basicTree 47 12 base47_12 = true := by
  have h : (initialOK (boxAt 47 12) (cachedGrid 47 12) base47_12 &&
      basicTree 47 12 base47_12) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_12 : Prepared 47 12 := Or.inr ⟨base47_12,init47_12⟩
def base47_13 : Nat := baseWord 47 13
theorem init47_13 : initialOK (boxAt 47 13) (cachedGrid 47 13) base47_13 = true ∧
    basicTree 47 13 base47_13 = true := by
  have h : (initialOK (boxAt 47 13) (cachedGrid 47 13) base47_13 &&
      basicTree 47 13 base47_13) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_13 : Prepared 47 13 := Or.inr ⟨base47_13,init47_13⟩
def base47_14 : Nat := baseWord 47 14
theorem init47_14 : initialOK (boxAt 47 14) (cachedGrid 47 14) base47_14 = true ∧
    basicTree 47 14 base47_14 = true := by
  have h : (initialOK (boxAt 47 14) (cachedGrid 47 14) base47_14 &&
      basicTree 47 14 base47_14) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_14 : Prepared 47 14 := Or.inr ⟨base47_14,init47_14⟩
def base47_15 : Nat := baseWord 47 15
theorem init47_15 : initialOK (boxAt 47 15) (cachedGrid 47 15) base47_15 = true ∧
    basicTree 47 15 base47_15 = true := by
  have h : (initialOK (boxAt 47 15) (cachedGrid 47 15) base47_15 &&
      basicTree 47 15 base47_15) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_15 : Prepared 47 15 := Or.inr ⟨base47_15,init47_15⟩

end Stage8Universal.D512
