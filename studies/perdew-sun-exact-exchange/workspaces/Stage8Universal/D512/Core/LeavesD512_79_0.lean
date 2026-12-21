import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base79_0 : Nat := baseWord 79 0
theorem init79_0 : initialOK (boxAt 79 0) (cachedGrid 79 0) base79_0 = true ∧
    basicTree 79 0 base79_0 = true := by
  have h : (initialOK (boxAt 79 0) (cachedGrid 79 0) base79_0 &&
      basicTree 79 0 base79_0) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_0 : Prepared 79 0 := Or.inr ⟨base79_0,init79_0⟩
def base79_1 : Nat := baseWord 79 1
theorem init79_1 : initialOK (boxAt 79 1) (cachedGrid 79 1) base79_1 = true ∧
    basicTree 79 1 base79_1 = true := by
  have h : (initialOK (boxAt 79 1) (cachedGrid 79 1) base79_1 &&
      basicTree 79 1 base79_1) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_1 : Prepared 79 1 := Or.inr ⟨base79_1,init79_1⟩
def base79_2 : Nat := baseWord 79 2
theorem init79_2 : initialOK (boxAt 79 2) (cachedGrid 79 2) base79_2 = true ∧
    basicTree 79 2 base79_2 = true := by
  have h : (initialOK (boxAt 79 2) (cachedGrid 79 2) base79_2 &&
      basicTree 79 2 base79_2) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_2 : Prepared 79 2 := Or.inr ⟨base79_2,init79_2⟩
def base79_3 : Nat := baseWord 79 3
theorem init79_3 : initialOK (boxAt 79 3) (cachedGrid 79 3) base79_3 = true ∧
    basicTree 79 3 base79_3 = true := by
  have h : (initialOK (boxAt 79 3) (cachedGrid 79 3) base79_3 &&
      basicTree 79 3 base79_3) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_3 : Prepared 79 3 := Or.inr ⟨base79_3,init79_3⟩
def base79_4 : Nat := baseWord 79 4
theorem init79_4 : initialOK (boxAt 79 4) (cachedGrid 79 4) base79_4 = true ∧
    basicTree 79 4 base79_4 = true := by
  have h : (initialOK (boxAt 79 4) (cachedGrid 79 4) base79_4 &&
      basicTree 79 4 base79_4) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_4 : Prepared 79 4 := Or.inr ⟨base79_4,init79_4⟩
def base79_5 : Nat := baseWord 79 5
theorem init79_5 : initialOK (boxAt 79 5) (cachedGrid 79 5) base79_5 = true ∧
    basicTree 79 5 base79_5 = true := by
  have h : (initialOK (boxAt 79 5) (cachedGrid 79 5) base79_5 &&
      basicTree 79 5 base79_5) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_5 : Prepared 79 5 := Or.inr ⟨base79_5,init79_5⟩
def base79_6 : Nat := baseWord 79 6
theorem init79_6 : initialOK (boxAt 79 6) (cachedGrid 79 6) base79_6 = true ∧
    basicTree 79 6 base79_6 = true := by
  have h : (initialOK (boxAt 79 6) (cachedGrid 79 6) base79_6 &&
      basicTree 79 6 base79_6) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_6 : Prepared 79 6 := Or.inr ⟨base79_6,init79_6⟩
def base79_7 : Nat := baseWord 79 7
theorem init79_7 : initialOK (boxAt 79 7) (cachedGrid 79 7) base79_7 = true ∧
    basicTree 79 7 base79_7 = true := by
  have h : (initialOK (boxAt 79 7) (cachedGrid 79 7) base79_7 &&
      basicTree 79 7 base79_7) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_7 : Prepared 79 7 := Or.inr ⟨base79_7,init79_7⟩
def base79_8 : Nat := baseWord 79 8
theorem init79_8 : initialOK (boxAt 79 8) (cachedGrid 79 8) base79_8 = true ∧
    basicTree 79 8 base79_8 = true := by
  have h : (initialOK (boxAt 79 8) (cachedGrid 79 8) base79_8 &&
      basicTree 79 8 base79_8) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_8 : Prepared 79 8 := Or.inr ⟨base79_8,init79_8⟩
def base79_9 : Nat := baseWord 79 9
theorem init79_9 : initialOK (boxAt 79 9) (cachedGrid 79 9) base79_9 = true ∧
    basicTree 79 9 base79_9 = true := by
  have h : (initialOK (boxAt 79 9) (cachedGrid 79 9) base79_9 &&
      basicTree 79 9 base79_9) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_9 : Prepared 79 9 := Or.inr ⟨base79_9,init79_9⟩
def base79_10 : Nat := baseWord 79 10
theorem init79_10 : initialOK (boxAt 79 10) (cachedGrid 79 10) base79_10 = true ∧
    basicTree 79 10 base79_10 = true := by
  have h : (initialOK (boxAt 79 10) (cachedGrid 79 10) base79_10 &&
      basicTree 79 10 base79_10) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_10 : Prepared 79 10 := Or.inr ⟨base79_10,init79_10⟩
def base79_11 : Nat := baseWord 79 11
theorem init79_11 : initialOK (boxAt 79 11) (cachedGrid 79 11) base79_11 = true ∧
    basicTree 79 11 base79_11 = true := by
  have h : (initialOK (boxAt 79 11) (cachedGrid 79 11) base79_11 &&
      basicTree 79 11 base79_11) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_11 : Prepared 79 11 := Or.inr ⟨base79_11,init79_11⟩
def base79_12 : Nat := baseWord 79 12
theorem init79_12 : initialOK (boxAt 79 12) (cachedGrid 79 12) base79_12 = true ∧
    basicTree 79 12 base79_12 = true := by
  have h : (initialOK (boxAt 79 12) (cachedGrid 79 12) base79_12 &&
      basicTree 79 12 base79_12) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_12 : Prepared 79 12 := Or.inr ⟨base79_12,init79_12⟩
def base79_13 : Nat := baseWord 79 13
theorem init79_13 : initialOK (boxAt 79 13) (cachedGrid 79 13) base79_13 = true ∧
    basicTree 79 13 base79_13 = true := by
  have h : (initialOK (boxAt 79 13) (cachedGrid 79 13) base79_13 &&
      basicTree 79 13 base79_13) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_13 : Prepared 79 13 := Or.inr ⟨base79_13,init79_13⟩
def base79_14 : Nat := baseWord 79 14
theorem init79_14 : initialOK (boxAt 79 14) (cachedGrid 79 14) base79_14 = true ∧
    basicTree 79 14 base79_14 = true := by
  have h : (initialOK (boxAt 79 14) (cachedGrid 79 14) base79_14 &&
      basicTree 79 14 base79_14) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_14 : Prepared 79 14 := Or.inr ⟨base79_14,init79_14⟩
def base79_15 : Nat := baseWord 79 15
theorem init79_15 : initialOK (boxAt 79 15) (cachedGrid 79 15) base79_15 = true ∧
    basicTree 79 15 base79_15 = true := by
  have h : (initialOK (boxAt 79 15) (cachedGrid 79 15) base79_15 &&
      basicTree 79 15 base79_15) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_15 : Prepared 79 15 := Or.inr ⟨base79_15,init79_15⟩

end Stage8Universal.D512
