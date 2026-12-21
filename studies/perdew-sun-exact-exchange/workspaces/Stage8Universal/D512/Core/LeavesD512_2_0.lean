import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_0 : Nat := baseWord 2 0
theorem init2_0 : initialOK (boxAt 2 0) (cachedGrid 2 0) base2_0 = true ∧
    basicTree 2 0 base2_0 = true := by
  have h : (initialOK (boxAt 2 0) (cachedGrid 2 0) base2_0 &&
      basicTree 2 0 base2_0) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_0 : Prepared 2 0 := Or.inr ⟨base2_0,init2_0⟩
def base2_1 : Nat := baseWord 2 1
theorem init2_1 : initialOK (boxAt 2 1) (cachedGrid 2 1) base2_1 = true ∧
    basicTree 2 1 base2_1 = true := by
  have h : (initialOK (boxAt 2 1) (cachedGrid 2 1) base2_1 &&
      basicTree 2 1 base2_1) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_1 : Prepared 2 1 := Or.inr ⟨base2_1,init2_1⟩
def base2_2 : Nat := baseWord 2 2
theorem init2_2 : initialOK (boxAt 2 2) (cachedGrid 2 2) base2_2 = true ∧
    basicTree 2 2 base2_2 = true := by
  have h : (initialOK (boxAt 2 2) (cachedGrid 2 2) base2_2 &&
      basicTree 2 2 base2_2) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_2 : Prepared 2 2 := Or.inr ⟨base2_2,init2_2⟩
def base2_3 : Nat := baseWord 2 3
theorem init2_3 : initialOK (boxAt 2 3) (cachedGrid 2 3) base2_3 = true ∧
    basicTree 2 3 base2_3 = true := by
  have h : (initialOK (boxAt 2 3) (cachedGrid 2 3) base2_3 &&
      basicTree 2 3 base2_3) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_3 : Prepared 2 3 := Or.inr ⟨base2_3,init2_3⟩
def base2_4 : Nat := baseWord 2 4
theorem init2_4 : initialOK (boxAt 2 4) (cachedGrid 2 4) base2_4 = true ∧
    basicTree 2 4 base2_4 = true := by
  have h : (initialOK (boxAt 2 4) (cachedGrid 2 4) base2_4 &&
      basicTree 2 4 base2_4) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_4 : Prepared 2 4 := Or.inr ⟨base2_4,init2_4⟩
def base2_5 : Nat := baseWord 2 5
theorem init2_5 : initialOK (boxAt 2 5) (cachedGrid 2 5) base2_5 = true ∧
    basicTree 2 5 base2_5 = true := by
  have h : (initialOK (boxAt 2 5) (cachedGrid 2 5) base2_5 &&
      basicTree 2 5 base2_5) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_5 : Prepared 2 5 := Or.inr ⟨base2_5,init2_5⟩
def base2_6 : Nat := baseWord 2 6
theorem init2_6 : initialOK (boxAt 2 6) (cachedGrid 2 6) base2_6 = true ∧
    basicTree 2 6 base2_6 = true := by
  have h : (initialOK (boxAt 2 6) (cachedGrid 2 6) base2_6 &&
      basicTree 2 6 base2_6) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_6 : Prepared 2 6 := Or.inr ⟨base2_6,init2_6⟩
def base2_7 : Nat := baseWord 2 7
theorem init2_7 : initialOK (boxAt 2 7) (cachedGrid 2 7) base2_7 = true ∧
    basicTree 2 7 base2_7 = true := by
  have h : (initialOK (boxAt 2 7) (cachedGrid 2 7) base2_7 &&
      basicTree 2 7 base2_7) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_7 : Prepared 2 7 := Or.inr ⟨base2_7,init2_7⟩
def base2_8 : Nat := baseWord 2 8
theorem init2_8 : initialOK (boxAt 2 8) (cachedGrid 2 8) base2_8 = true ∧
    basicTree 2 8 base2_8 = true := by
  have h : (initialOK (boxAt 2 8) (cachedGrid 2 8) base2_8 &&
      basicTree 2 8 base2_8) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_8 : Prepared 2 8 := Or.inr ⟨base2_8,init2_8⟩
def base2_9 : Nat := baseWord 2 9
theorem init2_9 : initialOK (boxAt 2 9) (cachedGrid 2 9) base2_9 = true ∧
    basicTree 2 9 base2_9 = true := by
  have h : (initialOK (boxAt 2 9) (cachedGrid 2 9) base2_9 &&
      basicTree 2 9 base2_9) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_9 : Prepared 2 9 := Or.inr ⟨base2_9,init2_9⟩
def base2_10 : Nat := baseWord 2 10
theorem init2_10 : initialOK (boxAt 2 10) (cachedGrid 2 10) base2_10 = true ∧
    basicTree 2 10 base2_10 = true := by
  have h : (initialOK (boxAt 2 10) (cachedGrid 2 10) base2_10 &&
      basicTree 2 10 base2_10) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_10 : Prepared 2 10 := Or.inr ⟨base2_10,init2_10⟩
def base2_11 : Nat := baseWord 2 11
theorem init2_11 : initialOK (boxAt 2 11) (cachedGrid 2 11) base2_11 = true ∧
    basicTree 2 11 base2_11 = true := by
  have h : (initialOK (boxAt 2 11) (cachedGrid 2 11) base2_11 &&
      basicTree 2 11 base2_11) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_11 : Prepared 2 11 := Or.inr ⟨base2_11,init2_11⟩
def base2_12 : Nat := baseWord 2 12
theorem init2_12 : initialOK (boxAt 2 12) (cachedGrid 2 12) base2_12 = true ∧
    basicTree 2 12 base2_12 = true := by
  have h : (initialOK (boxAt 2 12) (cachedGrid 2 12) base2_12 &&
      basicTree 2 12 base2_12) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_12 : Prepared 2 12 := Or.inr ⟨base2_12,init2_12⟩
def base2_13 : Nat := baseWord 2 13
theorem init2_13 : initialOK (boxAt 2 13) (cachedGrid 2 13) base2_13 = true ∧
    basicTree 2 13 base2_13 = true := by
  have h : (initialOK (boxAt 2 13) (cachedGrid 2 13) base2_13 &&
      basicTree 2 13 base2_13) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_13 : Prepared 2 13 := Or.inr ⟨base2_13,init2_13⟩
def base2_14 : Nat := baseWord 2 14
theorem init2_14 : initialOK (boxAt 2 14) (cachedGrid 2 14) base2_14 = true ∧
    basicTree 2 14 base2_14 = true := by
  have h : (initialOK (boxAt 2 14) (cachedGrid 2 14) base2_14 &&
      basicTree 2 14 base2_14) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_14 : Prepared 2 14 := Or.inr ⟨base2_14,init2_14⟩
def base2_15 : Nat := baseWord 2 15
theorem init2_15 : initialOK (boxAt 2 15) (cachedGrid 2 15) base2_15 = true ∧
    basicTree 2 15 base2_15 = true := by
  have h : (initialOK (boxAt 2 15) (cachedGrid 2 15) base2_15 &&
      basicTree 2 15 base2_15) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_15 : Prepared 2 15 := Or.inr ⟨base2_15,init2_15⟩

end Stage8Universal.D512
