import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_0 : Nat := baseWord 12 0
theorem init12_0 : initialOK (boxAt 12 0) (cachedGrid 12 0) base12_0 = true ∧
    basicTree 12 0 base12_0 = true := by
  have h : (initialOK (boxAt 12 0) (cachedGrid 12 0) base12_0 &&
      basicTree 12 0 base12_0) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_0 : Prepared 12 0 := Or.inr ⟨base12_0,init12_0⟩
def base12_1 : Nat := baseWord 12 1
theorem init12_1 : initialOK (boxAt 12 1) (cachedGrid 12 1) base12_1 = true ∧
    basicTree 12 1 base12_1 = true := by
  have h : (initialOK (boxAt 12 1) (cachedGrid 12 1) base12_1 &&
      basicTree 12 1 base12_1) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_1 : Prepared 12 1 := Or.inr ⟨base12_1,init12_1⟩
def base12_2 : Nat := baseWord 12 2
theorem init12_2 : initialOK (boxAt 12 2) (cachedGrid 12 2) base12_2 = true ∧
    basicTree 12 2 base12_2 = true := by
  have h : (initialOK (boxAt 12 2) (cachedGrid 12 2) base12_2 &&
      basicTree 12 2 base12_2) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_2 : Prepared 12 2 := Or.inr ⟨base12_2,init12_2⟩
def base12_3 : Nat := baseWord 12 3
theorem init12_3 : initialOK (boxAt 12 3) (cachedGrid 12 3) base12_3 = true ∧
    basicTree 12 3 base12_3 = true := by
  have h : (initialOK (boxAt 12 3) (cachedGrid 12 3) base12_3 &&
      basicTree 12 3 base12_3) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_3 : Prepared 12 3 := Or.inr ⟨base12_3,init12_3⟩
def base12_4 : Nat := baseWord 12 4
theorem init12_4 : initialOK (boxAt 12 4) (cachedGrid 12 4) base12_4 = true ∧
    basicTree 12 4 base12_4 = true := by
  have h : (initialOK (boxAt 12 4) (cachedGrid 12 4) base12_4 &&
      basicTree 12 4 base12_4) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_4 : Prepared 12 4 := Or.inr ⟨base12_4,init12_4⟩
def base12_5 : Nat := baseWord 12 5
theorem init12_5 : initialOK (boxAt 12 5) (cachedGrid 12 5) base12_5 = true ∧
    basicTree 12 5 base12_5 = true := by
  have h : (initialOK (boxAt 12 5) (cachedGrid 12 5) base12_5 &&
      basicTree 12 5 base12_5) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_5 : Prepared 12 5 := Or.inr ⟨base12_5,init12_5⟩
def base12_6 : Nat := baseWord 12 6
theorem init12_6 : initialOK (boxAt 12 6) (cachedGrid 12 6) base12_6 = true ∧
    basicTree 12 6 base12_6 = true := by
  have h : (initialOK (boxAt 12 6) (cachedGrid 12 6) base12_6 &&
      basicTree 12 6 base12_6) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_6 : Prepared 12 6 := Or.inr ⟨base12_6,init12_6⟩
def base12_7 : Nat := baseWord 12 7
theorem init12_7 : initialOK (boxAt 12 7) (cachedGrid 12 7) base12_7 = true ∧
    basicTree 12 7 base12_7 = true := by
  have h : (initialOK (boxAt 12 7) (cachedGrid 12 7) base12_7 &&
      basicTree 12 7 base12_7) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_7 : Prepared 12 7 := Or.inr ⟨base12_7,init12_7⟩
def base12_8 : Nat := baseWord 12 8
theorem init12_8 : initialOK (boxAt 12 8) (cachedGrid 12 8) base12_8 = true ∧
    basicTree 12 8 base12_8 = true := by
  have h : (initialOK (boxAt 12 8) (cachedGrid 12 8) base12_8 &&
      basicTree 12 8 base12_8) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_8 : Prepared 12 8 := Or.inr ⟨base12_8,init12_8⟩
def base12_9 : Nat := baseWord 12 9
theorem init12_9 : initialOK (boxAt 12 9) (cachedGrid 12 9) base12_9 = true ∧
    basicTree 12 9 base12_9 = true := by
  have h : (initialOK (boxAt 12 9) (cachedGrid 12 9) base12_9 &&
      basicTree 12 9 base12_9) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_9 : Prepared 12 9 := Or.inr ⟨base12_9,init12_9⟩
def base12_10 : Nat := baseWord 12 10
theorem init12_10 : initialOK (boxAt 12 10) (cachedGrid 12 10) base12_10 = true ∧
    basicTree 12 10 base12_10 = true := by
  have h : (initialOK (boxAt 12 10) (cachedGrid 12 10) base12_10 &&
      basicTree 12 10 base12_10) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_10 : Prepared 12 10 := Or.inr ⟨base12_10,init12_10⟩
def base12_11 : Nat := baseWord 12 11
theorem init12_11 : initialOK (boxAt 12 11) (cachedGrid 12 11) base12_11 = true ∧
    basicTree 12 11 base12_11 = true := by
  have h : (initialOK (boxAt 12 11) (cachedGrid 12 11) base12_11 &&
      basicTree 12 11 base12_11) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_11 : Prepared 12 11 := Or.inr ⟨base12_11,init12_11⟩
def base12_12 : Nat := baseWord 12 12
theorem init12_12 : initialOK (boxAt 12 12) (cachedGrid 12 12) base12_12 = true ∧
    basicTree 12 12 base12_12 = true := by
  have h : (initialOK (boxAt 12 12) (cachedGrid 12 12) base12_12 &&
      basicTree 12 12 base12_12) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_12 : Prepared 12 12 := Or.inr ⟨base12_12,init12_12⟩
def base12_13 : Nat := baseWord 12 13
theorem init12_13 : initialOK (boxAt 12 13) (cachedGrid 12 13) base12_13 = true ∧
    basicTree 12 13 base12_13 = true := by
  have h : (initialOK (boxAt 12 13) (cachedGrid 12 13) base12_13 &&
      basicTree 12 13 base12_13) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_13 : Prepared 12 13 := Or.inr ⟨base12_13,init12_13⟩
def base12_14 : Nat := baseWord 12 14
theorem init12_14 : initialOK (boxAt 12 14) (cachedGrid 12 14) base12_14 = true ∧
    basicTree 12 14 base12_14 = true := by
  have h : (initialOK (boxAt 12 14) (cachedGrid 12 14) base12_14 &&
      basicTree 12 14 base12_14) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_14 : Prepared 12 14 := Or.inr ⟨base12_14,init12_14⟩
def base12_15 : Nat := baseWord 12 15
theorem init12_15 : initialOK (boxAt 12 15) (cachedGrid 12 15) base12_15 = true ∧
    basicTree 12 15 base12_15 = true := by
  have h : (initialOK (boxAt 12 15) (cachedGrid 12 15) base12_15 &&
      basicTree 12 15 base12_15) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_15 : Prepared 12 15 := Or.inr ⟨base12_15,init12_15⟩

end Stage8Universal.D512
