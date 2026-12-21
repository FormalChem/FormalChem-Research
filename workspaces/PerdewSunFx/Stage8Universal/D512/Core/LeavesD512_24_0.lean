import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base24_0 : Nat := baseWord 24 0
theorem init24_0 : initialOK (boxAt 24 0) (cachedGrid 24 0) base24_0 = true ∧
    basicTree 24 0 base24_0 = true := by
  have h : (initialOK (boxAt 24 0) (cachedGrid 24 0) base24_0 &&
      basicTree 24 0 base24_0) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_0 : Prepared 24 0 := Or.inr ⟨base24_0,init24_0⟩
def base24_1 : Nat := baseWord 24 1
theorem init24_1 : initialOK (boxAt 24 1) (cachedGrid 24 1) base24_1 = true ∧
    basicTree 24 1 base24_1 = true := by
  have h : (initialOK (boxAt 24 1) (cachedGrid 24 1) base24_1 &&
      basicTree 24 1 base24_1) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_1 : Prepared 24 1 := Or.inr ⟨base24_1,init24_1⟩
def base24_2 : Nat := baseWord 24 2
theorem init24_2 : initialOK (boxAt 24 2) (cachedGrid 24 2) base24_2 = true ∧
    basicTree 24 2 base24_2 = true := by
  have h : (initialOK (boxAt 24 2) (cachedGrid 24 2) base24_2 &&
      basicTree 24 2 base24_2) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_2 : Prepared 24 2 := Or.inr ⟨base24_2,init24_2⟩
def base24_3 : Nat := baseWord 24 3
theorem init24_3 : initialOK (boxAt 24 3) (cachedGrid 24 3) base24_3 = true ∧
    basicTree 24 3 base24_3 = true := by
  have h : (initialOK (boxAt 24 3) (cachedGrid 24 3) base24_3 &&
      basicTree 24 3 base24_3) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_3 : Prepared 24 3 := Or.inr ⟨base24_3,init24_3⟩
def base24_4 : Nat := baseWord 24 4
theorem init24_4 : initialOK (boxAt 24 4) (cachedGrid 24 4) base24_4 = true ∧
    basicTree 24 4 base24_4 = true := by
  have h : (initialOK (boxAt 24 4) (cachedGrid 24 4) base24_4 &&
      basicTree 24 4 base24_4) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_4 : Prepared 24 4 := Or.inr ⟨base24_4,init24_4⟩
def base24_5 : Nat := baseWord 24 5
theorem init24_5 : initialOK (boxAt 24 5) (cachedGrid 24 5) base24_5 = true ∧
    basicTree 24 5 base24_5 = true := by
  have h : (initialOK (boxAt 24 5) (cachedGrid 24 5) base24_5 &&
      basicTree 24 5 base24_5) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_5 : Prepared 24 5 := Or.inr ⟨base24_5,init24_5⟩
def base24_6 : Nat := baseWord 24 6
theorem init24_6 : initialOK (boxAt 24 6) (cachedGrid 24 6) base24_6 = true ∧
    basicTree 24 6 base24_6 = true := by
  have h : (initialOK (boxAt 24 6) (cachedGrid 24 6) base24_6 &&
      basicTree 24 6 base24_6) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_6 : Prepared 24 6 := Or.inr ⟨base24_6,init24_6⟩
def base24_7 : Nat := baseWord 24 7
theorem init24_7 : initialOK (boxAt 24 7) (cachedGrid 24 7) base24_7 = true ∧
    basicTree 24 7 base24_7 = true := by
  have h : (initialOK (boxAt 24 7) (cachedGrid 24 7) base24_7 &&
      basicTree 24 7 base24_7) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_7 : Prepared 24 7 := Or.inr ⟨base24_7,init24_7⟩
def base24_8 : Nat := baseWord 24 8
theorem init24_8 : initialOK (boxAt 24 8) (cachedGrid 24 8) base24_8 = true ∧
    basicTree 24 8 base24_8 = true := by
  have h : (initialOK (boxAt 24 8) (cachedGrid 24 8) base24_8 &&
      basicTree 24 8 base24_8) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_8 : Prepared 24 8 := Or.inr ⟨base24_8,init24_8⟩
def base24_9 : Nat := baseWord 24 9
theorem init24_9 : initialOK (boxAt 24 9) (cachedGrid 24 9) base24_9 = true ∧
    basicTree 24 9 base24_9 = true := by
  have h : (initialOK (boxAt 24 9) (cachedGrid 24 9) base24_9 &&
      basicTree 24 9 base24_9) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_9 : Prepared 24 9 := Or.inr ⟨base24_9,init24_9⟩
def base24_10 : Nat := baseWord 24 10
theorem init24_10 : initialOK (boxAt 24 10) (cachedGrid 24 10) base24_10 = true ∧
    basicTree 24 10 base24_10 = true := by
  have h : (initialOK (boxAt 24 10) (cachedGrid 24 10) base24_10 &&
      basicTree 24 10 base24_10) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_10 : Prepared 24 10 := Or.inr ⟨base24_10,init24_10⟩
def base24_11 : Nat := baseWord 24 11
theorem init24_11 : initialOK (boxAt 24 11) (cachedGrid 24 11) base24_11 = true ∧
    basicTree 24 11 base24_11 = true := by
  have h : (initialOK (boxAt 24 11) (cachedGrid 24 11) base24_11 &&
      basicTree 24 11 base24_11) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_11 : Prepared 24 11 := Or.inr ⟨base24_11,init24_11⟩
def base24_12 : Nat := baseWord 24 12
theorem init24_12 : initialOK (boxAt 24 12) (cachedGrid 24 12) base24_12 = true ∧
    basicTree 24 12 base24_12 = true := by
  have h : (initialOK (boxAt 24 12) (cachedGrid 24 12) base24_12 &&
      basicTree 24 12 base24_12) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_12 : Prepared 24 12 := Or.inr ⟨base24_12,init24_12⟩
def base24_13 : Nat := baseWord 24 13
theorem init24_13 : initialOK (boxAt 24 13) (cachedGrid 24 13) base24_13 = true ∧
    basicTree 24 13 base24_13 = true := by
  have h : (initialOK (boxAt 24 13) (cachedGrid 24 13) base24_13 &&
      basicTree 24 13 base24_13) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_13 : Prepared 24 13 := Or.inr ⟨base24_13,init24_13⟩
def base24_14 : Nat := baseWord 24 14
theorem init24_14 : initialOK (boxAt 24 14) (cachedGrid 24 14) base24_14 = true ∧
    basicTree 24 14 base24_14 = true := by
  have h : (initialOK (boxAt 24 14) (cachedGrid 24 14) base24_14 &&
      basicTree 24 14 base24_14) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_14 : Prepared 24 14 := Or.inr ⟨base24_14,init24_14⟩
def base24_15 : Nat := baseWord 24 15
theorem init24_15 : initialOK (boxAt 24 15) (cachedGrid 24 15) base24_15 = true ∧
    basicTree 24 15 base24_15 = true := by
  have h : (initialOK (boxAt 24 15) (cachedGrid 24 15) base24_15 &&
      basicTree 24 15 base24_15) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_15 : Prepared 24 15 := Or.inr ⟨base24_15,init24_15⟩

end Stage8Universal.D512
