import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base53_0 : Nat := baseWord 53 0
theorem init53_0 : initialOK (boxAt 53 0) (cachedGrid 53 0) base53_0 = true ∧
    basicTree 53 0 base53_0 = true := by
  have h : (initialOK (boxAt 53 0) (cachedGrid 53 0) base53_0 &&
      basicTree 53 0 base53_0) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_0 : Prepared 53 0 := Or.inr ⟨base53_0,init53_0⟩
def base53_1 : Nat := baseWord 53 1
theorem init53_1 : initialOK (boxAt 53 1) (cachedGrid 53 1) base53_1 = true ∧
    basicTree 53 1 base53_1 = true := by
  have h : (initialOK (boxAt 53 1) (cachedGrid 53 1) base53_1 &&
      basicTree 53 1 base53_1) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_1 : Prepared 53 1 := Or.inr ⟨base53_1,init53_1⟩
def base53_2 : Nat := baseWord 53 2
theorem init53_2 : initialOK (boxAt 53 2) (cachedGrid 53 2) base53_2 = true ∧
    basicTree 53 2 base53_2 = true := by
  have h : (initialOK (boxAt 53 2) (cachedGrid 53 2) base53_2 &&
      basicTree 53 2 base53_2) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_2 : Prepared 53 2 := Or.inr ⟨base53_2,init53_2⟩
def base53_3 : Nat := baseWord 53 3
theorem init53_3 : initialOK (boxAt 53 3) (cachedGrid 53 3) base53_3 = true ∧
    basicTree 53 3 base53_3 = true := by
  have h : (initialOK (boxAt 53 3) (cachedGrid 53 3) base53_3 &&
      basicTree 53 3 base53_3) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_3 : Prepared 53 3 := Or.inr ⟨base53_3,init53_3⟩
def base53_4 : Nat := baseWord 53 4
theorem init53_4 : initialOK (boxAt 53 4) (cachedGrid 53 4) base53_4 = true ∧
    basicTree 53 4 base53_4 = true := by
  have h : (initialOK (boxAt 53 4) (cachedGrid 53 4) base53_4 &&
      basicTree 53 4 base53_4) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_4 : Prepared 53 4 := Or.inr ⟨base53_4,init53_4⟩
def base53_5 : Nat := baseWord 53 5
theorem init53_5 : initialOK (boxAt 53 5) (cachedGrid 53 5) base53_5 = true ∧
    basicTree 53 5 base53_5 = true := by
  have h : (initialOK (boxAt 53 5) (cachedGrid 53 5) base53_5 &&
      basicTree 53 5 base53_5) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_5 : Prepared 53 5 := Or.inr ⟨base53_5,init53_5⟩
def base53_6 : Nat := baseWord 53 6
theorem init53_6 : initialOK (boxAt 53 6) (cachedGrid 53 6) base53_6 = true ∧
    basicTree 53 6 base53_6 = true := by
  have h : (initialOK (boxAt 53 6) (cachedGrid 53 6) base53_6 &&
      basicTree 53 6 base53_6) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_6 : Prepared 53 6 := Or.inr ⟨base53_6,init53_6⟩
def base53_7 : Nat := baseWord 53 7
theorem init53_7 : initialOK (boxAt 53 7) (cachedGrid 53 7) base53_7 = true ∧
    basicTree 53 7 base53_7 = true := by
  have h : (initialOK (boxAt 53 7) (cachedGrid 53 7) base53_7 &&
      basicTree 53 7 base53_7) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_7 : Prepared 53 7 := Or.inr ⟨base53_7,init53_7⟩
def base53_8 : Nat := baseWord 53 8
theorem init53_8 : initialOK (boxAt 53 8) (cachedGrid 53 8) base53_8 = true ∧
    basicTree 53 8 base53_8 = true := by
  have h : (initialOK (boxAt 53 8) (cachedGrid 53 8) base53_8 &&
      basicTree 53 8 base53_8) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_8 : Prepared 53 8 := Or.inr ⟨base53_8,init53_8⟩
def base53_9 : Nat := baseWord 53 9
theorem init53_9 : initialOK (boxAt 53 9) (cachedGrid 53 9) base53_9 = true ∧
    basicTree 53 9 base53_9 = true := by
  have h : (initialOK (boxAt 53 9) (cachedGrid 53 9) base53_9 &&
      basicTree 53 9 base53_9) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_9 : Prepared 53 9 := Or.inr ⟨base53_9,init53_9⟩
def base53_10 : Nat := baseWord 53 10
theorem init53_10 : initialOK (boxAt 53 10) (cachedGrid 53 10) base53_10 = true ∧
    basicTree 53 10 base53_10 = true := by
  have h : (initialOK (boxAt 53 10) (cachedGrid 53 10) base53_10 &&
      basicTree 53 10 base53_10) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_10 : Prepared 53 10 := Or.inr ⟨base53_10,init53_10⟩
def base53_11 : Nat := baseWord 53 11
theorem init53_11 : initialOK (boxAt 53 11) (cachedGrid 53 11) base53_11 = true ∧
    basicTree 53 11 base53_11 = true := by
  have h : (initialOK (boxAt 53 11) (cachedGrid 53 11) base53_11 &&
      basicTree 53 11 base53_11) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_11 : Prepared 53 11 := Or.inr ⟨base53_11,init53_11⟩
def base53_12 : Nat := baseWord 53 12
theorem init53_12 : initialOK (boxAt 53 12) (cachedGrid 53 12) base53_12 = true ∧
    basicTree 53 12 base53_12 = true := by
  have h : (initialOK (boxAt 53 12) (cachedGrid 53 12) base53_12 &&
      basicTree 53 12 base53_12) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_12 : Prepared 53 12 := Or.inr ⟨base53_12,init53_12⟩
def base53_13 : Nat := baseWord 53 13
theorem init53_13 : initialOK (boxAt 53 13) (cachedGrid 53 13) base53_13 = true ∧
    basicTree 53 13 base53_13 = true := by
  have h : (initialOK (boxAt 53 13) (cachedGrid 53 13) base53_13 &&
      basicTree 53 13 base53_13) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_13 : Prepared 53 13 := Or.inr ⟨base53_13,init53_13⟩
def base53_14 : Nat := baseWord 53 14
theorem init53_14 : initialOK (boxAt 53 14) (cachedGrid 53 14) base53_14 = true ∧
    basicTree 53 14 base53_14 = true := by
  have h : (initialOK (boxAt 53 14) (cachedGrid 53 14) base53_14 &&
      basicTree 53 14 base53_14) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_14 : Prepared 53 14 := Or.inr ⟨base53_14,init53_14⟩
def base53_15 : Nat := baseWord 53 15
theorem init53_15 : initialOK (boxAt 53 15) (cachedGrid 53 15) base53_15 = true ∧
    basicTree 53 15 base53_15 = true := by
  have h : (initialOK (boxAt 53 15) (cachedGrid 53 15) base53_15 &&
      basicTree 53 15 base53_15) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_15 : Prepared 53 15 := Or.inr ⟨base53_15,init53_15⟩

end Stage8Universal.D512
