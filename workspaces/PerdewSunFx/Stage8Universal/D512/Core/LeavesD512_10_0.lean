import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_0 : Nat := baseWord 10 0
theorem init10_0 : initialOK (boxAt 10 0) (cachedGrid 10 0) base10_0 = true ∧
    basicTree 10 0 base10_0 = true := by
  have h : (initialOK (boxAt 10 0) (cachedGrid 10 0) base10_0 &&
      basicTree 10 0 base10_0) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_0 : Prepared 10 0 := Or.inr ⟨base10_0,init10_0⟩
def base10_1 : Nat := baseWord 10 1
theorem init10_1 : initialOK (boxAt 10 1) (cachedGrid 10 1) base10_1 = true ∧
    basicTree 10 1 base10_1 = true := by
  have h : (initialOK (boxAt 10 1) (cachedGrid 10 1) base10_1 &&
      basicTree 10 1 base10_1) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_1 : Prepared 10 1 := Or.inr ⟨base10_1,init10_1⟩
def base10_2 : Nat := baseWord 10 2
theorem init10_2 : initialOK (boxAt 10 2) (cachedGrid 10 2) base10_2 = true ∧
    basicTree 10 2 base10_2 = true := by
  have h : (initialOK (boxAt 10 2) (cachedGrid 10 2) base10_2 &&
      basicTree 10 2 base10_2) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_2 : Prepared 10 2 := Or.inr ⟨base10_2,init10_2⟩
def base10_3 : Nat := baseWord 10 3
theorem init10_3 : initialOK (boxAt 10 3) (cachedGrid 10 3) base10_3 = true ∧
    basicTree 10 3 base10_3 = true := by
  have h : (initialOK (boxAt 10 3) (cachedGrid 10 3) base10_3 &&
      basicTree 10 3 base10_3) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_3 : Prepared 10 3 := Or.inr ⟨base10_3,init10_3⟩
def base10_4 : Nat := baseWord 10 4
theorem init10_4 : initialOK (boxAt 10 4) (cachedGrid 10 4) base10_4 = true ∧
    basicTree 10 4 base10_4 = true := by
  have h : (initialOK (boxAt 10 4) (cachedGrid 10 4) base10_4 &&
      basicTree 10 4 base10_4) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_4 : Prepared 10 4 := Or.inr ⟨base10_4,init10_4⟩
def base10_5 : Nat := baseWord 10 5
theorem init10_5 : initialOK (boxAt 10 5) (cachedGrid 10 5) base10_5 = true ∧
    basicTree 10 5 base10_5 = true := by
  have h : (initialOK (boxAt 10 5) (cachedGrid 10 5) base10_5 &&
      basicTree 10 5 base10_5) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_5 : Prepared 10 5 := Or.inr ⟨base10_5,init10_5⟩
def base10_6 : Nat := baseWord 10 6
theorem init10_6 : initialOK (boxAt 10 6) (cachedGrid 10 6) base10_6 = true ∧
    basicTree 10 6 base10_6 = true := by
  have h : (initialOK (boxAt 10 6) (cachedGrid 10 6) base10_6 &&
      basicTree 10 6 base10_6) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_6 : Prepared 10 6 := Or.inr ⟨base10_6,init10_6⟩
def base10_7 : Nat := baseWord 10 7
theorem init10_7 : initialOK (boxAt 10 7) (cachedGrid 10 7) base10_7 = true ∧
    basicTree 10 7 base10_7 = true := by
  have h : (initialOK (boxAt 10 7) (cachedGrid 10 7) base10_7 &&
      basicTree 10 7 base10_7) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_7 : Prepared 10 7 := Or.inr ⟨base10_7,init10_7⟩
def base10_8 : Nat := baseWord 10 8
theorem init10_8 : initialOK (boxAt 10 8) (cachedGrid 10 8) base10_8 = true ∧
    basicTree 10 8 base10_8 = true := by
  have h : (initialOK (boxAt 10 8) (cachedGrid 10 8) base10_8 &&
      basicTree 10 8 base10_8) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_8 : Prepared 10 8 := Or.inr ⟨base10_8,init10_8⟩
def base10_9 : Nat := baseWord 10 9
theorem init10_9 : initialOK (boxAt 10 9) (cachedGrid 10 9) base10_9 = true ∧
    basicTree 10 9 base10_9 = true := by
  have h : (initialOK (boxAt 10 9) (cachedGrid 10 9) base10_9 &&
      basicTree 10 9 base10_9) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_9 : Prepared 10 9 := Or.inr ⟨base10_9,init10_9⟩
def base10_10 : Nat := baseWord 10 10
theorem init10_10 : initialOK (boxAt 10 10) (cachedGrid 10 10) base10_10 = true ∧
    basicTree 10 10 base10_10 = true := by
  have h : (initialOK (boxAt 10 10) (cachedGrid 10 10) base10_10 &&
      basicTree 10 10 base10_10) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_10 : Prepared 10 10 := Or.inr ⟨base10_10,init10_10⟩
def base10_11 : Nat := baseWord 10 11
theorem init10_11 : initialOK (boxAt 10 11) (cachedGrid 10 11) base10_11 = true ∧
    basicTree 10 11 base10_11 = true := by
  have h : (initialOK (boxAt 10 11) (cachedGrid 10 11) base10_11 &&
      basicTree 10 11 base10_11) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_11 : Prepared 10 11 := Or.inr ⟨base10_11,init10_11⟩
def base10_12 : Nat := baseWord 10 12
theorem init10_12 : initialOK (boxAt 10 12) (cachedGrid 10 12) base10_12 = true ∧
    basicTree 10 12 base10_12 = true := by
  have h : (initialOK (boxAt 10 12) (cachedGrid 10 12) base10_12 &&
      basicTree 10 12 base10_12) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_12 : Prepared 10 12 := Or.inr ⟨base10_12,init10_12⟩
def base10_13 : Nat := baseWord 10 13
theorem init10_13 : initialOK (boxAt 10 13) (cachedGrid 10 13) base10_13 = true ∧
    basicTree 10 13 base10_13 = true := by
  have h : (initialOK (boxAt 10 13) (cachedGrid 10 13) base10_13 &&
      basicTree 10 13 base10_13) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_13 : Prepared 10 13 := Or.inr ⟨base10_13,init10_13⟩
def base10_14 : Nat := baseWord 10 14
theorem init10_14 : initialOK (boxAt 10 14) (cachedGrid 10 14) base10_14 = true ∧
    basicTree 10 14 base10_14 = true := by
  have h : (initialOK (boxAt 10 14) (cachedGrid 10 14) base10_14 &&
      basicTree 10 14 base10_14) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_14 : Prepared 10 14 := Or.inr ⟨base10_14,init10_14⟩
def base10_15 : Nat := baseWord 10 15
theorem init10_15 : initialOK (boxAt 10 15) (cachedGrid 10 15) base10_15 = true ∧
    basicTree 10 15 base10_15 = true := by
  have h : (initialOK (boxAt 10 15) (cachedGrid 10 15) base10_15 &&
      basicTree 10 15 base10_15) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_15 : Prepared 10 15 := Or.inr ⟨base10_15,init10_15⟩

end Stage8Universal.D512
