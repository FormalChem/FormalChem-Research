import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base60_0 : Nat := baseWord 60 0
theorem init60_0 : initialOK (boxAt 60 0) (cachedGrid 60 0) base60_0 = true ∧
    basicTree 60 0 base60_0 = true := by
  have h : (initialOK (boxAt 60 0) (cachedGrid 60 0) base60_0 &&
      basicTree 60 0 base60_0) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_0 : Prepared 60 0 := Or.inr ⟨base60_0,init60_0⟩
def base60_1 : Nat := baseWord 60 1
theorem init60_1 : initialOK (boxAt 60 1) (cachedGrid 60 1) base60_1 = true ∧
    basicTree 60 1 base60_1 = true := by
  have h : (initialOK (boxAt 60 1) (cachedGrid 60 1) base60_1 &&
      basicTree 60 1 base60_1) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_1 : Prepared 60 1 := Or.inr ⟨base60_1,init60_1⟩
def base60_2 : Nat := baseWord 60 2
theorem init60_2 : initialOK (boxAt 60 2) (cachedGrid 60 2) base60_2 = true ∧
    basicTree 60 2 base60_2 = true := by
  have h : (initialOK (boxAt 60 2) (cachedGrid 60 2) base60_2 &&
      basicTree 60 2 base60_2) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_2 : Prepared 60 2 := Or.inr ⟨base60_2,init60_2⟩
def base60_3 : Nat := baseWord 60 3
theorem init60_3 : initialOK (boxAt 60 3) (cachedGrid 60 3) base60_3 = true ∧
    basicTree 60 3 base60_3 = true := by
  have h : (initialOK (boxAt 60 3) (cachedGrid 60 3) base60_3 &&
      basicTree 60 3 base60_3) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_3 : Prepared 60 3 := Or.inr ⟨base60_3,init60_3⟩
def base60_4 : Nat := baseWord 60 4
theorem init60_4 : initialOK (boxAt 60 4) (cachedGrid 60 4) base60_4 = true ∧
    basicTree 60 4 base60_4 = true := by
  have h : (initialOK (boxAt 60 4) (cachedGrid 60 4) base60_4 &&
      basicTree 60 4 base60_4) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_4 : Prepared 60 4 := Or.inr ⟨base60_4,init60_4⟩
def base60_5 : Nat := baseWord 60 5
theorem init60_5 : initialOK (boxAt 60 5) (cachedGrid 60 5) base60_5 = true ∧
    basicTree 60 5 base60_5 = true := by
  have h : (initialOK (boxAt 60 5) (cachedGrid 60 5) base60_5 &&
      basicTree 60 5 base60_5) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_5 : Prepared 60 5 := Or.inr ⟨base60_5,init60_5⟩
def base60_6 : Nat := baseWord 60 6
theorem init60_6 : initialOK (boxAt 60 6) (cachedGrid 60 6) base60_6 = true ∧
    basicTree 60 6 base60_6 = true := by
  have h : (initialOK (boxAt 60 6) (cachedGrid 60 6) base60_6 &&
      basicTree 60 6 base60_6) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_6 : Prepared 60 6 := Or.inr ⟨base60_6,init60_6⟩
def base60_7 : Nat := baseWord 60 7
theorem init60_7 : initialOK (boxAt 60 7) (cachedGrid 60 7) base60_7 = true ∧
    basicTree 60 7 base60_7 = true := by
  have h : (initialOK (boxAt 60 7) (cachedGrid 60 7) base60_7 &&
      basicTree 60 7 base60_7) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_7 : Prepared 60 7 := Or.inr ⟨base60_7,init60_7⟩
def base60_8 : Nat := baseWord 60 8
theorem init60_8 : initialOK (boxAt 60 8) (cachedGrid 60 8) base60_8 = true ∧
    basicTree 60 8 base60_8 = true := by
  have h : (initialOK (boxAt 60 8) (cachedGrid 60 8) base60_8 &&
      basicTree 60 8 base60_8) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_8 : Prepared 60 8 := Or.inr ⟨base60_8,init60_8⟩
def base60_9 : Nat := baseWord 60 9
theorem init60_9 : initialOK (boxAt 60 9) (cachedGrid 60 9) base60_9 = true ∧
    basicTree 60 9 base60_9 = true := by
  have h : (initialOK (boxAt 60 9) (cachedGrid 60 9) base60_9 &&
      basicTree 60 9 base60_9) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_9 : Prepared 60 9 := Or.inr ⟨base60_9,init60_9⟩
def base60_10 : Nat := baseWord 60 10
theorem init60_10 : initialOK (boxAt 60 10) (cachedGrid 60 10) base60_10 = true ∧
    basicTree 60 10 base60_10 = true := by
  have h : (initialOK (boxAt 60 10) (cachedGrid 60 10) base60_10 &&
      basicTree 60 10 base60_10) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_10 : Prepared 60 10 := Or.inr ⟨base60_10,init60_10⟩
def base60_11 : Nat := baseWord 60 11
theorem init60_11 : initialOK (boxAt 60 11) (cachedGrid 60 11) base60_11 = true ∧
    basicTree 60 11 base60_11 = true := by
  have h : (initialOK (boxAt 60 11) (cachedGrid 60 11) base60_11 &&
      basicTree 60 11 base60_11) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_11 : Prepared 60 11 := Or.inr ⟨base60_11,init60_11⟩
def base60_12 : Nat := baseWord 60 12
theorem init60_12 : initialOK (boxAt 60 12) (cachedGrid 60 12) base60_12 = true ∧
    basicTree 60 12 base60_12 = true := by
  have h : (initialOK (boxAt 60 12) (cachedGrid 60 12) base60_12 &&
      basicTree 60 12 base60_12) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_12 : Prepared 60 12 := Or.inr ⟨base60_12,init60_12⟩
def base60_13 : Nat := baseWord 60 13
theorem init60_13 : initialOK (boxAt 60 13) (cachedGrid 60 13) base60_13 = true ∧
    basicTree 60 13 base60_13 = true := by
  have h : (initialOK (boxAt 60 13) (cachedGrid 60 13) base60_13 &&
      basicTree 60 13 base60_13) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_13 : Prepared 60 13 := Or.inr ⟨base60_13,init60_13⟩
def base60_14 : Nat := baseWord 60 14
theorem init60_14 : initialOK (boxAt 60 14) (cachedGrid 60 14) base60_14 = true ∧
    basicTree 60 14 base60_14 = true := by
  have h : (initialOK (boxAt 60 14) (cachedGrid 60 14) base60_14 &&
      basicTree 60 14 base60_14) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_14 : Prepared 60 14 := Or.inr ⟨base60_14,init60_14⟩
def base60_15 : Nat := baseWord 60 15
theorem init60_15 : initialOK (boxAt 60 15) (cachedGrid 60 15) base60_15 = true ∧
    basicTree 60 15 base60_15 = true := by
  have h : (initialOK (boxAt 60 15) (cachedGrid 60 15) base60_15 &&
      basicTree 60 15 base60_15) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_15 : Prepared 60 15 := Or.inr ⟨base60_15,init60_15⟩

end Stage8Universal.D512
