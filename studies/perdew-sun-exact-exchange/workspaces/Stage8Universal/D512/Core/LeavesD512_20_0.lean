import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_0 : Nat := baseWord 20 0
theorem init20_0 : initialOK (boxAt 20 0) (cachedGrid 20 0) base20_0 = true ∧
    basicTree 20 0 base20_0 = true := by
  have h : (initialOK (boxAt 20 0) (cachedGrid 20 0) base20_0 &&
      basicTree 20 0 base20_0) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_0 : Prepared 20 0 := Or.inr ⟨base20_0,init20_0⟩
def base20_1 : Nat := baseWord 20 1
theorem init20_1 : initialOK (boxAt 20 1) (cachedGrid 20 1) base20_1 = true ∧
    basicTree 20 1 base20_1 = true := by
  have h : (initialOK (boxAt 20 1) (cachedGrid 20 1) base20_1 &&
      basicTree 20 1 base20_1) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_1 : Prepared 20 1 := Or.inr ⟨base20_1,init20_1⟩
def base20_2 : Nat := baseWord 20 2
theorem init20_2 : initialOK (boxAt 20 2) (cachedGrid 20 2) base20_2 = true ∧
    basicTree 20 2 base20_2 = true := by
  have h : (initialOK (boxAt 20 2) (cachedGrid 20 2) base20_2 &&
      basicTree 20 2 base20_2) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_2 : Prepared 20 2 := Or.inr ⟨base20_2,init20_2⟩
def base20_3 : Nat := baseWord 20 3
theorem init20_3 : initialOK (boxAt 20 3) (cachedGrid 20 3) base20_3 = true ∧
    basicTree 20 3 base20_3 = true := by
  have h : (initialOK (boxAt 20 3) (cachedGrid 20 3) base20_3 &&
      basicTree 20 3 base20_3) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_3 : Prepared 20 3 := Or.inr ⟨base20_3,init20_3⟩
def base20_4 : Nat := baseWord 20 4
theorem init20_4 : initialOK (boxAt 20 4) (cachedGrid 20 4) base20_4 = true ∧
    basicTree 20 4 base20_4 = true := by
  have h : (initialOK (boxAt 20 4) (cachedGrid 20 4) base20_4 &&
      basicTree 20 4 base20_4) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_4 : Prepared 20 4 := Or.inr ⟨base20_4,init20_4⟩
def base20_5 : Nat := baseWord 20 5
theorem init20_5 : initialOK (boxAt 20 5) (cachedGrid 20 5) base20_5 = true ∧
    basicTree 20 5 base20_5 = true := by
  have h : (initialOK (boxAt 20 5) (cachedGrid 20 5) base20_5 &&
      basicTree 20 5 base20_5) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_5 : Prepared 20 5 := Or.inr ⟨base20_5,init20_5⟩
def base20_6 : Nat := baseWord 20 6
theorem init20_6 : initialOK (boxAt 20 6) (cachedGrid 20 6) base20_6 = true ∧
    basicTree 20 6 base20_6 = true := by
  have h : (initialOK (boxAt 20 6) (cachedGrid 20 6) base20_6 &&
      basicTree 20 6 base20_6) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_6 : Prepared 20 6 := Or.inr ⟨base20_6,init20_6⟩
def base20_7 : Nat := baseWord 20 7
theorem init20_7 : initialOK (boxAt 20 7) (cachedGrid 20 7) base20_7 = true ∧
    basicTree 20 7 base20_7 = true := by
  have h : (initialOK (boxAt 20 7) (cachedGrid 20 7) base20_7 &&
      basicTree 20 7 base20_7) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_7 : Prepared 20 7 := Or.inr ⟨base20_7,init20_7⟩
def base20_8 : Nat := baseWord 20 8
theorem init20_8 : initialOK (boxAt 20 8) (cachedGrid 20 8) base20_8 = true ∧
    basicTree 20 8 base20_8 = true := by
  have h : (initialOK (boxAt 20 8) (cachedGrid 20 8) base20_8 &&
      basicTree 20 8 base20_8) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_8 : Prepared 20 8 := Or.inr ⟨base20_8,init20_8⟩
def base20_9 : Nat := baseWord 20 9
theorem init20_9 : initialOK (boxAt 20 9) (cachedGrid 20 9) base20_9 = true ∧
    basicTree 20 9 base20_9 = true := by
  have h : (initialOK (boxAt 20 9) (cachedGrid 20 9) base20_9 &&
      basicTree 20 9 base20_9) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_9 : Prepared 20 9 := Or.inr ⟨base20_9,init20_9⟩
def base20_10 : Nat := baseWord 20 10
theorem init20_10 : initialOK (boxAt 20 10) (cachedGrid 20 10) base20_10 = true ∧
    basicTree 20 10 base20_10 = true := by
  have h : (initialOK (boxAt 20 10) (cachedGrid 20 10) base20_10 &&
      basicTree 20 10 base20_10) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_10 : Prepared 20 10 := Or.inr ⟨base20_10,init20_10⟩
def base20_11 : Nat := baseWord 20 11
theorem init20_11 : initialOK (boxAt 20 11) (cachedGrid 20 11) base20_11 = true ∧
    basicTree 20 11 base20_11 = true := by
  have h : (initialOK (boxAt 20 11) (cachedGrid 20 11) base20_11 &&
      basicTree 20 11 base20_11) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_11 : Prepared 20 11 := Or.inr ⟨base20_11,init20_11⟩
def base20_12 : Nat := baseWord 20 12
theorem init20_12 : initialOK (boxAt 20 12) (cachedGrid 20 12) base20_12 = true ∧
    basicTree 20 12 base20_12 = true := by
  have h : (initialOK (boxAt 20 12) (cachedGrid 20 12) base20_12 &&
      basicTree 20 12 base20_12) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_12 : Prepared 20 12 := Or.inr ⟨base20_12,init20_12⟩
def base20_13 : Nat := baseWord 20 13
theorem init20_13 : initialOK (boxAt 20 13) (cachedGrid 20 13) base20_13 = true ∧
    basicTree 20 13 base20_13 = true := by
  have h : (initialOK (boxAt 20 13) (cachedGrid 20 13) base20_13 &&
      basicTree 20 13 base20_13) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_13 : Prepared 20 13 := Or.inr ⟨base20_13,init20_13⟩
def base20_14 : Nat := baseWord 20 14
theorem init20_14 : initialOK (boxAt 20 14) (cachedGrid 20 14) base20_14 = true ∧
    basicTree 20 14 base20_14 = true := by
  have h : (initialOK (boxAt 20 14) (cachedGrid 20 14) base20_14 &&
      basicTree 20 14 base20_14) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_14 : Prepared 20 14 := Or.inr ⟨base20_14,init20_14⟩
def base20_15 : Nat := baseWord 20 15
theorem init20_15 : initialOK (boxAt 20 15) (cachedGrid 20 15) base20_15 = true ∧
    basicTree 20 15 base20_15 = true := by
  have h : (initialOK (boxAt 20 15) (cachedGrid 20 15) base20_15 &&
      basicTree 20 15 base20_15) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_15 : Prepared 20 15 := Or.inr ⟨base20_15,init20_15⟩

end Stage8Universal.D512
