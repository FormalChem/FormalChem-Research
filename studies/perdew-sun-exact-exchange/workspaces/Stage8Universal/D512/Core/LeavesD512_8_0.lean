import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_0 : Nat := baseWord 8 0
theorem init8_0 : initialOK (boxAt 8 0) (cachedGrid 8 0) base8_0 = true ∧
    basicTree 8 0 base8_0 = true := by
  have h : (initialOK (boxAt 8 0) (cachedGrid 8 0) base8_0 &&
      basicTree 8 0 base8_0) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_0 : Prepared 8 0 := Or.inr ⟨base8_0,init8_0⟩
def base8_1 : Nat := baseWord 8 1
theorem init8_1 : initialOK (boxAt 8 1) (cachedGrid 8 1) base8_1 = true ∧
    basicTree 8 1 base8_1 = true := by
  have h : (initialOK (boxAt 8 1) (cachedGrid 8 1) base8_1 &&
      basicTree 8 1 base8_1) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_1 : Prepared 8 1 := Or.inr ⟨base8_1,init8_1⟩
def base8_2 : Nat := baseWord 8 2
theorem init8_2 : initialOK (boxAt 8 2) (cachedGrid 8 2) base8_2 = true ∧
    basicTree 8 2 base8_2 = true := by
  have h : (initialOK (boxAt 8 2) (cachedGrid 8 2) base8_2 &&
      basicTree 8 2 base8_2) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_2 : Prepared 8 2 := Or.inr ⟨base8_2,init8_2⟩
def base8_3 : Nat := baseWord 8 3
theorem init8_3 : initialOK (boxAt 8 3) (cachedGrid 8 3) base8_3 = true ∧
    basicTree 8 3 base8_3 = true := by
  have h : (initialOK (boxAt 8 3) (cachedGrid 8 3) base8_3 &&
      basicTree 8 3 base8_3) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_3 : Prepared 8 3 := Or.inr ⟨base8_3,init8_3⟩
def base8_4 : Nat := baseWord 8 4
theorem init8_4 : initialOK (boxAt 8 4) (cachedGrid 8 4) base8_4 = true ∧
    basicTree 8 4 base8_4 = true := by
  have h : (initialOK (boxAt 8 4) (cachedGrid 8 4) base8_4 &&
      basicTree 8 4 base8_4) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_4 : Prepared 8 4 := Or.inr ⟨base8_4,init8_4⟩
def base8_5 : Nat := baseWord 8 5
theorem init8_5 : initialOK (boxAt 8 5) (cachedGrid 8 5) base8_5 = true ∧
    basicTree 8 5 base8_5 = true := by
  have h : (initialOK (boxAt 8 5) (cachedGrid 8 5) base8_5 &&
      basicTree 8 5 base8_5) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_5 : Prepared 8 5 := Or.inr ⟨base8_5,init8_5⟩
def base8_6 : Nat := baseWord 8 6
theorem init8_6 : initialOK (boxAt 8 6) (cachedGrid 8 6) base8_6 = true ∧
    basicTree 8 6 base8_6 = true := by
  have h : (initialOK (boxAt 8 6) (cachedGrid 8 6) base8_6 &&
      basicTree 8 6 base8_6) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_6 : Prepared 8 6 := Or.inr ⟨base8_6,init8_6⟩
def base8_7 : Nat := baseWord 8 7
theorem init8_7 : initialOK (boxAt 8 7) (cachedGrid 8 7) base8_7 = true ∧
    basicTree 8 7 base8_7 = true := by
  have h : (initialOK (boxAt 8 7) (cachedGrid 8 7) base8_7 &&
      basicTree 8 7 base8_7) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_7 : Prepared 8 7 := Or.inr ⟨base8_7,init8_7⟩
def base8_8 : Nat := baseWord 8 8
theorem init8_8 : initialOK (boxAt 8 8) (cachedGrid 8 8) base8_8 = true ∧
    basicTree 8 8 base8_8 = true := by
  have h : (initialOK (boxAt 8 8) (cachedGrid 8 8) base8_8 &&
      basicTree 8 8 base8_8) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_8 : Prepared 8 8 := Or.inr ⟨base8_8,init8_8⟩
def base8_9 : Nat := baseWord 8 9
theorem init8_9 : initialOK (boxAt 8 9) (cachedGrid 8 9) base8_9 = true ∧
    basicTree 8 9 base8_9 = true := by
  have h : (initialOK (boxAt 8 9) (cachedGrid 8 9) base8_9 &&
      basicTree 8 9 base8_9) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_9 : Prepared 8 9 := Or.inr ⟨base8_9,init8_9⟩
def base8_10 : Nat := baseWord 8 10
theorem init8_10 : initialOK (boxAt 8 10) (cachedGrid 8 10) base8_10 = true ∧
    basicTree 8 10 base8_10 = true := by
  have h : (initialOK (boxAt 8 10) (cachedGrid 8 10) base8_10 &&
      basicTree 8 10 base8_10) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_10 : Prepared 8 10 := Or.inr ⟨base8_10,init8_10⟩
def base8_11 : Nat := baseWord 8 11
theorem init8_11 : initialOK (boxAt 8 11) (cachedGrid 8 11) base8_11 = true ∧
    basicTree 8 11 base8_11 = true := by
  have h : (initialOK (boxAt 8 11) (cachedGrid 8 11) base8_11 &&
      basicTree 8 11 base8_11) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_11 : Prepared 8 11 := Or.inr ⟨base8_11,init8_11⟩
def base8_12 : Nat := baseWord 8 12
theorem init8_12 : initialOK (boxAt 8 12) (cachedGrid 8 12) base8_12 = true ∧
    basicTree 8 12 base8_12 = true := by
  have h : (initialOK (boxAt 8 12) (cachedGrid 8 12) base8_12 &&
      basicTree 8 12 base8_12) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_12 : Prepared 8 12 := Or.inr ⟨base8_12,init8_12⟩
def base8_13 : Nat := baseWord 8 13
theorem init8_13 : initialOK (boxAt 8 13) (cachedGrid 8 13) base8_13 = true ∧
    basicTree 8 13 base8_13 = true := by
  have h : (initialOK (boxAt 8 13) (cachedGrid 8 13) base8_13 &&
      basicTree 8 13 base8_13) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_13 : Prepared 8 13 := Or.inr ⟨base8_13,init8_13⟩
def base8_14 : Nat := baseWord 8 14
theorem init8_14 : initialOK (boxAt 8 14) (cachedGrid 8 14) base8_14 = true ∧
    basicTree 8 14 base8_14 = true := by
  have h : (initialOK (boxAt 8 14) (cachedGrid 8 14) base8_14 &&
      basicTree 8 14 base8_14) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_14 : Prepared 8 14 := Or.inr ⟨base8_14,init8_14⟩
def base8_15 : Nat := baseWord 8 15
theorem init8_15 : initialOK (boxAt 8 15) (cachedGrid 8 15) base8_15 = true ∧
    basicTree 8 15 base8_15 = true := by
  have h : (initialOK (boxAt 8 15) (cachedGrid 8 15) base8_15 &&
      basicTree 8 15 base8_15) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_15 : Prepared 8 15 := Or.inr ⟨base8_15,init8_15⟩

end Stage8Universal.D512
