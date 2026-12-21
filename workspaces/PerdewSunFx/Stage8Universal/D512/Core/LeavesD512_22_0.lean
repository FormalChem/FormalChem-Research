import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_0 : Nat := baseWord 22 0
theorem init22_0 : initialOK (boxAt 22 0) (cachedGrid 22 0) base22_0 = true ∧
    basicTree 22 0 base22_0 = true := by
  have h : (initialOK (boxAt 22 0) (cachedGrid 22 0) base22_0 &&
      basicTree 22 0 base22_0) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_0 : Prepared 22 0 := Or.inr ⟨base22_0,init22_0⟩
def base22_1 : Nat := baseWord 22 1
theorem init22_1 : initialOK (boxAt 22 1) (cachedGrid 22 1) base22_1 = true ∧
    basicTree 22 1 base22_1 = true := by
  have h : (initialOK (boxAt 22 1) (cachedGrid 22 1) base22_1 &&
      basicTree 22 1 base22_1) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_1 : Prepared 22 1 := Or.inr ⟨base22_1,init22_1⟩
def base22_2 : Nat := baseWord 22 2
theorem init22_2 : initialOK (boxAt 22 2) (cachedGrid 22 2) base22_2 = true ∧
    basicTree 22 2 base22_2 = true := by
  have h : (initialOK (boxAt 22 2) (cachedGrid 22 2) base22_2 &&
      basicTree 22 2 base22_2) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_2 : Prepared 22 2 := Or.inr ⟨base22_2,init22_2⟩
def base22_3 : Nat := baseWord 22 3
theorem init22_3 : initialOK (boxAt 22 3) (cachedGrid 22 3) base22_3 = true ∧
    basicTree 22 3 base22_3 = true := by
  have h : (initialOK (boxAt 22 3) (cachedGrid 22 3) base22_3 &&
      basicTree 22 3 base22_3) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_3 : Prepared 22 3 := Or.inr ⟨base22_3,init22_3⟩
def base22_4 : Nat := baseWord 22 4
theorem init22_4 : initialOK (boxAt 22 4) (cachedGrid 22 4) base22_4 = true ∧
    basicTree 22 4 base22_4 = true := by
  have h : (initialOK (boxAt 22 4) (cachedGrid 22 4) base22_4 &&
      basicTree 22 4 base22_4) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_4 : Prepared 22 4 := Or.inr ⟨base22_4,init22_4⟩
def base22_5 : Nat := baseWord 22 5
theorem init22_5 : initialOK (boxAt 22 5) (cachedGrid 22 5) base22_5 = true ∧
    basicTree 22 5 base22_5 = true := by
  have h : (initialOK (boxAt 22 5) (cachedGrid 22 5) base22_5 &&
      basicTree 22 5 base22_5) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_5 : Prepared 22 5 := Or.inr ⟨base22_5,init22_5⟩
def base22_6 : Nat := baseWord 22 6
theorem init22_6 : initialOK (boxAt 22 6) (cachedGrid 22 6) base22_6 = true ∧
    basicTree 22 6 base22_6 = true := by
  have h : (initialOK (boxAt 22 6) (cachedGrid 22 6) base22_6 &&
      basicTree 22 6 base22_6) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_6 : Prepared 22 6 := Or.inr ⟨base22_6,init22_6⟩
def base22_7 : Nat := baseWord 22 7
theorem init22_7 : initialOK (boxAt 22 7) (cachedGrid 22 7) base22_7 = true ∧
    basicTree 22 7 base22_7 = true := by
  have h : (initialOK (boxAt 22 7) (cachedGrid 22 7) base22_7 &&
      basicTree 22 7 base22_7) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_7 : Prepared 22 7 := Or.inr ⟨base22_7,init22_7⟩
def base22_8 : Nat := baseWord 22 8
theorem init22_8 : initialOK (boxAt 22 8) (cachedGrid 22 8) base22_8 = true ∧
    basicTree 22 8 base22_8 = true := by
  have h : (initialOK (boxAt 22 8) (cachedGrid 22 8) base22_8 &&
      basicTree 22 8 base22_8) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_8 : Prepared 22 8 := Or.inr ⟨base22_8,init22_8⟩
def base22_9 : Nat := baseWord 22 9
theorem init22_9 : initialOK (boxAt 22 9) (cachedGrid 22 9) base22_9 = true ∧
    basicTree 22 9 base22_9 = true := by
  have h : (initialOK (boxAt 22 9) (cachedGrid 22 9) base22_9 &&
      basicTree 22 9 base22_9) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_9 : Prepared 22 9 := Or.inr ⟨base22_9,init22_9⟩
def base22_10 : Nat := baseWord 22 10
theorem init22_10 : initialOK (boxAt 22 10) (cachedGrid 22 10) base22_10 = true ∧
    basicTree 22 10 base22_10 = true := by
  have h : (initialOK (boxAt 22 10) (cachedGrid 22 10) base22_10 &&
      basicTree 22 10 base22_10) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_10 : Prepared 22 10 := Or.inr ⟨base22_10,init22_10⟩
def base22_11 : Nat := baseWord 22 11
theorem init22_11 : initialOK (boxAt 22 11) (cachedGrid 22 11) base22_11 = true ∧
    basicTree 22 11 base22_11 = true := by
  have h : (initialOK (boxAt 22 11) (cachedGrid 22 11) base22_11 &&
      basicTree 22 11 base22_11) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_11 : Prepared 22 11 := Or.inr ⟨base22_11,init22_11⟩
def base22_12 : Nat := baseWord 22 12
theorem init22_12 : initialOK (boxAt 22 12) (cachedGrid 22 12) base22_12 = true ∧
    basicTree 22 12 base22_12 = true := by
  have h : (initialOK (boxAt 22 12) (cachedGrid 22 12) base22_12 &&
      basicTree 22 12 base22_12) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_12 : Prepared 22 12 := Or.inr ⟨base22_12,init22_12⟩
def base22_13 : Nat := baseWord 22 13
theorem init22_13 : initialOK (boxAt 22 13) (cachedGrid 22 13) base22_13 = true ∧
    basicTree 22 13 base22_13 = true := by
  have h : (initialOK (boxAt 22 13) (cachedGrid 22 13) base22_13 &&
      basicTree 22 13 base22_13) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_13 : Prepared 22 13 := Or.inr ⟨base22_13,init22_13⟩
def base22_14 : Nat := baseWord 22 14
theorem init22_14 : initialOK (boxAt 22 14) (cachedGrid 22 14) base22_14 = true ∧
    basicTree 22 14 base22_14 = true := by
  have h : (initialOK (boxAt 22 14) (cachedGrid 22 14) base22_14 &&
      basicTree 22 14 base22_14) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_14 : Prepared 22 14 := Or.inr ⟨base22_14,init22_14⟩
def base22_15 : Nat := baseWord 22 15
theorem init22_15 : initialOK (boxAt 22 15) (cachedGrid 22 15) base22_15 = true ∧
    basicTree 22 15 base22_15 = true := by
  have h : (initialOK (boxAt 22 15) (cachedGrid 22 15) base22_15 &&
      basicTree 22 15 base22_15) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_15 : Prepared 22 15 := Or.inr ⟨base22_15,init22_15⟩

end Stage8Universal.D512
