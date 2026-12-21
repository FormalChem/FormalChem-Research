import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base32_0 : Nat := baseWord 32 0
theorem init32_0 : initialOK (boxAt 32 0) (cachedGrid 32 0) base32_0 = true ∧
    basicTree 32 0 base32_0 = true := by
  have h : (initialOK (boxAt 32 0) (cachedGrid 32 0) base32_0 &&
      basicTree 32 0 base32_0) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_0 : Prepared 32 0 := Or.inr ⟨base32_0,init32_0⟩
def base32_1 : Nat := baseWord 32 1
theorem init32_1 : initialOK (boxAt 32 1) (cachedGrid 32 1) base32_1 = true ∧
    basicTree 32 1 base32_1 = true := by
  have h : (initialOK (boxAt 32 1) (cachedGrid 32 1) base32_1 &&
      basicTree 32 1 base32_1) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_1 : Prepared 32 1 := Or.inr ⟨base32_1,init32_1⟩
def base32_2 : Nat := baseWord 32 2
theorem init32_2 : initialOK (boxAt 32 2) (cachedGrid 32 2) base32_2 = true ∧
    basicTree 32 2 base32_2 = true := by
  have h : (initialOK (boxAt 32 2) (cachedGrid 32 2) base32_2 &&
      basicTree 32 2 base32_2) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_2 : Prepared 32 2 := Or.inr ⟨base32_2,init32_2⟩
def base32_3 : Nat := baseWord 32 3
theorem init32_3 : initialOK (boxAt 32 3) (cachedGrid 32 3) base32_3 = true ∧
    basicTree 32 3 base32_3 = true := by
  have h : (initialOK (boxAt 32 3) (cachedGrid 32 3) base32_3 &&
      basicTree 32 3 base32_3) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_3 : Prepared 32 3 := Or.inr ⟨base32_3,init32_3⟩
def base32_4 : Nat := baseWord 32 4
theorem init32_4 : initialOK (boxAt 32 4) (cachedGrid 32 4) base32_4 = true ∧
    basicTree 32 4 base32_4 = true := by
  have h : (initialOK (boxAt 32 4) (cachedGrid 32 4) base32_4 &&
      basicTree 32 4 base32_4) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_4 : Prepared 32 4 := Or.inr ⟨base32_4,init32_4⟩
def base32_5 : Nat := baseWord 32 5
theorem init32_5 : initialOK (boxAt 32 5) (cachedGrid 32 5) base32_5 = true ∧
    basicTree 32 5 base32_5 = true := by
  have h : (initialOK (boxAt 32 5) (cachedGrid 32 5) base32_5 &&
      basicTree 32 5 base32_5) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_5 : Prepared 32 5 := Or.inr ⟨base32_5,init32_5⟩
def base32_6 : Nat := baseWord 32 6
theorem init32_6 : initialOK (boxAt 32 6) (cachedGrid 32 6) base32_6 = true ∧
    basicTree 32 6 base32_6 = true := by
  have h : (initialOK (boxAt 32 6) (cachedGrid 32 6) base32_6 &&
      basicTree 32 6 base32_6) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_6 : Prepared 32 6 := Or.inr ⟨base32_6,init32_6⟩
def base32_7 : Nat := baseWord 32 7
theorem init32_7 : initialOK (boxAt 32 7) (cachedGrid 32 7) base32_7 = true ∧
    basicTree 32 7 base32_7 = true := by
  have h : (initialOK (boxAt 32 7) (cachedGrid 32 7) base32_7 &&
      basicTree 32 7 base32_7) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_7 : Prepared 32 7 := Or.inr ⟨base32_7,init32_7⟩
def base32_8 : Nat := baseWord 32 8
theorem init32_8 : initialOK (boxAt 32 8) (cachedGrid 32 8) base32_8 = true ∧
    basicTree 32 8 base32_8 = true := by
  have h : (initialOK (boxAt 32 8) (cachedGrid 32 8) base32_8 &&
      basicTree 32 8 base32_8) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_8 : Prepared 32 8 := Or.inr ⟨base32_8,init32_8⟩
def base32_9 : Nat := baseWord 32 9
theorem init32_9 : initialOK (boxAt 32 9) (cachedGrid 32 9) base32_9 = true ∧
    basicTree 32 9 base32_9 = true := by
  have h : (initialOK (boxAt 32 9) (cachedGrid 32 9) base32_9 &&
      basicTree 32 9 base32_9) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_9 : Prepared 32 9 := Or.inr ⟨base32_9,init32_9⟩
def base32_10 : Nat := baseWord 32 10
theorem init32_10 : initialOK (boxAt 32 10) (cachedGrid 32 10) base32_10 = true ∧
    basicTree 32 10 base32_10 = true := by
  have h : (initialOK (boxAt 32 10) (cachedGrid 32 10) base32_10 &&
      basicTree 32 10 base32_10) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_10 : Prepared 32 10 := Or.inr ⟨base32_10,init32_10⟩
def base32_11 : Nat := baseWord 32 11
theorem init32_11 : initialOK (boxAt 32 11) (cachedGrid 32 11) base32_11 = true ∧
    basicTree 32 11 base32_11 = true := by
  have h : (initialOK (boxAt 32 11) (cachedGrid 32 11) base32_11 &&
      basicTree 32 11 base32_11) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_11 : Prepared 32 11 := Or.inr ⟨base32_11,init32_11⟩
def base32_12 : Nat := baseWord 32 12
theorem init32_12 : initialOK (boxAt 32 12) (cachedGrid 32 12) base32_12 = true ∧
    basicTree 32 12 base32_12 = true := by
  have h : (initialOK (boxAt 32 12) (cachedGrid 32 12) base32_12 &&
      basicTree 32 12 base32_12) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_12 : Prepared 32 12 := Or.inr ⟨base32_12,init32_12⟩
def base32_13 : Nat := baseWord 32 13
theorem init32_13 : initialOK (boxAt 32 13) (cachedGrid 32 13) base32_13 = true ∧
    basicTree 32 13 base32_13 = true := by
  have h : (initialOK (boxAt 32 13) (cachedGrid 32 13) base32_13 &&
      basicTree 32 13 base32_13) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_13 : Prepared 32 13 := Or.inr ⟨base32_13,init32_13⟩
def base32_14 : Nat := baseWord 32 14
theorem init32_14 : initialOK (boxAt 32 14) (cachedGrid 32 14) base32_14 = true ∧
    basicTree 32 14 base32_14 = true := by
  have h : (initialOK (boxAt 32 14) (cachedGrid 32 14) base32_14 &&
      basicTree 32 14 base32_14) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_14 : Prepared 32 14 := Or.inr ⟨base32_14,init32_14⟩
def base32_15 : Nat := baseWord 32 15
theorem init32_15 : initialOK (boxAt 32 15) (cachedGrid 32 15) base32_15 = true ∧
    basicTree 32 15 base32_15 = true := by
  have h : (initialOK (boxAt 32 15) (cachedGrid 32 15) base32_15 &&
      basicTree 32 15 base32_15) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_15 : Prepared 32 15 := Or.inr ⟨base32_15,init32_15⟩

end Stage8Universal.D512
