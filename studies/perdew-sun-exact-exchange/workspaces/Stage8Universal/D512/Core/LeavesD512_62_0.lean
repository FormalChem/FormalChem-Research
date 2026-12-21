import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base62_0 : Nat := baseWord 62 0
theorem init62_0 : initialOK (boxAt 62 0) (cachedGrid 62 0) base62_0 = true ∧
    basicTree 62 0 base62_0 = true := by
  have h : (initialOK (boxAt 62 0) (cachedGrid 62 0) base62_0 &&
      basicTree 62 0 base62_0) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_0 : Prepared 62 0 := Or.inr ⟨base62_0,init62_0⟩
def base62_1 : Nat := baseWord 62 1
theorem init62_1 : initialOK (boxAt 62 1) (cachedGrid 62 1) base62_1 = true ∧
    basicTree 62 1 base62_1 = true := by
  have h : (initialOK (boxAt 62 1) (cachedGrid 62 1) base62_1 &&
      basicTree 62 1 base62_1) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_1 : Prepared 62 1 := Or.inr ⟨base62_1,init62_1⟩
def base62_2 : Nat := baseWord 62 2
theorem init62_2 : initialOK (boxAt 62 2) (cachedGrid 62 2) base62_2 = true ∧
    basicTree 62 2 base62_2 = true := by
  have h : (initialOK (boxAt 62 2) (cachedGrid 62 2) base62_2 &&
      basicTree 62 2 base62_2) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_2 : Prepared 62 2 := Or.inr ⟨base62_2,init62_2⟩
def base62_3 : Nat := baseWord 62 3
theorem init62_3 : initialOK (boxAt 62 3) (cachedGrid 62 3) base62_3 = true ∧
    basicTree 62 3 base62_3 = true := by
  have h : (initialOK (boxAt 62 3) (cachedGrid 62 3) base62_3 &&
      basicTree 62 3 base62_3) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_3 : Prepared 62 3 := Or.inr ⟨base62_3,init62_3⟩
def base62_4 : Nat := baseWord 62 4
theorem init62_4 : initialOK (boxAt 62 4) (cachedGrid 62 4) base62_4 = true ∧
    basicTree 62 4 base62_4 = true := by
  have h : (initialOK (boxAt 62 4) (cachedGrid 62 4) base62_4 &&
      basicTree 62 4 base62_4) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_4 : Prepared 62 4 := Or.inr ⟨base62_4,init62_4⟩
def base62_5 : Nat := baseWord 62 5
theorem init62_5 : initialOK (boxAt 62 5) (cachedGrid 62 5) base62_5 = true ∧
    basicTree 62 5 base62_5 = true := by
  have h : (initialOK (boxAt 62 5) (cachedGrid 62 5) base62_5 &&
      basicTree 62 5 base62_5) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_5 : Prepared 62 5 := Or.inr ⟨base62_5,init62_5⟩
def base62_6 : Nat := baseWord 62 6
theorem init62_6 : initialOK (boxAt 62 6) (cachedGrid 62 6) base62_6 = true ∧
    basicTree 62 6 base62_6 = true := by
  have h : (initialOK (boxAt 62 6) (cachedGrid 62 6) base62_6 &&
      basicTree 62 6 base62_6) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_6 : Prepared 62 6 := Or.inr ⟨base62_6,init62_6⟩
def base62_7 : Nat := baseWord 62 7
theorem init62_7 : initialOK (boxAt 62 7) (cachedGrid 62 7) base62_7 = true ∧
    basicTree 62 7 base62_7 = true := by
  have h : (initialOK (boxAt 62 7) (cachedGrid 62 7) base62_7 &&
      basicTree 62 7 base62_7) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_7 : Prepared 62 7 := Or.inr ⟨base62_7,init62_7⟩
def base62_8 : Nat := baseWord 62 8
theorem init62_8 : initialOK (boxAt 62 8) (cachedGrid 62 8) base62_8 = true ∧
    basicTree 62 8 base62_8 = true := by
  have h : (initialOK (boxAt 62 8) (cachedGrid 62 8) base62_8 &&
      basicTree 62 8 base62_8) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_8 : Prepared 62 8 := Or.inr ⟨base62_8,init62_8⟩
def base62_9 : Nat := baseWord 62 9
theorem init62_9 : initialOK (boxAt 62 9) (cachedGrid 62 9) base62_9 = true ∧
    basicTree 62 9 base62_9 = true := by
  have h : (initialOK (boxAt 62 9) (cachedGrid 62 9) base62_9 &&
      basicTree 62 9 base62_9) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_9 : Prepared 62 9 := Or.inr ⟨base62_9,init62_9⟩
def base62_10 : Nat := baseWord 62 10
theorem init62_10 : initialOK (boxAt 62 10) (cachedGrid 62 10) base62_10 = true ∧
    basicTree 62 10 base62_10 = true := by
  have h : (initialOK (boxAt 62 10) (cachedGrid 62 10) base62_10 &&
      basicTree 62 10 base62_10) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_10 : Prepared 62 10 := Or.inr ⟨base62_10,init62_10⟩
def base62_11 : Nat := baseWord 62 11
theorem init62_11 : initialOK (boxAt 62 11) (cachedGrid 62 11) base62_11 = true ∧
    basicTree 62 11 base62_11 = true := by
  have h : (initialOK (boxAt 62 11) (cachedGrid 62 11) base62_11 &&
      basicTree 62 11 base62_11) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_11 : Prepared 62 11 := Or.inr ⟨base62_11,init62_11⟩
def base62_12 : Nat := baseWord 62 12
theorem init62_12 : initialOK (boxAt 62 12) (cachedGrid 62 12) base62_12 = true ∧
    basicTree 62 12 base62_12 = true := by
  have h : (initialOK (boxAt 62 12) (cachedGrid 62 12) base62_12 &&
      basicTree 62 12 base62_12) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_12 : Prepared 62 12 := Or.inr ⟨base62_12,init62_12⟩
def base62_13 : Nat := baseWord 62 13
theorem init62_13 : initialOK (boxAt 62 13) (cachedGrid 62 13) base62_13 = true ∧
    basicTree 62 13 base62_13 = true := by
  have h : (initialOK (boxAt 62 13) (cachedGrid 62 13) base62_13 &&
      basicTree 62 13 base62_13) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_13 : Prepared 62 13 := Or.inr ⟨base62_13,init62_13⟩
def base62_14 : Nat := baseWord 62 14
theorem init62_14 : initialOK (boxAt 62 14) (cachedGrid 62 14) base62_14 = true ∧
    basicTree 62 14 base62_14 = true := by
  have h : (initialOK (boxAt 62 14) (cachedGrid 62 14) base62_14 &&
      basicTree 62 14 base62_14) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_14 : Prepared 62 14 := Or.inr ⟨base62_14,init62_14⟩
def base62_15 : Nat := baseWord 62 15
theorem init62_15 : initialOK (boxAt 62 15) (cachedGrid 62 15) base62_15 = true ∧
    basicTree 62 15 base62_15 = true := by
  have h : (initialOK (boxAt 62 15) (cachedGrid 62 15) base62_15 &&
      basicTree 62 15 base62_15) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_15 : Prepared 62 15 := Or.inr ⟨base62_15,init62_15⟩

end Stage8Universal.D512
