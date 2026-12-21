import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base84_0 : Nat := baseWord 84 0
theorem init84_0 : initialOK (boxAt 84 0) (cachedGrid 84 0) base84_0 = true ∧
    basicTree 84 0 base84_0 = true := by
  have h : (initialOK (boxAt 84 0) (cachedGrid 84 0) base84_0 &&
      basicTree 84 0 base84_0) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_0 : Prepared 84 0 := Or.inr ⟨base84_0,init84_0⟩
def base84_1 : Nat := baseWord 84 1
theorem init84_1 : initialOK (boxAt 84 1) (cachedGrid 84 1) base84_1 = true ∧
    basicTree 84 1 base84_1 = true := by
  have h : (initialOK (boxAt 84 1) (cachedGrid 84 1) base84_1 &&
      basicTree 84 1 base84_1) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_1 : Prepared 84 1 := Or.inr ⟨base84_1,init84_1⟩
def base84_2 : Nat := baseWord 84 2
theorem init84_2 : initialOK (boxAt 84 2) (cachedGrid 84 2) base84_2 = true ∧
    basicTree 84 2 base84_2 = true := by
  have h : (initialOK (boxAt 84 2) (cachedGrid 84 2) base84_2 &&
      basicTree 84 2 base84_2) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_2 : Prepared 84 2 := Or.inr ⟨base84_2,init84_2⟩
def base84_3 : Nat := baseWord 84 3
theorem init84_3 : initialOK (boxAt 84 3) (cachedGrid 84 3) base84_3 = true ∧
    basicTree 84 3 base84_3 = true := by
  have h : (initialOK (boxAt 84 3) (cachedGrid 84 3) base84_3 &&
      basicTree 84 3 base84_3) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_3 : Prepared 84 3 := Or.inr ⟨base84_3,init84_3⟩
def base84_4 : Nat := baseWord 84 4
theorem init84_4 : initialOK (boxAt 84 4) (cachedGrid 84 4) base84_4 = true ∧
    basicTree 84 4 base84_4 = true := by
  have h : (initialOK (boxAt 84 4) (cachedGrid 84 4) base84_4 &&
      basicTree 84 4 base84_4) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_4 : Prepared 84 4 := Or.inr ⟨base84_4,init84_4⟩
def base84_5 : Nat := baseWord 84 5
theorem init84_5 : initialOK (boxAt 84 5) (cachedGrid 84 5) base84_5 = true ∧
    basicTree 84 5 base84_5 = true := by
  have h : (initialOK (boxAt 84 5) (cachedGrid 84 5) base84_5 &&
      basicTree 84 5 base84_5) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_5 : Prepared 84 5 := Or.inr ⟨base84_5,init84_5⟩
def base84_6 : Nat := baseWord 84 6
theorem init84_6 : initialOK (boxAt 84 6) (cachedGrid 84 6) base84_6 = true ∧
    basicTree 84 6 base84_6 = true := by
  have h : (initialOK (boxAt 84 6) (cachedGrid 84 6) base84_6 &&
      basicTree 84 6 base84_6) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_6 : Prepared 84 6 := Or.inr ⟨base84_6,init84_6⟩
def base84_7 : Nat := baseWord 84 7
theorem init84_7 : initialOK (boxAt 84 7) (cachedGrid 84 7) base84_7 = true ∧
    basicTree 84 7 base84_7 = true := by
  have h : (initialOK (boxAt 84 7) (cachedGrid 84 7) base84_7 &&
      basicTree 84 7 base84_7) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_7 : Prepared 84 7 := Or.inr ⟨base84_7,init84_7⟩
def base84_8 : Nat := baseWord 84 8
theorem init84_8 : initialOK (boxAt 84 8) (cachedGrid 84 8) base84_8 = true ∧
    basicTree 84 8 base84_8 = true := by
  have h : (initialOK (boxAt 84 8) (cachedGrid 84 8) base84_8 &&
      basicTree 84 8 base84_8) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_8 : Prepared 84 8 := Or.inr ⟨base84_8,init84_8⟩
def base84_9 : Nat := baseWord 84 9
theorem init84_9 : initialOK (boxAt 84 9) (cachedGrid 84 9) base84_9 = true ∧
    basicTree 84 9 base84_9 = true := by
  have h : (initialOK (boxAt 84 9) (cachedGrid 84 9) base84_9 &&
      basicTree 84 9 base84_9) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_9 : Prepared 84 9 := Or.inr ⟨base84_9,init84_9⟩
def base84_10 : Nat := baseWord 84 10
theorem init84_10 : initialOK (boxAt 84 10) (cachedGrid 84 10) base84_10 = true ∧
    basicTree 84 10 base84_10 = true := by
  have h : (initialOK (boxAt 84 10) (cachedGrid 84 10) base84_10 &&
      basicTree 84 10 base84_10) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_10 : Prepared 84 10 := Or.inr ⟨base84_10,init84_10⟩
def base84_11 : Nat := baseWord 84 11
theorem init84_11 : initialOK (boxAt 84 11) (cachedGrid 84 11) base84_11 = true ∧
    basicTree 84 11 base84_11 = true := by
  have h : (initialOK (boxAt 84 11) (cachedGrid 84 11) base84_11 &&
      basicTree 84 11 base84_11) = true := by
    rw [basicTree, treeAt_row 84 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep84_11 : Prepared 84 11 := Or.inr ⟨base84_11,init84_11⟩
theorem prep84_12 : Prepared 84 12 := Or.inl (by decide +kernel)
theorem prep84_13 : Prepared 84 13 := Or.inl (by decide +kernel)
theorem prep84_14 : Prepared 84 14 := Or.inl (by decide +kernel)
theorem prep84_15 : Prepared 84 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
