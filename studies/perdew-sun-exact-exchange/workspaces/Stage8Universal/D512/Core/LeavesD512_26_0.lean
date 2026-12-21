import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base26_0 : Nat := baseWord 26 0
theorem init26_0 : initialOK (boxAt 26 0) (cachedGrid 26 0) base26_0 = true ∧
    basicTree 26 0 base26_0 = true := by
  have h : (initialOK (boxAt 26 0) (cachedGrid 26 0) base26_0 &&
      basicTree 26 0 base26_0) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_0 : Prepared 26 0 := Or.inr ⟨base26_0,init26_0⟩
def base26_1 : Nat := baseWord 26 1
theorem init26_1 : initialOK (boxAt 26 1) (cachedGrid 26 1) base26_1 = true ∧
    basicTree 26 1 base26_1 = true := by
  have h : (initialOK (boxAt 26 1) (cachedGrid 26 1) base26_1 &&
      basicTree 26 1 base26_1) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_1 : Prepared 26 1 := Or.inr ⟨base26_1,init26_1⟩
def base26_2 : Nat := baseWord 26 2
theorem init26_2 : initialOK (boxAt 26 2) (cachedGrid 26 2) base26_2 = true ∧
    basicTree 26 2 base26_2 = true := by
  have h : (initialOK (boxAt 26 2) (cachedGrid 26 2) base26_2 &&
      basicTree 26 2 base26_2) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_2 : Prepared 26 2 := Or.inr ⟨base26_2,init26_2⟩
def base26_3 : Nat := baseWord 26 3
theorem init26_3 : initialOK (boxAt 26 3) (cachedGrid 26 3) base26_3 = true ∧
    basicTree 26 3 base26_3 = true := by
  have h : (initialOK (boxAt 26 3) (cachedGrid 26 3) base26_3 &&
      basicTree 26 3 base26_3) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_3 : Prepared 26 3 := Or.inr ⟨base26_3,init26_3⟩
def base26_4 : Nat := baseWord 26 4
theorem init26_4 : initialOK (boxAt 26 4) (cachedGrid 26 4) base26_4 = true ∧
    basicTree 26 4 base26_4 = true := by
  have h : (initialOK (boxAt 26 4) (cachedGrid 26 4) base26_4 &&
      basicTree 26 4 base26_4) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_4 : Prepared 26 4 := Or.inr ⟨base26_4,init26_4⟩
def base26_5 : Nat := baseWord 26 5
theorem init26_5 : initialOK (boxAt 26 5) (cachedGrid 26 5) base26_5 = true ∧
    basicTree 26 5 base26_5 = true := by
  have h : (initialOK (boxAt 26 5) (cachedGrid 26 5) base26_5 &&
      basicTree 26 5 base26_5) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_5 : Prepared 26 5 := Or.inr ⟨base26_5,init26_5⟩
def base26_6 : Nat := baseWord 26 6
theorem init26_6 : initialOK (boxAt 26 6) (cachedGrid 26 6) base26_6 = true ∧
    basicTree 26 6 base26_6 = true := by
  have h : (initialOK (boxAt 26 6) (cachedGrid 26 6) base26_6 &&
      basicTree 26 6 base26_6) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_6 : Prepared 26 6 := Or.inr ⟨base26_6,init26_6⟩
def base26_7 : Nat := baseWord 26 7
theorem init26_7 : initialOK (boxAt 26 7) (cachedGrid 26 7) base26_7 = true ∧
    basicTree 26 7 base26_7 = true := by
  have h : (initialOK (boxAt 26 7) (cachedGrid 26 7) base26_7 &&
      basicTree 26 7 base26_7) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_7 : Prepared 26 7 := Or.inr ⟨base26_7,init26_7⟩
def base26_8 : Nat := baseWord 26 8
theorem init26_8 : initialOK (boxAt 26 8) (cachedGrid 26 8) base26_8 = true ∧
    basicTree 26 8 base26_8 = true := by
  have h : (initialOK (boxAt 26 8) (cachedGrid 26 8) base26_8 &&
      basicTree 26 8 base26_8) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_8 : Prepared 26 8 := Or.inr ⟨base26_8,init26_8⟩
def base26_9 : Nat := baseWord 26 9
theorem init26_9 : initialOK (boxAt 26 9) (cachedGrid 26 9) base26_9 = true ∧
    basicTree 26 9 base26_9 = true := by
  have h : (initialOK (boxAt 26 9) (cachedGrid 26 9) base26_9 &&
      basicTree 26 9 base26_9) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_9 : Prepared 26 9 := Or.inr ⟨base26_9,init26_9⟩
def base26_10 : Nat := baseWord 26 10
theorem init26_10 : initialOK (boxAt 26 10) (cachedGrid 26 10) base26_10 = true ∧
    basicTree 26 10 base26_10 = true := by
  have h : (initialOK (boxAt 26 10) (cachedGrid 26 10) base26_10 &&
      basicTree 26 10 base26_10) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_10 : Prepared 26 10 := Or.inr ⟨base26_10,init26_10⟩
def base26_11 : Nat := baseWord 26 11
theorem init26_11 : initialOK (boxAt 26 11) (cachedGrid 26 11) base26_11 = true ∧
    basicTree 26 11 base26_11 = true := by
  have h : (initialOK (boxAt 26 11) (cachedGrid 26 11) base26_11 &&
      basicTree 26 11 base26_11) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_11 : Prepared 26 11 := Or.inr ⟨base26_11,init26_11⟩
def base26_12 : Nat := baseWord 26 12
theorem init26_12 : initialOK (boxAt 26 12) (cachedGrid 26 12) base26_12 = true ∧
    basicTree 26 12 base26_12 = true := by
  have h : (initialOK (boxAt 26 12) (cachedGrid 26 12) base26_12 &&
      basicTree 26 12 base26_12) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_12 : Prepared 26 12 := Or.inr ⟨base26_12,init26_12⟩
def base26_13 : Nat := baseWord 26 13
theorem init26_13 : initialOK (boxAt 26 13) (cachedGrid 26 13) base26_13 = true ∧
    basicTree 26 13 base26_13 = true := by
  have h : (initialOK (boxAt 26 13) (cachedGrid 26 13) base26_13 &&
      basicTree 26 13 base26_13) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_13 : Prepared 26 13 := Or.inr ⟨base26_13,init26_13⟩
def base26_14 : Nat := baseWord 26 14
theorem init26_14 : initialOK (boxAt 26 14) (cachedGrid 26 14) base26_14 = true ∧
    basicTree 26 14 base26_14 = true := by
  have h : (initialOK (boxAt 26 14) (cachedGrid 26 14) base26_14 &&
      basicTree 26 14 base26_14) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_14 : Prepared 26 14 := Or.inr ⟨base26_14,init26_14⟩
def base26_15 : Nat := baseWord 26 15
theorem init26_15 : initialOK (boxAt 26 15) (cachedGrid 26 15) base26_15 = true ∧
    basicTree 26 15 base26_15 = true := by
  have h : (initialOK (boxAt 26 15) (cachedGrid 26 15) base26_15 &&
      basicTree 26 15 base26_15) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_15 : Prepared 26 15 := Or.inr ⟨base26_15,init26_15⟩

end Stage8Universal.D512
