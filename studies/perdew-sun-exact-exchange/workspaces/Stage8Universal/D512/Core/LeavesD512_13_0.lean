import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_0 : Nat := baseWord 13 0
theorem init13_0 : initialOK (boxAt 13 0) (cachedGrid 13 0) base13_0 = true ∧
    basicTree 13 0 base13_0 = true := by
  have h : (initialOK (boxAt 13 0) (cachedGrid 13 0) base13_0 &&
      basicTree 13 0 base13_0) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_0 : Prepared 13 0 := Or.inr ⟨base13_0,init13_0⟩
def base13_1 : Nat := baseWord 13 1
theorem init13_1 : initialOK (boxAt 13 1) (cachedGrid 13 1) base13_1 = true ∧
    basicTree 13 1 base13_1 = true := by
  have h : (initialOK (boxAt 13 1) (cachedGrid 13 1) base13_1 &&
      basicTree 13 1 base13_1) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_1 : Prepared 13 1 := Or.inr ⟨base13_1,init13_1⟩
def base13_2 : Nat := baseWord 13 2
theorem init13_2 : initialOK (boxAt 13 2) (cachedGrid 13 2) base13_2 = true ∧
    basicTree 13 2 base13_2 = true := by
  have h : (initialOK (boxAt 13 2) (cachedGrid 13 2) base13_2 &&
      basicTree 13 2 base13_2) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_2 : Prepared 13 2 := Or.inr ⟨base13_2,init13_2⟩
def base13_3 : Nat := baseWord 13 3
theorem init13_3 : initialOK (boxAt 13 3) (cachedGrid 13 3) base13_3 = true ∧
    basicTree 13 3 base13_3 = true := by
  have h : (initialOK (boxAt 13 3) (cachedGrid 13 3) base13_3 &&
      basicTree 13 3 base13_3) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_3 : Prepared 13 3 := Or.inr ⟨base13_3,init13_3⟩
def base13_4 : Nat := baseWord 13 4
theorem init13_4 : initialOK (boxAt 13 4) (cachedGrid 13 4) base13_4 = true ∧
    basicTree 13 4 base13_4 = true := by
  have h : (initialOK (boxAt 13 4) (cachedGrid 13 4) base13_4 &&
      basicTree 13 4 base13_4) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_4 : Prepared 13 4 := Or.inr ⟨base13_4,init13_4⟩
def base13_5 : Nat := baseWord 13 5
theorem init13_5 : initialOK (boxAt 13 5) (cachedGrid 13 5) base13_5 = true ∧
    basicTree 13 5 base13_5 = true := by
  have h : (initialOK (boxAt 13 5) (cachedGrid 13 5) base13_5 &&
      basicTree 13 5 base13_5) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_5 : Prepared 13 5 := Or.inr ⟨base13_5,init13_5⟩
def base13_6 : Nat := baseWord 13 6
theorem init13_6 : initialOK (boxAt 13 6) (cachedGrid 13 6) base13_6 = true ∧
    basicTree 13 6 base13_6 = true := by
  have h : (initialOK (boxAt 13 6) (cachedGrid 13 6) base13_6 &&
      basicTree 13 6 base13_6) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_6 : Prepared 13 6 := Or.inr ⟨base13_6,init13_6⟩
def base13_7 : Nat := baseWord 13 7
theorem init13_7 : initialOK (boxAt 13 7) (cachedGrid 13 7) base13_7 = true ∧
    basicTree 13 7 base13_7 = true := by
  have h : (initialOK (boxAt 13 7) (cachedGrid 13 7) base13_7 &&
      basicTree 13 7 base13_7) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_7 : Prepared 13 7 := Or.inr ⟨base13_7,init13_7⟩
def base13_8 : Nat := baseWord 13 8
theorem init13_8 : initialOK (boxAt 13 8) (cachedGrid 13 8) base13_8 = true ∧
    basicTree 13 8 base13_8 = true := by
  have h : (initialOK (boxAt 13 8) (cachedGrid 13 8) base13_8 &&
      basicTree 13 8 base13_8) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_8 : Prepared 13 8 := Or.inr ⟨base13_8,init13_8⟩
def base13_9 : Nat := baseWord 13 9
theorem init13_9 : initialOK (boxAt 13 9) (cachedGrid 13 9) base13_9 = true ∧
    basicTree 13 9 base13_9 = true := by
  have h : (initialOK (boxAt 13 9) (cachedGrid 13 9) base13_9 &&
      basicTree 13 9 base13_9) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_9 : Prepared 13 9 := Or.inr ⟨base13_9,init13_9⟩
def base13_10 : Nat := baseWord 13 10
theorem init13_10 : initialOK (boxAt 13 10) (cachedGrid 13 10) base13_10 = true ∧
    basicTree 13 10 base13_10 = true := by
  have h : (initialOK (boxAt 13 10) (cachedGrid 13 10) base13_10 &&
      basicTree 13 10 base13_10) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_10 : Prepared 13 10 := Or.inr ⟨base13_10,init13_10⟩
def base13_11 : Nat := baseWord 13 11
theorem init13_11 : initialOK (boxAt 13 11) (cachedGrid 13 11) base13_11 = true ∧
    basicTree 13 11 base13_11 = true := by
  have h : (initialOK (boxAt 13 11) (cachedGrid 13 11) base13_11 &&
      basicTree 13 11 base13_11) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_11 : Prepared 13 11 := Or.inr ⟨base13_11,init13_11⟩
def base13_12 : Nat := baseWord 13 12
theorem init13_12 : initialOK (boxAt 13 12) (cachedGrid 13 12) base13_12 = true ∧
    basicTree 13 12 base13_12 = true := by
  have h : (initialOK (boxAt 13 12) (cachedGrid 13 12) base13_12 &&
      basicTree 13 12 base13_12) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_12 : Prepared 13 12 := Or.inr ⟨base13_12,init13_12⟩
def base13_13 : Nat := baseWord 13 13
theorem init13_13 : initialOK (boxAt 13 13) (cachedGrid 13 13) base13_13 = true ∧
    basicTree 13 13 base13_13 = true := by
  have h : (initialOK (boxAt 13 13) (cachedGrid 13 13) base13_13 &&
      basicTree 13 13 base13_13) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_13 : Prepared 13 13 := Or.inr ⟨base13_13,init13_13⟩
def base13_14 : Nat := baseWord 13 14
theorem init13_14 : initialOK (boxAt 13 14) (cachedGrid 13 14) base13_14 = true ∧
    basicTree 13 14 base13_14 = true := by
  have h : (initialOK (boxAt 13 14) (cachedGrid 13 14) base13_14 &&
      basicTree 13 14 base13_14) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_14 : Prepared 13 14 := Or.inr ⟨base13_14,init13_14⟩
def base13_15 : Nat := baseWord 13 15
theorem init13_15 : initialOK (boxAt 13 15) (cachedGrid 13 15) base13_15 = true ∧
    basicTree 13 15 base13_15 = true := by
  have h : (initialOK (boxAt 13 15) (cachedGrid 13 15) base13_15 &&
      basicTree 13 15 base13_15) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_15 : Prepared 13 15 := Or.inr ⟨base13_15,init13_15⟩

end Stage8Universal.D512
