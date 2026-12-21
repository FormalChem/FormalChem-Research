import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base81_0 : Nat := baseWord 81 0
theorem init81_0 : initialOK (boxAt 81 0) (cachedGrid 81 0) base81_0 = true ∧
    basicTree 81 0 base81_0 = true := by
  have h : (initialOK (boxAt 81 0) (cachedGrid 81 0) base81_0 &&
      basicTree 81 0 base81_0) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_0 : Prepared 81 0 := Or.inr ⟨base81_0,init81_0⟩
def base81_1 : Nat := baseWord 81 1
theorem init81_1 : initialOK (boxAt 81 1) (cachedGrid 81 1) base81_1 = true ∧
    basicTree 81 1 base81_1 = true := by
  have h : (initialOK (boxAt 81 1) (cachedGrid 81 1) base81_1 &&
      basicTree 81 1 base81_1) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_1 : Prepared 81 1 := Or.inr ⟨base81_1,init81_1⟩
def base81_2 : Nat := baseWord 81 2
theorem init81_2 : initialOK (boxAt 81 2) (cachedGrid 81 2) base81_2 = true ∧
    basicTree 81 2 base81_2 = true := by
  have h : (initialOK (boxAt 81 2) (cachedGrid 81 2) base81_2 &&
      basicTree 81 2 base81_2) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_2 : Prepared 81 2 := Or.inr ⟨base81_2,init81_2⟩
def base81_3 : Nat := baseWord 81 3
theorem init81_3 : initialOK (boxAt 81 3) (cachedGrid 81 3) base81_3 = true ∧
    basicTree 81 3 base81_3 = true := by
  have h : (initialOK (boxAt 81 3) (cachedGrid 81 3) base81_3 &&
      basicTree 81 3 base81_3) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_3 : Prepared 81 3 := Or.inr ⟨base81_3,init81_3⟩
def base81_4 : Nat := baseWord 81 4
theorem init81_4 : initialOK (boxAt 81 4) (cachedGrid 81 4) base81_4 = true ∧
    basicTree 81 4 base81_4 = true := by
  have h : (initialOK (boxAt 81 4) (cachedGrid 81 4) base81_4 &&
      basicTree 81 4 base81_4) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_4 : Prepared 81 4 := Or.inr ⟨base81_4,init81_4⟩
def base81_5 : Nat := baseWord 81 5
theorem init81_5 : initialOK (boxAt 81 5) (cachedGrid 81 5) base81_5 = true ∧
    basicTree 81 5 base81_5 = true := by
  have h : (initialOK (boxAt 81 5) (cachedGrid 81 5) base81_5 &&
      basicTree 81 5 base81_5) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_5 : Prepared 81 5 := Or.inr ⟨base81_5,init81_5⟩
def base81_6 : Nat := baseWord 81 6
theorem init81_6 : initialOK (boxAt 81 6) (cachedGrid 81 6) base81_6 = true ∧
    basicTree 81 6 base81_6 = true := by
  have h : (initialOK (boxAt 81 6) (cachedGrid 81 6) base81_6 &&
      basicTree 81 6 base81_6) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_6 : Prepared 81 6 := Or.inr ⟨base81_6,init81_6⟩
def base81_7 : Nat := baseWord 81 7
theorem init81_7 : initialOK (boxAt 81 7) (cachedGrid 81 7) base81_7 = true ∧
    basicTree 81 7 base81_7 = true := by
  have h : (initialOK (boxAt 81 7) (cachedGrid 81 7) base81_7 &&
      basicTree 81 7 base81_7) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_7 : Prepared 81 7 := Or.inr ⟨base81_7,init81_7⟩
def base81_8 : Nat := baseWord 81 8
theorem init81_8 : initialOK (boxAt 81 8) (cachedGrid 81 8) base81_8 = true ∧
    basicTree 81 8 base81_8 = true := by
  have h : (initialOK (boxAt 81 8) (cachedGrid 81 8) base81_8 &&
      basicTree 81 8 base81_8) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_8 : Prepared 81 8 := Or.inr ⟨base81_8,init81_8⟩
def base81_9 : Nat := baseWord 81 9
theorem init81_9 : initialOK (boxAt 81 9) (cachedGrid 81 9) base81_9 = true ∧
    basicTree 81 9 base81_9 = true := by
  have h : (initialOK (boxAt 81 9) (cachedGrid 81 9) base81_9 &&
      basicTree 81 9 base81_9) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_9 : Prepared 81 9 := Or.inr ⟨base81_9,init81_9⟩
def base81_10 : Nat := baseWord 81 10
theorem init81_10 : initialOK (boxAt 81 10) (cachedGrid 81 10) base81_10 = true ∧
    basicTree 81 10 base81_10 = true := by
  have h : (initialOK (boxAt 81 10) (cachedGrid 81 10) base81_10 &&
      basicTree 81 10 base81_10) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_10 : Prepared 81 10 := Or.inr ⟨base81_10,init81_10⟩
def base81_11 : Nat := baseWord 81 11
theorem init81_11 : initialOK (boxAt 81 11) (cachedGrid 81 11) base81_11 = true ∧
    basicTree 81 11 base81_11 = true := by
  have h : (initialOK (boxAt 81 11) (cachedGrid 81 11) base81_11 &&
      basicTree 81 11 base81_11) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_11 : Prepared 81 11 := Or.inr ⟨base81_11,init81_11⟩
def base81_12 : Nat := baseWord 81 12
theorem init81_12 : initialOK (boxAt 81 12) (cachedGrid 81 12) base81_12 = true ∧
    basicTree 81 12 base81_12 = true := by
  have h : (initialOK (boxAt 81 12) (cachedGrid 81 12) base81_12 &&
      basicTree 81 12 base81_12) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_12 : Prepared 81 12 := Or.inr ⟨base81_12,init81_12⟩
def base81_13 : Nat := baseWord 81 13
theorem init81_13 : initialOK (boxAt 81 13) (cachedGrid 81 13) base81_13 = true ∧
    basicTree 81 13 base81_13 = true := by
  have h : (initialOK (boxAt 81 13) (cachedGrid 81 13) base81_13 &&
      basicTree 81 13 base81_13) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_13 : Prepared 81 13 := Or.inr ⟨base81_13,init81_13⟩
def base81_14 : Nat := baseWord 81 14
theorem init81_14 : initialOK (boxAt 81 14) (cachedGrid 81 14) base81_14 = true ∧
    basicTree 81 14 base81_14 = true := by
  have h : (initialOK (boxAt 81 14) (cachedGrid 81 14) base81_14 &&
      basicTree 81 14 base81_14) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_14 : Prepared 81 14 := Or.inr ⟨base81_14,init81_14⟩
def base81_15 : Nat := baseWord 81 15
theorem init81_15 : initialOK (boxAt 81 15) (cachedGrid 81 15) base81_15 = true ∧
    basicTree 81 15 base81_15 = true := by
  have h : (initialOK (boxAt 81 15) (cachedGrid 81 15) base81_15 &&
      basicTree 81 15 base81_15) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_15 : Prepared 81 15 := Or.inr ⟨base81_15,init81_15⟩

end Stage8Universal.D512
