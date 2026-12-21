import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base50_0 : Nat := baseWord 50 0
theorem init50_0 : initialOK (boxAt 50 0) (cachedGrid 50 0) base50_0 = true ∧
    basicTree 50 0 base50_0 = true := by
  have h : (initialOK (boxAt 50 0) (cachedGrid 50 0) base50_0 &&
      basicTree 50 0 base50_0) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_0 : Prepared 50 0 := Or.inr ⟨base50_0,init50_0⟩
def base50_1 : Nat := baseWord 50 1
theorem init50_1 : initialOK (boxAt 50 1) (cachedGrid 50 1) base50_1 = true ∧
    basicTree 50 1 base50_1 = true := by
  have h : (initialOK (boxAt 50 1) (cachedGrid 50 1) base50_1 &&
      basicTree 50 1 base50_1) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_1 : Prepared 50 1 := Or.inr ⟨base50_1,init50_1⟩
def base50_2 : Nat := baseWord 50 2
theorem init50_2 : initialOK (boxAt 50 2) (cachedGrid 50 2) base50_2 = true ∧
    basicTree 50 2 base50_2 = true := by
  have h : (initialOK (boxAt 50 2) (cachedGrid 50 2) base50_2 &&
      basicTree 50 2 base50_2) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_2 : Prepared 50 2 := Or.inr ⟨base50_2,init50_2⟩
def base50_3 : Nat := baseWord 50 3
theorem init50_3 : initialOK (boxAt 50 3) (cachedGrid 50 3) base50_3 = true ∧
    basicTree 50 3 base50_3 = true := by
  have h : (initialOK (boxAt 50 3) (cachedGrid 50 3) base50_3 &&
      basicTree 50 3 base50_3) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_3 : Prepared 50 3 := Or.inr ⟨base50_3,init50_3⟩
def base50_4 : Nat := baseWord 50 4
theorem init50_4 : initialOK (boxAt 50 4) (cachedGrid 50 4) base50_4 = true ∧
    basicTree 50 4 base50_4 = true := by
  have h : (initialOK (boxAt 50 4) (cachedGrid 50 4) base50_4 &&
      basicTree 50 4 base50_4) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_4 : Prepared 50 4 := Or.inr ⟨base50_4,init50_4⟩
def base50_5 : Nat := baseWord 50 5
theorem init50_5 : initialOK (boxAt 50 5) (cachedGrid 50 5) base50_5 = true ∧
    basicTree 50 5 base50_5 = true := by
  have h : (initialOK (boxAt 50 5) (cachedGrid 50 5) base50_5 &&
      basicTree 50 5 base50_5) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_5 : Prepared 50 5 := Or.inr ⟨base50_5,init50_5⟩
def base50_6 : Nat := baseWord 50 6
theorem init50_6 : initialOK (boxAt 50 6) (cachedGrid 50 6) base50_6 = true ∧
    basicTree 50 6 base50_6 = true := by
  have h : (initialOK (boxAt 50 6) (cachedGrid 50 6) base50_6 &&
      basicTree 50 6 base50_6) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_6 : Prepared 50 6 := Or.inr ⟨base50_6,init50_6⟩
def base50_7 : Nat := baseWord 50 7
theorem init50_7 : initialOK (boxAt 50 7) (cachedGrid 50 7) base50_7 = true ∧
    basicTree 50 7 base50_7 = true := by
  have h : (initialOK (boxAt 50 7) (cachedGrid 50 7) base50_7 &&
      basicTree 50 7 base50_7) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_7 : Prepared 50 7 := Or.inr ⟨base50_7,init50_7⟩
def base50_8 : Nat := baseWord 50 8
theorem init50_8 : initialOK (boxAt 50 8) (cachedGrid 50 8) base50_8 = true ∧
    basicTree 50 8 base50_8 = true := by
  have h : (initialOK (boxAt 50 8) (cachedGrid 50 8) base50_8 &&
      basicTree 50 8 base50_8) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_8 : Prepared 50 8 := Or.inr ⟨base50_8,init50_8⟩
def base50_9 : Nat := baseWord 50 9
theorem init50_9 : initialOK (boxAt 50 9) (cachedGrid 50 9) base50_9 = true ∧
    basicTree 50 9 base50_9 = true := by
  have h : (initialOK (boxAt 50 9) (cachedGrid 50 9) base50_9 &&
      basicTree 50 9 base50_9) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_9 : Prepared 50 9 := Or.inr ⟨base50_9,init50_9⟩
def base50_10 : Nat := baseWord 50 10
theorem init50_10 : initialOK (boxAt 50 10) (cachedGrid 50 10) base50_10 = true ∧
    basicTree 50 10 base50_10 = true := by
  have h : (initialOK (boxAt 50 10) (cachedGrid 50 10) base50_10 &&
      basicTree 50 10 base50_10) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_10 : Prepared 50 10 := Or.inr ⟨base50_10,init50_10⟩
def base50_11 : Nat := baseWord 50 11
theorem init50_11 : initialOK (boxAt 50 11) (cachedGrid 50 11) base50_11 = true ∧
    basicTree 50 11 base50_11 = true := by
  have h : (initialOK (boxAt 50 11) (cachedGrid 50 11) base50_11 &&
      basicTree 50 11 base50_11) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_11 : Prepared 50 11 := Or.inr ⟨base50_11,init50_11⟩
def base50_12 : Nat := baseWord 50 12
theorem init50_12 : initialOK (boxAt 50 12) (cachedGrid 50 12) base50_12 = true ∧
    basicTree 50 12 base50_12 = true := by
  have h : (initialOK (boxAt 50 12) (cachedGrid 50 12) base50_12 &&
      basicTree 50 12 base50_12) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_12 : Prepared 50 12 := Or.inr ⟨base50_12,init50_12⟩
def base50_13 : Nat := baseWord 50 13
theorem init50_13 : initialOK (boxAt 50 13) (cachedGrid 50 13) base50_13 = true ∧
    basicTree 50 13 base50_13 = true := by
  have h : (initialOK (boxAt 50 13) (cachedGrid 50 13) base50_13 &&
      basicTree 50 13 base50_13) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_13 : Prepared 50 13 := Or.inr ⟨base50_13,init50_13⟩
def base50_14 : Nat := baseWord 50 14
theorem init50_14 : initialOK (boxAt 50 14) (cachedGrid 50 14) base50_14 = true ∧
    basicTree 50 14 base50_14 = true := by
  have h : (initialOK (boxAt 50 14) (cachedGrid 50 14) base50_14 &&
      basicTree 50 14 base50_14) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_14 : Prepared 50 14 := Or.inr ⟨base50_14,init50_14⟩
def base50_15 : Nat := baseWord 50 15
theorem init50_15 : initialOK (boxAt 50 15) (cachedGrid 50 15) base50_15 = true ∧
    basicTree 50 15 base50_15 = true := by
  have h : (initialOK (boxAt 50 15) (cachedGrid 50 15) base50_15 &&
      basicTree 50 15 base50_15) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_15 : Prepared 50 15 := Or.inr ⟨base50_15,init50_15⟩

end Stage8Universal.D512
