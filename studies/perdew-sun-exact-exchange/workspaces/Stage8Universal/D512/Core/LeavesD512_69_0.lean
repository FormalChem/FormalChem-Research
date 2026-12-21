import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base69_0 : Nat := baseWord 69 0
theorem init69_0 : initialOK (boxAt 69 0) (cachedGrid 69 0) base69_0 = true ∧
    basicTree 69 0 base69_0 = true := by
  have h : (initialOK (boxAt 69 0) (cachedGrid 69 0) base69_0 &&
      basicTree 69 0 base69_0) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_0 : Prepared 69 0 := Or.inr ⟨base69_0,init69_0⟩
def base69_1 : Nat := baseWord 69 1
theorem init69_1 : initialOK (boxAt 69 1) (cachedGrid 69 1) base69_1 = true ∧
    basicTree 69 1 base69_1 = true := by
  have h : (initialOK (boxAt 69 1) (cachedGrid 69 1) base69_1 &&
      basicTree 69 1 base69_1) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_1 : Prepared 69 1 := Or.inr ⟨base69_1,init69_1⟩
def base69_2 : Nat := baseWord 69 2
theorem init69_2 : initialOK (boxAt 69 2) (cachedGrid 69 2) base69_2 = true ∧
    basicTree 69 2 base69_2 = true := by
  have h : (initialOK (boxAt 69 2) (cachedGrid 69 2) base69_2 &&
      basicTree 69 2 base69_2) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_2 : Prepared 69 2 := Or.inr ⟨base69_2,init69_2⟩
def base69_3 : Nat := baseWord 69 3
theorem init69_3 : initialOK (boxAt 69 3) (cachedGrid 69 3) base69_3 = true ∧
    basicTree 69 3 base69_3 = true := by
  have h : (initialOK (boxAt 69 3) (cachedGrid 69 3) base69_3 &&
      basicTree 69 3 base69_3) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_3 : Prepared 69 3 := Or.inr ⟨base69_3,init69_3⟩
def base69_4 : Nat := baseWord 69 4
theorem init69_4 : initialOK (boxAt 69 4) (cachedGrid 69 4) base69_4 = true ∧
    basicTree 69 4 base69_4 = true := by
  have h : (initialOK (boxAt 69 4) (cachedGrid 69 4) base69_4 &&
      basicTree 69 4 base69_4) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_4 : Prepared 69 4 := Or.inr ⟨base69_4,init69_4⟩
def base69_5 : Nat := baseWord 69 5
theorem init69_5 : initialOK (boxAt 69 5) (cachedGrid 69 5) base69_5 = true ∧
    basicTree 69 5 base69_5 = true := by
  have h : (initialOK (boxAt 69 5) (cachedGrid 69 5) base69_5 &&
      basicTree 69 5 base69_5) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_5 : Prepared 69 5 := Or.inr ⟨base69_5,init69_5⟩
def base69_6 : Nat := baseWord 69 6
theorem init69_6 : initialOK (boxAt 69 6) (cachedGrid 69 6) base69_6 = true ∧
    basicTree 69 6 base69_6 = true := by
  have h : (initialOK (boxAt 69 6) (cachedGrid 69 6) base69_6 &&
      basicTree 69 6 base69_6) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_6 : Prepared 69 6 := Or.inr ⟨base69_6,init69_6⟩
def base69_7 : Nat := baseWord 69 7
theorem init69_7 : initialOK (boxAt 69 7) (cachedGrid 69 7) base69_7 = true ∧
    basicTree 69 7 base69_7 = true := by
  have h : (initialOK (boxAt 69 7) (cachedGrid 69 7) base69_7 &&
      basicTree 69 7 base69_7) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_7 : Prepared 69 7 := Or.inr ⟨base69_7,init69_7⟩
def base69_8 : Nat := baseWord 69 8
theorem init69_8 : initialOK (boxAt 69 8) (cachedGrid 69 8) base69_8 = true ∧
    basicTree 69 8 base69_8 = true := by
  have h : (initialOK (boxAt 69 8) (cachedGrid 69 8) base69_8 &&
      basicTree 69 8 base69_8) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_8 : Prepared 69 8 := Or.inr ⟨base69_8,init69_8⟩
def base69_9 : Nat := baseWord 69 9
theorem init69_9 : initialOK (boxAt 69 9) (cachedGrid 69 9) base69_9 = true ∧
    basicTree 69 9 base69_9 = true := by
  have h : (initialOK (boxAt 69 9) (cachedGrid 69 9) base69_9 &&
      basicTree 69 9 base69_9) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_9 : Prepared 69 9 := Or.inr ⟨base69_9,init69_9⟩
def base69_10 : Nat := baseWord 69 10
theorem init69_10 : initialOK (boxAt 69 10) (cachedGrid 69 10) base69_10 = true ∧
    basicTree 69 10 base69_10 = true := by
  have h : (initialOK (boxAt 69 10) (cachedGrid 69 10) base69_10 &&
      basicTree 69 10 base69_10) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_10 : Prepared 69 10 := Or.inr ⟨base69_10,init69_10⟩
def base69_11 : Nat := baseWord 69 11
theorem init69_11 : initialOK (boxAt 69 11) (cachedGrid 69 11) base69_11 = true ∧
    basicTree 69 11 base69_11 = true := by
  have h : (initialOK (boxAt 69 11) (cachedGrid 69 11) base69_11 &&
      basicTree 69 11 base69_11) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_11 : Prepared 69 11 := Or.inr ⟨base69_11,init69_11⟩
def base69_12 : Nat := baseWord 69 12
theorem init69_12 : initialOK (boxAt 69 12) (cachedGrid 69 12) base69_12 = true ∧
    basicTree 69 12 base69_12 = true := by
  have h : (initialOK (boxAt 69 12) (cachedGrid 69 12) base69_12 &&
      basicTree 69 12 base69_12) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_12 : Prepared 69 12 := Or.inr ⟨base69_12,init69_12⟩
def base69_13 : Nat := baseWord 69 13
theorem init69_13 : initialOK (boxAt 69 13) (cachedGrid 69 13) base69_13 = true ∧
    basicTree 69 13 base69_13 = true := by
  have h : (initialOK (boxAt 69 13) (cachedGrid 69 13) base69_13 &&
      basicTree 69 13 base69_13) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_13 : Prepared 69 13 := Or.inr ⟨base69_13,init69_13⟩
def base69_14 : Nat := baseWord 69 14
theorem init69_14 : initialOK (boxAt 69 14) (cachedGrid 69 14) base69_14 = true ∧
    basicTree 69 14 base69_14 = true := by
  have h : (initialOK (boxAt 69 14) (cachedGrid 69 14) base69_14 &&
      basicTree 69 14 base69_14) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_14 : Prepared 69 14 := Or.inr ⟨base69_14,init69_14⟩
def base69_15 : Nat := baseWord 69 15
theorem init69_15 : initialOK (boxAt 69 15) (cachedGrid 69 15) base69_15 = true ∧
    basicTree 69 15 base69_15 = true := by
  have h : (initialOK (boxAt 69 15) (cachedGrid 69 15) base69_15 &&
      basicTree 69 15 base69_15) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_15 : Prepared 69 15 := Or.inr ⟨base69_15,init69_15⟩

end Stage8Universal.D512
