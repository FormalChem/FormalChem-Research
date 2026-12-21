import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base43_0 : Nat := baseWord 43 0
theorem init43_0 : initialOK (boxAt 43 0) (cachedGrid 43 0) base43_0 = true ∧
    basicTree 43 0 base43_0 = true := by
  have h : (initialOK (boxAt 43 0) (cachedGrid 43 0) base43_0 &&
      basicTree 43 0 base43_0) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_0 : Prepared 43 0 := Or.inr ⟨base43_0,init43_0⟩
def base43_1 : Nat := baseWord 43 1
theorem init43_1 : initialOK (boxAt 43 1) (cachedGrid 43 1) base43_1 = true ∧
    basicTree 43 1 base43_1 = true := by
  have h : (initialOK (boxAt 43 1) (cachedGrid 43 1) base43_1 &&
      basicTree 43 1 base43_1) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_1 : Prepared 43 1 := Or.inr ⟨base43_1,init43_1⟩
def base43_2 : Nat := baseWord 43 2
theorem init43_2 : initialOK (boxAt 43 2) (cachedGrid 43 2) base43_2 = true ∧
    basicTree 43 2 base43_2 = true := by
  have h : (initialOK (boxAt 43 2) (cachedGrid 43 2) base43_2 &&
      basicTree 43 2 base43_2) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_2 : Prepared 43 2 := Or.inr ⟨base43_2,init43_2⟩
def base43_3 : Nat := baseWord 43 3
theorem init43_3 : initialOK (boxAt 43 3) (cachedGrid 43 3) base43_3 = true ∧
    basicTree 43 3 base43_3 = true := by
  have h : (initialOK (boxAt 43 3) (cachedGrid 43 3) base43_3 &&
      basicTree 43 3 base43_3) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_3 : Prepared 43 3 := Or.inr ⟨base43_3,init43_3⟩
def base43_4 : Nat := baseWord 43 4
theorem init43_4 : initialOK (boxAt 43 4) (cachedGrid 43 4) base43_4 = true ∧
    basicTree 43 4 base43_4 = true := by
  have h : (initialOK (boxAt 43 4) (cachedGrid 43 4) base43_4 &&
      basicTree 43 4 base43_4) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_4 : Prepared 43 4 := Or.inr ⟨base43_4,init43_4⟩
def base43_5 : Nat := baseWord 43 5
theorem init43_5 : initialOK (boxAt 43 5) (cachedGrid 43 5) base43_5 = true ∧
    basicTree 43 5 base43_5 = true := by
  have h : (initialOK (boxAt 43 5) (cachedGrid 43 5) base43_5 &&
      basicTree 43 5 base43_5) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_5 : Prepared 43 5 := Or.inr ⟨base43_5,init43_5⟩
def base43_6 : Nat := baseWord 43 6
theorem init43_6 : initialOK (boxAt 43 6) (cachedGrid 43 6) base43_6 = true ∧
    basicTree 43 6 base43_6 = true := by
  have h : (initialOK (boxAt 43 6) (cachedGrid 43 6) base43_6 &&
      basicTree 43 6 base43_6) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_6 : Prepared 43 6 := Or.inr ⟨base43_6,init43_6⟩
def base43_7 : Nat := baseWord 43 7
theorem init43_7 : initialOK (boxAt 43 7) (cachedGrid 43 7) base43_7 = true ∧
    basicTree 43 7 base43_7 = true := by
  have h : (initialOK (boxAt 43 7) (cachedGrid 43 7) base43_7 &&
      basicTree 43 7 base43_7) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_7 : Prepared 43 7 := Or.inr ⟨base43_7,init43_7⟩
def base43_8 : Nat := baseWord 43 8
theorem init43_8 : initialOK (boxAt 43 8) (cachedGrid 43 8) base43_8 = true ∧
    basicTree 43 8 base43_8 = true := by
  have h : (initialOK (boxAt 43 8) (cachedGrid 43 8) base43_8 &&
      basicTree 43 8 base43_8) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_8 : Prepared 43 8 := Or.inr ⟨base43_8,init43_8⟩
def base43_9 : Nat := baseWord 43 9
theorem init43_9 : initialOK (boxAt 43 9) (cachedGrid 43 9) base43_9 = true ∧
    basicTree 43 9 base43_9 = true := by
  have h : (initialOK (boxAt 43 9) (cachedGrid 43 9) base43_9 &&
      basicTree 43 9 base43_9) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_9 : Prepared 43 9 := Or.inr ⟨base43_9,init43_9⟩
def base43_10 : Nat := baseWord 43 10
theorem init43_10 : initialOK (boxAt 43 10) (cachedGrid 43 10) base43_10 = true ∧
    basicTree 43 10 base43_10 = true := by
  have h : (initialOK (boxAt 43 10) (cachedGrid 43 10) base43_10 &&
      basicTree 43 10 base43_10) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_10 : Prepared 43 10 := Or.inr ⟨base43_10,init43_10⟩
def base43_11 : Nat := baseWord 43 11
theorem init43_11 : initialOK (boxAt 43 11) (cachedGrid 43 11) base43_11 = true ∧
    basicTree 43 11 base43_11 = true := by
  have h : (initialOK (boxAt 43 11) (cachedGrid 43 11) base43_11 &&
      basicTree 43 11 base43_11) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_11 : Prepared 43 11 := Or.inr ⟨base43_11,init43_11⟩
def base43_12 : Nat := baseWord 43 12
theorem init43_12 : initialOK (boxAt 43 12) (cachedGrid 43 12) base43_12 = true ∧
    basicTree 43 12 base43_12 = true := by
  have h : (initialOK (boxAt 43 12) (cachedGrid 43 12) base43_12 &&
      basicTree 43 12 base43_12) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_12 : Prepared 43 12 := Or.inr ⟨base43_12,init43_12⟩
def base43_13 : Nat := baseWord 43 13
theorem init43_13 : initialOK (boxAt 43 13) (cachedGrid 43 13) base43_13 = true ∧
    basicTree 43 13 base43_13 = true := by
  have h : (initialOK (boxAt 43 13) (cachedGrid 43 13) base43_13 &&
      basicTree 43 13 base43_13) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_13 : Prepared 43 13 := Or.inr ⟨base43_13,init43_13⟩
def base43_14 : Nat := baseWord 43 14
theorem init43_14 : initialOK (boxAt 43 14) (cachedGrid 43 14) base43_14 = true ∧
    basicTree 43 14 base43_14 = true := by
  have h : (initialOK (boxAt 43 14) (cachedGrid 43 14) base43_14 &&
      basicTree 43 14 base43_14) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_14 : Prepared 43 14 := Or.inr ⟨base43_14,init43_14⟩
def base43_15 : Nat := baseWord 43 15
theorem init43_15 : initialOK (boxAt 43 15) (cachedGrid 43 15) base43_15 = true ∧
    basicTree 43 15 base43_15 = true := by
  have h : (initialOK (boxAt 43 15) (cachedGrid 43 15) base43_15 &&
      basicTree 43 15 base43_15) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_15 : Prepared 43 15 := Or.inr ⟨base43_15,init43_15⟩

end Stage8Universal.D512
