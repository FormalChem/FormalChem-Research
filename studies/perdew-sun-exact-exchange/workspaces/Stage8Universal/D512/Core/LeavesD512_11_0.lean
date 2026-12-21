import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_0 : Nat := baseWord 11 0
theorem init11_0 : initialOK (boxAt 11 0) (cachedGrid 11 0) base11_0 = true ∧
    basicTree 11 0 base11_0 = true := by
  have h : (initialOK (boxAt 11 0) (cachedGrid 11 0) base11_0 &&
      basicTree 11 0 base11_0) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_0 : Prepared 11 0 := Or.inr ⟨base11_0,init11_0⟩
def base11_1 : Nat := baseWord 11 1
theorem init11_1 : initialOK (boxAt 11 1) (cachedGrid 11 1) base11_1 = true ∧
    basicTree 11 1 base11_1 = true := by
  have h : (initialOK (boxAt 11 1) (cachedGrid 11 1) base11_1 &&
      basicTree 11 1 base11_1) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_1 : Prepared 11 1 := Or.inr ⟨base11_1,init11_1⟩
def base11_2 : Nat := baseWord 11 2
theorem init11_2 : initialOK (boxAt 11 2) (cachedGrid 11 2) base11_2 = true ∧
    basicTree 11 2 base11_2 = true := by
  have h : (initialOK (boxAt 11 2) (cachedGrid 11 2) base11_2 &&
      basicTree 11 2 base11_2) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_2 : Prepared 11 2 := Or.inr ⟨base11_2,init11_2⟩
def base11_3 : Nat := baseWord 11 3
theorem init11_3 : initialOK (boxAt 11 3) (cachedGrid 11 3) base11_3 = true ∧
    basicTree 11 3 base11_3 = true := by
  have h : (initialOK (boxAt 11 3) (cachedGrid 11 3) base11_3 &&
      basicTree 11 3 base11_3) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_3 : Prepared 11 3 := Or.inr ⟨base11_3,init11_3⟩
def base11_4 : Nat := baseWord 11 4
theorem init11_4 : initialOK (boxAt 11 4) (cachedGrid 11 4) base11_4 = true ∧
    basicTree 11 4 base11_4 = true := by
  have h : (initialOK (boxAt 11 4) (cachedGrid 11 4) base11_4 &&
      basicTree 11 4 base11_4) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_4 : Prepared 11 4 := Or.inr ⟨base11_4,init11_4⟩
def base11_5 : Nat := baseWord 11 5
theorem init11_5 : initialOK (boxAt 11 5) (cachedGrid 11 5) base11_5 = true ∧
    basicTree 11 5 base11_5 = true := by
  have h : (initialOK (boxAt 11 5) (cachedGrid 11 5) base11_5 &&
      basicTree 11 5 base11_5) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_5 : Prepared 11 5 := Or.inr ⟨base11_5,init11_5⟩
def base11_6 : Nat := baseWord 11 6
theorem init11_6 : initialOK (boxAt 11 6) (cachedGrid 11 6) base11_6 = true ∧
    basicTree 11 6 base11_6 = true := by
  have h : (initialOK (boxAt 11 6) (cachedGrid 11 6) base11_6 &&
      basicTree 11 6 base11_6) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_6 : Prepared 11 6 := Or.inr ⟨base11_6,init11_6⟩
def base11_7 : Nat := baseWord 11 7
theorem init11_7 : initialOK (boxAt 11 7) (cachedGrid 11 7) base11_7 = true ∧
    basicTree 11 7 base11_7 = true := by
  have h : (initialOK (boxAt 11 7) (cachedGrid 11 7) base11_7 &&
      basicTree 11 7 base11_7) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_7 : Prepared 11 7 := Or.inr ⟨base11_7,init11_7⟩
def base11_8 : Nat := baseWord 11 8
theorem init11_8 : initialOK (boxAt 11 8) (cachedGrid 11 8) base11_8 = true ∧
    basicTree 11 8 base11_8 = true := by
  have h : (initialOK (boxAt 11 8) (cachedGrid 11 8) base11_8 &&
      basicTree 11 8 base11_8) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_8 : Prepared 11 8 := Or.inr ⟨base11_8,init11_8⟩
def base11_9 : Nat := baseWord 11 9
theorem init11_9 : initialOK (boxAt 11 9) (cachedGrid 11 9) base11_9 = true ∧
    basicTree 11 9 base11_9 = true := by
  have h : (initialOK (boxAt 11 9) (cachedGrid 11 9) base11_9 &&
      basicTree 11 9 base11_9) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_9 : Prepared 11 9 := Or.inr ⟨base11_9,init11_9⟩
def base11_10 : Nat := baseWord 11 10
theorem init11_10 : initialOK (boxAt 11 10) (cachedGrid 11 10) base11_10 = true ∧
    basicTree 11 10 base11_10 = true := by
  have h : (initialOK (boxAt 11 10) (cachedGrid 11 10) base11_10 &&
      basicTree 11 10 base11_10) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_10 : Prepared 11 10 := Or.inr ⟨base11_10,init11_10⟩
def base11_11 : Nat := baseWord 11 11
theorem init11_11 : initialOK (boxAt 11 11) (cachedGrid 11 11) base11_11 = true ∧
    basicTree 11 11 base11_11 = true := by
  have h : (initialOK (boxAt 11 11) (cachedGrid 11 11) base11_11 &&
      basicTree 11 11 base11_11) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_11 : Prepared 11 11 := Or.inr ⟨base11_11,init11_11⟩
def base11_12 : Nat := baseWord 11 12
theorem init11_12 : initialOK (boxAt 11 12) (cachedGrid 11 12) base11_12 = true ∧
    basicTree 11 12 base11_12 = true := by
  have h : (initialOK (boxAt 11 12) (cachedGrid 11 12) base11_12 &&
      basicTree 11 12 base11_12) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_12 : Prepared 11 12 := Or.inr ⟨base11_12,init11_12⟩
def base11_13 : Nat := baseWord 11 13
theorem init11_13 : initialOK (boxAt 11 13) (cachedGrid 11 13) base11_13 = true ∧
    basicTree 11 13 base11_13 = true := by
  have h : (initialOK (boxAt 11 13) (cachedGrid 11 13) base11_13 &&
      basicTree 11 13 base11_13) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_13 : Prepared 11 13 := Or.inr ⟨base11_13,init11_13⟩
def base11_14 : Nat := baseWord 11 14
theorem init11_14 : initialOK (boxAt 11 14) (cachedGrid 11 14) base11_14 = true ∧
    basicTree 11 14 base11_14 = true := by
  have h : (initialOK (boxAt 11 14) (cachedGrid 11 14) base11_14 &&
      basicTree 11 14 base11_14) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_14 : Prepared 11 14 := Or.inr ⟨base11_14,init11_14⟩
def base11_15 : Nat := baseWord 11 15
theorem init11_15 : initialOK (boxAt 11 15) (cachedGrid 11 15) base11_15 = true ∧
    basicTree 11 15 base11_15 = true := by
  have h : (initialOK (boxAt 11 15) (cachedGrid 11 15) base11_15 &&
      basicTree 11 15 base11_15) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_15 : Prepared 11 15 := Or.inr ⟨base11_15,init11_15⟩

end Stage8Universal.D512
