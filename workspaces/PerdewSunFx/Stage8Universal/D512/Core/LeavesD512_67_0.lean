import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base67_0 : Nat := baseWord 67 0
theorem init67_0 : initialOK (boxAt 67 0) (cachedGrid 67 0) base67_0 = true ∧
    basicTree 67 0 base67_0 = true := by
  have h : (initialOK (boxAt 67 0) (cachedGrid 67 0) base67_0 &&
      basicTree 67 0 base67_0) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_0 : Prepared 67 0 := Or.inr ⟨base67_0,init67_0⟩
def base67_1 : Nat := baseWord 67 1
theorem init67_1 : initialOK (boxAt 67 1) (cachedGrid 67 1) base67_1 = true ∧
    basicTree 67 1 base67_1 = true := by
  have h : (initialOK (boxAt 67 1) (cachedGrid 67 1) base67_1 &&
      basicTree 67 1 base67_1) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_1 : Prepared 67 1 := Or.inr ⟨base67_1,init67_1⟩
def base67_2 : Nat := baseWord 67 2
theorem init67_2 : initialOK (boxAt 67 2) (cachedGrid 67 2) base67_2 = true ∧
    basicTree 67 2 base67_2 = true := by
  have h : (initialOK (boxAt 67 2) (cachedGrid 67 2) base67_2 &&
      basicTree 67 2 base67_2) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_2 : Prepared 67 2 := Or.inr ⟨base67_2,init67_2⟩
def base67_3 : Nat := baseWord 67 3
theorem init67_3 : initialOK (boxAt 67 3) (cachedGrid 67 3) base67_3 = true ∧
    basicTree 67 3 base67_3 = true := by
  have h : (initialOK (boxAt 67 3) (cachedGrid 67 3) base67_3 &&
      basicTree 67 3 base67_3) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_3 : Prepared 67 3 := Or.inr ⟨base67_3,init67_3⟩
def base67_4 : Nat := baseWord 67 4
theorem init67_4 : initialOK (boxAt 67 4) (cachedGrid 67 4) base67_4 = true ∧
    basicTree 67 4 base67_4 = true := by
  have h : (initialOK (boxAt 67 4) (cachedGrid 67 4) base67_4 &&
      basicTree 67 4 base67_4) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_4 : Prepared 67 4 := Or.inr ⟨base67_4,init67_4⟩
def base67_5 : Nat := baseWord 67 5
theorem init67_5 : initialOK (boxAt 67 5) (cachedGrid 67 5) base67_5 = true ∧
    basicTree 67 5 base67_5 = true := by
  have h : (initialOK (boxAt 67 5) (cachedGrid 67 5) base67_5 &&
      basicTree 67 5 base67_5) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_5 : Prepared 67 5 := Or.inr ⟨base67_5,init67_5⟩
def base67_6 : Nat := baseWord 67 6
theorem init67_6 : initialOK (boxAt 67 6) (cachedGrid 67 6) base67_6 = true ∧
    basicTree 67 6 base67_6 = true := by
  have h : (initialOK (boxAt 67 6) (cachedGrid 67 6) base67_6 &&
      basicTree 67 6 base67_6) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_6 : Prepared 67 6 := Or.inr ⟨base67_6,init67_6⟩
def base67_7 : Nat := baseWord 67 7
theorem init67_7 : initialOK (boxAt 67 7) (cachedGrid 67 7) base67_7 = true ∧
    basicTree 67 7 base67_7 = true := by
  have h : (initialOK (boxAt 67 7) (cachedGrid 67 7) base67_7 &&
      basicTree 67 7 base67_7) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_7 : Prepared 67 7 := Or.inr ⟨base67_7,init67_7⟩
def base67_8 : Nat := baseWord 67 8
theorem init67_8 : initialOK (boxAt 67 8) (cachedGrid 67 8) base67_8 = true ∧
    basicTree 67 8 base67_8 = true := by
  have h : (initialOK (boxAt 67 8) (cachedGrid 67 8) base67_8 &&
      basicTree 67 8 base67_8) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_8 : Prepared 67 8 := Or.inr ⟨base67_8,init67_8⟩
def base67_9 : Nat := baseWord 67 9
theorem init67_9 : initialOK (boxAt 67 9) (cachedGrid 67 9) base67_9 = true ∧
    basicTree 67 9 base67_9 = true := by
  have h : (initialOK (boxAt 67 9) (cachedGrid 67 9) base67_9 &&
      basicTree 67 9 base67_9) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_9 : Prepared 67 9 := Or.inr ⟨base67_9,init67_9⟩
def base67_10 : Nat := baseWord 67 10
theorem init67_10 : initialOK (boxAt 67 10) (cachedGrid 67 10) base67_10 = true ∧
    basicTree 67 10 base67_10 = true := by
  have h : (initialOK (boxAt 67 10) (cachedGrid 67 10) base67_10 &&
      basicTree 67 10 base67_10) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_10 : Prepared 67 10 := Or.inr ⟨base67_10,init67_10⟩
def base67_11 : Nat := baseWord 67 11
theorem init67_11 : initialOK (boxAt 67 11) (cachedGrid 67 11) base67_11 = true ∧
    basicTree 67 11 base67_11 = true := by
  have h : (initialOK (boxAt 67 11) (cachedGrid 67 11) base67_11 &&
      basicTree 67 11 base67_11) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_11 : Prepared 67 11 := Or.inr ⟨base67_11,init67_11⟩
def base67_12 : Nat := baseWord 67 12
theorem init67_12 : initialOK (boxAt 67 12) (cachedGrid 67 12) base67_12 = true ∧
    basicTree 67 12 base67_12 = true := by
  have h : (initialOK (boxAt 67 12) (cachedGrid 67 12) base67_12 &&
      basicTree 67 12 base67_12) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_12 : Prepared 67 12 := Or.inr ⟨base67_12,init67_12⟩
def base67_13 : Nat := baseWord 67 13
theorem init67_13 : initialOK (boxAt 67 13) (cachedGrid 67 13) base67_13 = true ∧
    basicTree 67 13 base67_13 = true := by
  have h : (initialOK (boxAt 67 13) (cachedGrid 67 13) base67_13 &&
      basicTree 67 13 base67_13) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_13 : Prepared 67 13 := Or.inr ⟨base67_13,init67_13⟩
def base67_14 : Nat := baseWord 67 14
theorem init67_14 : initialOK (boxAt 67 14) (cachedGrid 67 14) base67_14 = true ∧
    basicTree 67 14 base67_14 = true := by
  have h : (initialOK (boxAt 67 14) (cachedGrid 67 14) base67_14 &&
      basicTree 67 14 base67_14) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_14 : Prepared 67 14 := Or.inr ⟨base67_14,init67_14⟩
def base67_15 : Nat := baseWord 67 15
theorem init67_15 : initialOK (boxAt 67 15) (cachedGrid 67 15) base67_15 = true ∧
    basicTree 67 15 base67_15 = true := by
  have h : (initialOK (boxAt 67 15) (cachedGrid 67 15) base67_15 &&
      basicTree 67 15 base67_15) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_15 : Prepared 67 15 := Or.inr ⟨base67_15,init67_15⟩

end Stage8Universal.D512
